module

public import Vizing.Graph.EulerTourModel
public import Vizing.Graph.EulerDummyProg

/-!
# WordRAM iterative Hierholzer tour (`hierEmit`, `hierOtherEnd`, `hierholzerTour`)

This file implements and verifies the three procedures of iterative Hierholzer's algorithm:
- `hierEmit`: emits one real edge `e < r` into `out1` or `out2` according to `parity = mem[state + 2]`,
  updating `(c0, c1, parity)` in `O(1)` time (matching one step of `splitWalk`).
- `hierOtherEnd`: computes the opposite endpoint of 0-based half-edge `h` in the augmented graph
  `augEdges es sub dummyEnd` in `O(1)` time.
- `hierholzerTour`: executes one iterative Hierholzer tour starting at `s0` using explicit stacks
  `(vStack, eStack)`, advancing `head` cursors in place, zeroing `(vStack, eStack)` as it pops,
  and emitting real edges on the fly via `hierEmit`. Its amortized cost is
  `O((remChainSum head₀ - remChainSum head_fin) + 1)`, which telescopes across all components to
  `O(r + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Pure model lemmas for `splitWalk`, `hierRun`, stacks, and `remChainSum` -/

theorem splitWalk_append_singleton (r : ℕ) (par : Bool) (w : List ℕ) (e : ℕ) :
    let sp := splitWalk r par w
    let sp' := splitWalk r sp.2.2 [e]
    splitWalk r par (w ++ [e]) = (sp.1 ++ sp'.1, sp.2.1 ++ sp'.2.1, sp'.2.2) := by
  induction w generalizing par with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [List.cons_append, splitWalk]
    by_cases ha : a < r
    · simp only [ha, ↓reduceIte]
      have h := ih (!par)
      dsimp only at h
      cases par
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
        rw [h]; rfl
      · simp only [↓reduceIte, Bool.not_true] at h ⊢
        rw [h]; rfl
    · simp only [ha, ↓reduceIte]
      exact ih par

theorem splitWalk_parity_bal {r : ℕ} {par : Bool} {w : List ℕ} {c0 c1 : ℕ}
    (hbal : c0 = if par then c1 + 1 else c1) :
    let sp := splitWalk r par w
    c0 + sp.1.length = if sp.2.2 then c1 + sp.2.1.length + 1 else c1 + sp.2.1.length := by
  induction w generalizing par c0 c1 with
  | nil => simpa [splitWalk] using hbal
  | cons a rest ih =>
    dsimp only [splitWalk]
    by_cases ha : a < r
    · simp only [ha, ↓reduceIte]
      cases par
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hbal ⊢
        have h := ih (par := true) (c0 := c0 + 1) (c1 := c1) (by simp [hbal])
        dsimp only at h
        change c0 + ((splitWalk r true rest).1.length + 1) =
          if (splitWalk r true rest).2.2 = true then c1 + (splitWalk r true rest).2.1.length + 1
          else c1 + (splitWalk r true rest).2.1.length
        split_ifs at h ⊢ <;> omega
      · simp only [↓reduceIte, Bool.not_true] at hbal ⊢
        have h := ih (par := false) (c0 := c0) (c1 := c1 + 1) (by simp [hbal])
        dsimp only at h
        change c0 + (splitWalk r false rest).1.length =
          if (splitWalk r false rest).2.2 = true then c1 + ((splitWalk r false rest).2.1.length + 1) + 1
          else c1 + ((splitWalk r false rest).2.1.length + 1)
        split_ifs at h ⊢ <;> omega
    · simp only [ha, ↓reduceIte]
      exact ih hbal

theorem hierRun_of_nil (E : List (ℕ × ℕ)) (next : List ℕ) :
    ∀ fuel (st : HierState), st.stack = [] → hierRun E next fuel st = st := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f _ => intro st h; simp [hierRun, h]

theorem hierRun_eq_of_nil (E : List (ℕ × ℕ)) (next : List ℕ) :
    ∀ {f1 f2 : ℕ} {st : HierState}, f1 ≤ f2 →
      (hierRun E next f1 st).stack = [] →
      hierRun E next f2 st = hierRun E next f1 st := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 st _ hnil
    simp only [hierRun] at hnil ⊢
    exact hierRun_of_nil E next f2 st hnil
  | succ f1 ih =>
    intro f2 st hle hnil
    obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
    simp only [hierRun] at hnil ⊢
    split_ifs at hnil ⊢ with h
    · rfl
    · exact ih (by omega) hnil

theorem remChainSum_hierStep_le {N : ℕ} {E : List (ℕ × ℕ)} {next prevUsed : List ℕ} {s₀ : ℕ}
    {st : HierState} (hG : EvenGraph N E next) (hinv : HierInv N E next prevUsed s₀ st) :
    remChainSum N E.length (hierStep E next st).head next ≤
      remChainSum N E.length st.head next := by
  cases hstk : st.stack with
  | nil => simp [hierStep, hstk]
  | cons hd rest =>
    rcases hd with ⟨u, inE⟩
    have hsv : StackValid N E s₀ ((u, inE) :: rest) := by
      rcases hinv.stack_valid with h0 | hsv
      · simp [hstk] at h0
      · rwa [hstk] at hsv
    have hu : u < N := hsv.top_lt
    simp only [hierStep, hstk]
    by_cases hp0 : st.head.getD u 0 = 0
    · simp only [hp0, ↓reduceIte]; exact le_rfl
    · simp only [hp0, ↓reduceIte]
      have hp_le : st.head.getD u 0 ≤ 2 * E.length := hinv.head_le u hu
      obtain ⟨h, hh⟩ : ∃ h, st.head.getD u 0 = h + 1 := ⟨st.head.getD u 0 - 1, by omega⟩
      have hset := remChainSum_set (M := E.length) (next := next) (val := next.getD h 0) hu hinv.head_len
      have hch := ppChain_succ_eq (next := next) (M := E.length) (h := h) (by omega) hG.next_dec
      rw [hh, hch, List.length_cons] at hset
      have hdec : remChainSum N E.length (st.head.set u (next.getD h 0)) next + 1 =
          remChainSum N E.length st.head next := by omega
      have hsub_eq : st.head.getD u 0 - 1 = h := by omega
      rw [hsub_eq]
      split_ifs <;> dsimp only <;> omega

theorem remChainSum_hierRun_le {N : ℕ} {E : List (ℕ × ℕ)} {next prevUsed : List ℕ} {s₀ : ℕ}
    (hG : EvenGraph N E next) (hprev : ∀ v < N, Even (walkDeg E prevUsed v)) :
    ∀ fuel (st : HierState), HierInv N E next prevUsed s₀ st →
      remChainSum N E.length (hierRun E next fuel st).head next ≤
        remChainSum N E.length st.head next := by
  intro fuel
  induction fuel with
  | zero => intro _ _; exact le_rfl
  | succ f ih =>
    intro st hinv
    simp only [hierRun]
    cases hstk : st.stack with
    | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact le_rfl
    | cons _ _ =>
      have hne : st.stack ≠ [] := by rw [hstk]; simp
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hinv' := hierStep_inv hG hprev hinv hne
      exact (ih _ hinv').trans (remChainSum_hierStep_le hG hinv)

theorem StackValid.length_eq {N : ℕ} {E : List (ℕ × ℕ)} {s₀ : ℕ} {stk : List (ℕ × ℕ)}
    (hs : StackValid N E s₀ stk) : stk.length = (stackEdges stk).length + 1 := by
  induction stk with
  | nil => exact False.elim hs
  | cons hd rest ih =>
    rcases hd with ⟨u, inE⟩
    cases rest with
    | nil =>
      obtain ⟨_, rfl, _⟩ := hs
      simp [stackEdges]
    | cons hd2 rest2 =>
      rcases hd2 with ⟨w, inW⟩
      obtain ⟨_, hne, _, hs'⟩ := hs
      have hih := ih hs'
      have hse : stackEdges ((u, inE) :: (w, inW) :: rest2) =
          stackEdges ((w, inW) :: rest2) ++ [inE - 1] := by
        simp [stackEdges, hne]
      rw [hse, List.length_append, List.length_singleton, List.length_cons, hih]

theorem nodup_lt_length_le {l : List ℕ} {M : ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < M) :
    l.length ≤ M := by
  have hsub : l.Subset (List.range M) := fun x hx => List.mem_range.2 (hlt x hx)
  have hsp : l.Subperm (List.range M) := (List.subperm_of_subset hnd hsub)
  simpa [List.length_range] using hsp.length_le

theorem padZeros_pop {xs : List ℕ} {x cap : ℕ} (hle : xs.length + 1 ≤ cap) :
    (padZeros (xs ++ [x]) cap).set xs.length 0 = padZeros xs cap := by
  apply List.ext_getElem
  · rw [List.length_set, length_padZeros (by simp; omega), length_padZeros (by omega)]
  · intro j hj1 hj2
    by_cases hjx : j = xs.length
    · subst hjx
      rw [List.getElem_set_self]
      simp only [padZeros, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_replicate]
    · rw [List.getElem_set_ne (Ne.symm hjx)]
      rcases Nat.lt_or_gt_of_ne hjx with hlt | hgt
      · simp only [padZeros, List.getElem_append_left hlt,
          List.getElem_append_left (by simp; omega : j < (xs ++ [x]).length)]
      · simp only [padZeros, List.getElem_append_right (by simp; omega : (xs ++ [x]).length ≤ j),
          List.getElem_append_right (by omega : xs.length ≤ j), List.getElem_replicate]

/-! ### Helper 1: `hierEmit` -/

/-- Emit edge `e` (if `e < r`) into `out1` (when `parity = 0`) or `out2` (when `parity = 1`),
updating `(c0, c1, parity)` stored at `(state, state + 1, state + 2)`. -/
wram_def hierEmit (sub, r, out1, out2, state, e) {
  if e < r {
    edgeId := mem[sub + e]
    par := mem[state + 2]
    if par == 0 {
      c0 := mem[state]
      mem[out1 + c0] := edgeId
      mem[state] := c0 + 1
      mem[state + 2] := 1
    } else {
      c1 := mem[state + 1]
      mem[out2 + c1] := edgeId
      mem[state + 1] := c1 + 1
      mem[state + 2] := 0
    }
  } else {
    skip
  }
  return 0
}

/-- Specification of `hierEmit`: updates `(part0, part1, parity)` by `splitWalk sub.length par [e]`. -/
def hierEmitSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × Bool × ℕ × ℕ × ℕ) where
  pre := fun (sub, p0, p1, par, cap0, cap1, e) args =>
    ⨆ (sP : ℕ) (o1P : ℕ) (o2P : ℕ) (stP : ℕ),
      ⌜args = [sP, sub.length, o1P, o2P, stP, e] ∧
        p0.length ≤ cap0 ∧ p1.length ≤ cap1 ∧
        (e < sub.length → par = false → p0.length < cap0) ∧
        (e < sub.length → par = true → p1.length < cap1) ∧
        cap0 < 2 ^ w ∧ cap1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list sP sub *
      Assn.list o1P (padZeros (p0.map fun k => sub.getD k 0) cap0) *
      Assn.list o2P (padZeros (p1.map fun k => sub.getD k 0) cap1) *
      (stP ↦ p0.length) * ((stP + 1) ↦ p1.length) * ((stP + 2) ↦ if par then 1 else 0)
  post := fun (sub, p0, p1, par, cap0, cap1, e) args r =>
    let sp := splitWalk sub.length par [e]
    let p0' := p0 ++ sp.1
    let p1' := p1 ++ sp.2.1
    ⨆ (sP : ℕ) (o1P : ℕ) (o2P : ℕ) (stP : ℕ),
      ⌜args = [sP, sub.length, o1P, o2P, stP, e] ∧ r = 0⌝ *
      Assn.list sP sub *
      Assn.list o1P (padZeros (p0'.map fun k => sub.getD k 0) cap0) *
      Assn.list o2P (padZeros (p1'.map fun k => sub.getD k 0) cap1) *
      (stP ↦ p0'.length) * ((stP + 1) ↦ p1'.length) * ((stP + 2) ↦ if sp.2.2 then 1 else 0)

theorem hierEmit_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hierEmit) :
    MeetsPriv w p f ((hierEmitSpec w).withCost fun _ _ => 60) := by
  intro isPriv
  sep_enter ⟨sub, p0, p1, par, cap0, cap1, e⟩ with hp0 hp1 hlt0 hlt1 hc0w hc1w hw
  have hpad0 : (padZeros (p0.map fun k => sub.getD k 0) cap0).length = cap0 :=
    length_padZeros (by simp [hp0])
  have hpad1 : (padZeros (p1.map fun k => sub.getD k 0) cap1).length = cap1 :=
    length_padZeros (by simp [hp1])
  sep_step
  · -- `e < sub.length`
    cases par
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : p0.length < cap0 := hlt0 hcond rfl
      sep_run
      · simp only [splitWalk, hcond, ↓reduceIte, Bool.false_eq_true, List.map_append, List.map_cons,
          List.map_nil, List.getD_eq_getElem _ _ hcond]
        have hlen : (p0.map fun k => sub.getD k 0).length = p0.length := List.length_map ..
        rw [← hlen]; exact padZeros_set_append (by rw [hlen]; exact h0)
      · simp only [splitWalk, hcond, ↓reduceIte, Bool.false_eq_true, List.append_nil]
      · simp only [splitWalk, hcond, ↓reduceIte, Bool.false_eq_true, List.length_append,
          List.length_singleton, List.length_nil, Nat.add_zero, Bool.not_false]
        sep_entail
    · simp only [↓reduceIte]
      have h1 : p1.length < cap1 := hlt1 hcond rfl
      sep_run
      · simp only [splitWalk, hcond, ↓reduceIte, List.append_nil]
      · simp only [splitWalk, hcond, ↓reduceIte, List.map_append, List.map_cons,
          List.map_nil, List.getD_eq_getElem _ _ hcond]
        have hlen : (p1.map fun k => sub.getD k 0).length = p1.length := List.length_map ..
        rw [← hlen]; exact padZeros_set_append (by rw [hlen]; exact h1)
      · simp only [splitWalk, hcond, ↓reduceIte, List.length_append, List.length_singleton,
          List.length_nil, Nat.add_zero, Bool.not_true, Bool.false_eq_true]
        sep_entail
  · -- `sub.length ≤ e`
    have hnot : ¬ e < sub.length := by wr_omega
    sep_run
    · simp only [splitWalk, hnot, ↓reduceIte, List.append_nil]
    · simp only [splitWalk, hnot, ↓reduceIte, List.append_nil]
    · simp only [splitWalk, hnot, ↓reduceIte, List.length_append, List.length_nil, Nat.add_zero]
      sep_entail

theorem hierEmit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hierEmit) :
    Meets w p f ((hierEmitSpec w).withCost fun _ _ => 60) :=
  (hierEmit_meetsPriv hp).meets

/-! ### Helper 2: `hierOtherEnd` -/

/-- Compute the opposite endpoint of 0-based half-edge `h` in `augEdges es sub dummyEnd`. -/
wram_def hierOtherEnd (edges, sub, r, n, dummyEnd, h) {
  e := h / 2
  if e < r {
    idx := mem[sub + e]
    if h % 2 == 0 {
      w := mem[edges + idx + idx + 1]
    } else {
      w := mem[edges + idx + idx]
    }
  } else {
    if h % 2 == 0 {
      w := mem[dummyEnd + (e - r)]
    } else {
      w := n
    }
  }
  return w
}

/-- Specification of `hierOtherEnd`: returns `if h % 2 = 0 then ep.2 else ep.1` for
`ep = (augEdges es sub dummyEnd).getD (h / 2) (0, 0)`. -/
def hierOtherEndSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨n, es, sub, dummyEnd, dCap, h⟩ args =>
    ⨆ (eP : ℕ) (sP : ℕ) (dummyP : ℕ),
      ⌜args = [eP, sP, sub.length, n, dummyP, h] ∧
        (∀ x ∈ sub, x < es.length) ∧
        dummyEnd.length ≤ dCap ∧
        h / 2 < sub.length + dummyEnd.length ∧
        2 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list dummyP (padZeros dummyEnd dCap)
  post := fun ⟨n, es, sub, dummyEnd, dCap, h⟩ args r =>
    let ep := (augEdges es sub dummyEnd).getD (h / 2) (0, 0)
    ⨆ (eP : ℕ) (sP : ℕ) (dummyP : ℕ),
      ⌜args = [eP, sP, sub.length, n, dummyP, h] ∧
        r = if h % 2 = 0 then ep.2 else ep.1⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list dummyP (padZeros dummyEnd dCap)

theorem augEdges_getD_real {n : ℕ} {es : List (Fin n × Fin n)} {sub dummyEnd : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) {e : ℕ} (he : e < sub.length) :
    (augEdges es sub dummyEnd).getD e (0, 0) =
      ((es[sub[e]]'(hsub _ (List.getElem_mem he))).1.val,
       (es[sub[e]]'(hsub _ (List.getElem_mem he))).2.val) := by
  have hlen_real : ((subgraphEdges es sub).map fun p => (p.1.val, p.2.val)).length = sub.length := by
    rw [List.length_map, subgraphEdges_length hsub]
  unfold augEdges
  have hlt : e < ((subgraphEdges es sub).map (fun p => (p.1.val, p.2.val)) ++
      dummyEnd.map fun u => (n, u)).length := by
    rw [List.length_append, hlen_real]; omega
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_left (by rw [hlen_real]; exact he),
    List.getElem_map, subgraphEdges_getElem hsub he]

theorem augEdges_getD_dummy {n : ℕ} {es : List (Fin n × Fin n)} {sub dummyEnd : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) {e : ℕ}
    (hge : sub.length ≤ e) (hlt : e < sub.length + dummyEnd.length) :
    (augEdges es sub dummyEnd).getD e (0, 0) = (n, dummyEnd[e - sub.length]'(by omega)) := by
  have hlen_real : ((subgraphEdges es sub).map fun p => (p.1.val, p.2.val)).length = sub.length := by
    rw [List.length_map, subgraphEdges_length hsub]
  unfold augEdges
  have hlen : e < ((subgraphEdges es sub).map (fun p => (p.1.val, p.2.val)) ++
      dummyEnd.map fun u => (n, u)).length := by
    rw [List.length_append, hlen_real, List.length_map]; omega
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_append_right (by rw [hlen_real]; exact hge),
    List.getElem_map]
  simp only [hlen_real]

theorem hierOtherEnd_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hierOtherEnd) :
    MeetsPriv w p f ((hierOtherEndSpec w).withCost fun _ _ => 60) := by
  intro isPriv
  sep_enter ⟨n, es, sub, dummyEnd, dCap, h⟩ with hsub hdCap hhlt hw2
  have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
    rw [length_edgeCells, length_toNatEdges]
  have hpadD : (padZeros dummyEnd dCap).length = dCap := length_padZeros hdCap
  sep_step; sep_step
  · -- Real edge: `h / 2 < sub.length`
    have he : h / 2 < sub.length := by wr_omega
    have hidx_lt : sub[h / 2] < es.length := hsub _ (List.getElem_mem he)
    have hep := augEdges_getD_real (dummyEnd := dummyEnd) hsub he
    sep_run
    · -- `h % 2 = 0`
      rw [hep, ite_eq_left_iff.2 fun h => absurd hcond_1 h, hw_1]
      have hidx_eq : idx = sub[h / 2] := hidx
      simp only [hidx_eq]
      rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact hidx_lt),
        (toNatEdges_getD hidx_lt).2]
    · -- `h % 2 ≠ 0`
      rw [hep, ite_eq_right_iff.2 fun h => absurd h hcond_1, hw_1]
      have hidx_eq : idx = sub[h / 2] := hidx
      simp only [hidx_eq]
      rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact hidx_lt),
        (toNatEdges_getD hidx_lt).1]
  · -- Dummy edge: `sub.length ≤ h / 2`
    have hge : sub.length ≤ h / 2 := by wr_omega
    have hep := augEdges_getD_dummy hsub hge hhlt
    sep_step
    · -- `h % 2 = 0`
      sep_run
      rw [hep, ite_eq_left_iff.2 fun h => absurd hcond_1 h, hw_1]
      simp only [padZeros, List.getElem_append_left (by wr_omega : h / 2 - sub.length < dummyEnd.length)]
    · -- `h % 2 ≠ 0`
      sep_run
      rw [hep, ite_eq_right_iff.2 fun h => absurd h hcond_1]

theorem hierOtherEnd_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some hierOtherEnd) :
    Meets w p f ((hierOtherEndSpec w).withCost fun _ _ => 60) :=
  (hierOtherEnd_meetsPriv hp).meets

/-! ### Main tour procedure: `hierholzerTour` -/

/-- Run one iterative Hierholzer tour starting from `s0`, advancing `head` cursors in place,
marking `used`, emitting real edges (`< r`) via `emitP`, and zeroing `(vStack, eStack)` as they pop. -/
wram_def hierholzerTour (emitP otherP : ℕ)
    (edges, sub, r, n, head, next, dummyEnd, used, vStack, eStack, out1, out2, state, s0) {
  mem[vStack] := s0
  mem[eStack] := 0
  sp := 1
  while sp {
    u := mem[vStack + (sp - 1)]
    inE := mem[eStack + (sp - 1)]
    p := mem[head + u]
    if p == 0 {
      sp := sp - 1
      mem[vStack + sp] := 0
      mem[eStack + sp] := 0
      if inE == 0 {
        skip
      } else {
        r1 := emitP(sub, r, out1, out2, state, inE - 1)
      }
    } else {
      h := p - 1
      nxt := mem[next + h]
      mem[head + u] := nxt
      e := h / 2
      ue := mem[used + e]
      if ue == 0 {
        mem[used + e] := 1
        w := otherP(edges, sub, r, n, dummyEnd, h)
        mem[vStack + sp] := w
        mem[eStack + sp] := e + 1
        sp := sp + 1
      } else {
        skip
      }
    }
  }
  return 0
}

/-- Input bundle for `hierholzerTourSpec`. -/
structure HierTourArg where
  n : ℕ
  es : List (Fin n × Fin n)
  sub : List ℕ
  dummyEnd : List ℕ
  next : List ℕ
  head : List ℕ
  used : List ℕ
  prevUsed : List ℕ
  p0 : List ℕ
  p1 : List ℕ
  par : Bool
  dCap : ℕ
  stkCap : ℕ
  cap0 : ℕ
  cap1 : ℕ
  s0 : ℕ

/-- Final state of one Hierholzer tour with canonical fuel `4 * E.length + 1`. -/
def hierTourEnd (a : HierTourArg) : HierState :=
  let E := augEdges a.es a.sub a.dummyEnd
  hierRun E a.next (4 * E.length + 1) ⟨a.head, a.used, [(a.s0, 0)], []⟩

/-- Specification of `hierholzerTour`: executes one full Hierholzer tour from `s0`, matching
`hierRun E next (4 * E.length + 1) ⟨head, used, [(s0, 0)], []⟩` and emitting its real edges via
`splitWalk`, restoring `(vStack, eStack)` to all zeros, in amortized time
`O((remChainSum head - remChainSum hst_fin.head) + 1)`. -/
def hierholzerTourSpec (w : ℕ) : Spec HierTourArg where
  pre := fun a args =>
    let E := augEdges a.es a.sub a.dummyEnd
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (dummyP : ℕ) (usedP : ℕ)
      (vStkP : ℕ) (eStkP : ℕ) (o1P : ℕ) (o2P : ℕ) (stP : ℕ),
      ⌜args = [eP, sP, a.sub.length, a.n, headP, nextP, dummyP, usedP,
          vStkP, eStkP, o1P, o2P, stP, a.s0] ∧
        (∀ x ∈ a.sub, x < a.es.length) ∧
        EvenGraph (a.n + 1) E a.next ∧
        BetweenToursInv (a.n + 1) E a.next a.head a.used a.prevUsed ∧
        2 * E.length ≤ a.next.length ∧
        a.dummyEnd.length ≤ a.dCap ∧
        E.length + 1 ≤ a.stkCap ∧
        a.s0 < a.n + 1 ∧
        (a.p0 ++ a.p1).Perm (a.prevUsed.filter (· < a.sub.length)) ∧
        a.p0.length = (if a.par then a.p1.length + 1 else a.p1.length) ∧
        (a.sub.length + 1) / 2 ≤ a.cap0 ∧
        a.sub.length / 2 ≤ a.cap1 ∧
        a.stkCap < 2 ^ w ∧ E.length + 1 < 2 ^ w ∧
        a.cap0 < 2 ^ w ∧ a.cap1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list sP a.sub *
      Assn.list headP a.head *
      Assn.list nextP a.next *
      Assn.list dummyP (padZeros a.dummyEnd a.dCap) *
      Assn.list usedP a.used *
      Assn.list vStkP (List.replicate a.stkCap 0) *
      Assn.list eStkP (List.replicate a.stkCap 0) *
      Assn.list o1P (padZeros (a.p0.map fun k => a.sub.getD k 0) a.cap0) *
      Assn.list o2P (padZeros (a.p1.map fun k => a.sub.getD k 0) a.cap1) *
      (stP ↦ a.p0.length) * ((stP + 1) ↦ a.p1.length) * ((stP + 2) ↦ if a.par then 1 else 0)
  post := fun a args r =>
    let hst := hierTourEnd a
    let sp := splitWalk a.sub.length a.par hst.out
    let p0' := a.p0 ++ sp.1
    let p1' := a.p1 ++ sp.2.1
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (dummyP : ℕ) (usedP : ℕ)
      (vStkP : ℕ) (eStkP : ℕ) (o1P : ℕ) (o2P : ℕ) (stP : ℕ),
      ⌜args = [eP, sP, a.sub.length, a.n, headP, nextP, dummyP, usedP,
          vStkP, eStkP, o1P, o2P, stP, a.s0] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list sP a.sub *
      Assn.list headP hst.head *
      Assn.list nextP a.next *
      Assn.list dummyP (padZeros a.dummyEnd a.dCap) *
      Assn.list usedP hst.used *
      Assn.list vStkP (List.replicate a.stkCap 0) *
      Assn.list eStkP (List.replicate a.stkCap 0) *
      Assn.list o1P (padZeros (p0'.map fun k => a.sub.getD k 0) a.cap0) *
      Assn.list o2P (padZeros (p1'.map fun k => a.sub.getD k 0) a.cap1) *
      (stP ↦ p0'.length) * ((stP + 1) ↦ p1'.length) * ((stP + 2) ↦ if sp.2.2 then 1 else 0)

/-- Amortized cost of one `hierholzerTour` call: proportional to the decrease in `remChainSum`. -/
def hierTourCost (a : HierTourArg) : ℕ :=
  let E := augEdges a.es a.sub a.dummyEnd
  let hst := hierTourEnd a
  400 * (remChainSum (a.n + 1) E.length a.head a.next -
    remChainSum (a.n + 1) E.length hst.head a.next) + 260

private def hierBranchA (emitP otherP : ℕ) : Stmt :=
  match hierholzerTour emitP otherP with
  | .seq _ (.seq _ (.seq _ (.seq (.loop _ (.seq _ (.seq _ (.seq _ (.cond _ sA _))))) _))) => sA
  | _ => .nop

private def hierBranchB (emitP otherP : ℕ) : Stmt :=
  match hierholzerTour emitP otherP with
  | .seq _ (.seq _ (.seq _ (.seq (.loop _ (.seq _ (.seq _ (.seq _ (.cond _ _ sB))))) _))) => sB
  | _ => .nop

private theorem hier_init_facts {a : HierTourArg}
    (hsub : ∀ x ∈ a.sub, x < a.es.length)
    (hG : EvenGraph (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.next)
    (hbt : BetweenToursInv (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.next a.head a.used a.prevUsed)
    (hs0 : a.s0 < a.n + 1)
    (hperm0 : (a.p0 ++ a.p1).Perm (a.prevUsed.filter (· < a.sub.length)))
    (hbal0 : a.p0.length = if a.par then a.p1.length + 1 else a.p1.length)
    (hcap0 : (a.sub.length + 1) / 2 ≤ a.cap0) (hcap1 : a.sub.length / 2 ≤ a.cap1) :
    let E := augEdges a.es a.sub a.dummyEnd
    let hst0 : HierState := ⟨a.head, a.used, [(a.s0, 0)], []⟩
    let Rfin := remChainSum (a.n + 1) E.length (hierTourEnd a).head a.next
    E.length = a.sub.length + a.dummyEnd.length ∧
    remChainSum (a.n + 1) E.length a.head a.next ≤ 2 * E.length ∧
    HierInv (a.n + 1) E a.next a.prevUsed a.s0 hst0 ∧
    Rfin ≤ remChainSum (a.n + 1) E.length a.head a.next ∧
    a.p0.length ≤ a.cap0 ∧ a.p1.length ≤ a.cap1 := by
  set E := augEdges a.es a.sub a.dummyEnd
  set hst0 : HierState := ⟨a.head, a.used, [(a.s0, 0)], []⟩
  have hElen : E.length = a.sub.length + a.dummyEnd.length := by
    unfold E augEdges; rw [List.length_append, List.length_map, List.length_map,
      subgraphEdges_length hsub]
  have hR0_le : remChainSum (a.n + 1) E.length a.head a.next ≤ 2 * E.length :=
    remChainSum_le_of_sub hbt.head_sub hG.next_dec hbt.head_le
  have hinit_inv : HierInv (a.n + 1) E a.next a.prevUsed a.s0 hst0 :=
    ⟨hbt.head_len, hbt.used_len, hbt.head_le, Or.inr ⟨rfl, rfl, hs0⟩,
      ⟨a.s0, hs0, .nil a.s0, fun h => by simp at h⟩,
      by simpa [hst0, stackEdges] using hbt.prev_nodup,
      by simpa [hst0, stackEdges] using hbt.prev_lt,
      fun e he => by simpa [hst0, stackEdges] using hbt.used_iff e he,
      hbt.head_sub, hbt.popped_used, hbt.prev_head_zero,
      fun _ h => by simp [hst0] at h, fun h => by simp [hst0] at h⟩
  have hRfin_le0 : remChainSum (a.n + 1) E.length (hierTourEnd a).head a.next ≤
      remChainSum (a.n + 1) E.length a.head a.next :=
    remChainSum_hierRun_le hG hbt.prev_even (4 * E.length + 1) hst0 hinit_inv
  have hfilt : (a.prevUsed.filter (· < a.sub.length)).length ≤ a.sub.length :=
    nodup_lt_length_le (hbt.prev_nodup.filter _) fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2
  have hlen := hperm0.length_eq
  rw [List.length_append] at hlen
  refine ⟨hElen, hR0_le, hinit_inv, hRfin_le0, ?_, ?_⟩ <;> (split_ifs at hbal0 <;> omega)

private theorem hier_step_meta {a : HierTourArg} {hst : HierState} {uVal inEVal : ℕ}
    {rest : List (ℕ × ℕ)}
    (hG : EvenGraph (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.next)
    (hbt : BetweenToursInv (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.next a.head a.used a.prevUsed)
    (hinv : HierInv (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.next a.prevUsed a.s0 hst)
    (hfin : hierRun (augEdges a.es a.sub a.dummyEnd) a.next
      (hierMeasure (a.n + 1) (augEdges a.es a.sub a.dummyEnd).length a.next hst) hst = hierTourEnd a)
    (hstk_eq : hst.stack = (uVal, inEVal) :: rest)
    (hstkCap : (augEdges a.es a.sub a.dummyEnd).length + 1 ≤ a.stkCap)
    (hperm0 : (a.p0 ++ a.p1).Perm (a.prevUsed.filter (· < a.sub.length)))
    (hbal0 : a.p0.length = if a.par then a.p1.length + 1 else a.p1.length)
    (hcap0 : (a.sub.length + 1) / 2 ≤ a.cap0) (hcap1 : a.sub.length / 2 ≤ a.cap1) :
    let E := augEdges a.es a.sub a.dummyEnd
    let hst' := hierStep E a.next hst
    let Rfin := remChainSum (a.n + 1) E.length (hierTourEnd a).head a.next
    let sp := splitWalk a.sub.length a.par hst.out
    let p0 := a.p0 ++ sp.1
    let p1 := a.p1 ++ sp.2.1
    HierInv (a.n + 1) E a.next a.prevUsed a.s0 hst' ∧
    hierMeasure (a.n + 1) E.length a.next hst' < hierMeasure (a.n + 1) E.length a.next hst ∧
    hierRun E a.next (hierMeasure (a.n + 1) E.length a.next hst') hst' = hierTourEnd a ∧
    2 * Rfin ≤ hierMeasure (a.n + 1) E.length a.next hst' ∧
    StackValid (a.n + 1) E a.s0 ((uVal, inEVal) :: rest) ∧
    hst.stack.length ≤ E.length + 1 ∧
    (padZeros (hst.stack.map Prod.fst).reverse a.stkCap).getD (hst.stack.length - 1) 0 = uVal ∧
    (padZeros (hst.stack.map Prod.snd).reverse a.stkCap).getD (hst.stack.length - 1) 0 = inEVal ∧
    p0.length = (if sp.2.2 then p1.length + 1 else p1.length) ∧
    (p0 ++ p1).Perm ((hst.out ++ a.prevUsed).filter (· < a.sub.length)) ∧
    p0.length ≤ a.cap0 ∧ p1.length ≤ a.cap1 := by
  set E := augEdges a.es a.sub a.dummyEnd
  set hst' := hierStep E a.next hst
  have hstk_ne : hst.stack ≠ [] := by rw [hstk_eq]; exact List.cons_ne_nil _ _
  have hinv_next : HierInv (a.n + 1) E a.next a.prevUsed a.s0 hst' :=
    hierStep_inv hG hbt.prev_even hinv hstk_ne
  have hmeas_dec : hierMeasure (a.n + 1) E.length a.next hst' <
      hierMeasure (a.n + 1) E.length a.next hst :=
    hierStep_measure hG hinv hstk_ne
  have hfin_next : hierRun E a.next (hierMeasure (a.n + 1) E.length a.next hst') hst' = hierTourEnd a := by
    have hrun_n := hierRun_inv hG hbt.prev_even
      (hierMeasure (a.n + 1) E.length a.next hst') hst' hinv_next le_rfl
    obtain ⟨m, hm⟩ : ∃ m, hierMeasure (a.n + 1) E.length a.next hst = m + 1 :=
      ⟨hierMeasure (a.n + 1) E.length a.next hst - 1, by omega⟩
    have h1 : hierRun E a.next (m + 1) hst = hierRun E a.next m hst' := by
      simp [hierRun, hstk_eq, hst']
    have h2 := hierRun_eq_of_nil E a.next (by omega : hierMeasure (a.n + 1) E.length a.next hst' ≤ m)
      hrun_n.1
    rw [← hfin, hm, h1, h2]
  have hRfin_le_next : 2 * remChainSum (a.n + 1) E.length (hierTourEnd a).head a.next ≤
      hierMeasure (a.n + 1) E.length a.next hst' := by
    have hle := remChainSum_hierRun_le hG hbt.prev_even
      (hierMeasure (a.n + 1) E.length a.next hst') hst' hinv_next
    rw [hfin_next] at hle; unfold hierMeasure; omega
  have hsv : StackValid (a.n + 1) E a.s0 ((uVal, inEVal) :: rest) := by
    rcases hinv.stack_valid with h0 | hsv
    · simp [hstk_eq] at h0
    · rwa [hstk_eq] at hsv
  have hstk_le : hst.stack.length ≤ E.length + 1 := by
    have h1 := hsv.length_eq
    have h2 : (stackEdges hst.stack).length ≤ E.length :=
      nodup_lt_length_le ((List.nodup_append.1 (List.nodup_append.1 hinv.all_nodup).1).1)
        fun x hx => hinv.all_lt x (List.mem_append_left _ (List.mem_append_left _ hx))
    rw [hstk_eq] at h2 ⊢; omega
  have htop_v : (padZeros (hst.stack.map Prod.fst).reverse a.stkCap).getD (hst.stack.length - 1) 0 = uVal := by
    have hlen : hst.stack.length = rest.length + 1 := by rw [hstk_eq]; simp
    have hlt : hst.stack.length - 1 < (padZeros (hst.stack.map Prod.fst).reverse a.stkCap).length := by
      rw [length_padZeros (by simp; omega)]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    have h1 : (hst.stack.map Prod.fst).reverse = (rest.map Prod.fst).reverse ++ [uVal] := by
      rw [hstk_eq]; simp
    have h2 : hst.stack.length - 1 = (rest.map Prod.fst).reverse.length := by rw [hstk_eq]; simp
    simp only [padZeros, h1, List.getElem_append_left
      (by simp [hstk_eq] : hst.stack.length - 1 < ((rest.map Prod.fst).reverse ++ [uVal]).length)]
    simp only [h2, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
  have htop_e : (padZeros (hst.stack.map Prod.snd).reverse a.stkCap).getD (hst.stack.length - 1) 0 = inEVal := by
    have hlen : hst.stack.length = rest.length + 1 := by rw [hstk_eq]; simp
    have hlt : hst.stack.length - 1 < (padZeros (hst.stack.map Prod.snd).reverse a.stkCap).length := by
      rw [length_padZeros (by simp; omega)]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    have h1 : (hst.stack.map Prod.snd).reverse = (rest.map Prod.snd).reverse ++ [inEVal] := by
      rw [hstk_eq]; simp
    have h2 : hst.stack.length - 1 = (rest.map Prod.snd).reverse.length := by rw [hstk_eq]; simp
    simp only [padZeros, h1, List.getElem_append_left
      (by simp [hstk_eq] : hst.stack.length - 1 < ((rest.map Prod.snd).reverse ++ [inEVal]).length)]
    simp only [h2, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
  set sp := splitWalk a.sub.length a.par hst.out
  set p0 := a.p0 ++ sp.1
  set p1 := a.p1 ++ sp.2.1
  have hbal_cur : p0.length = if sp.2.2 then p1.length + 1 else p1.length := by
    simpa [p0, p1, List.length_append] using splitWalk_parity_bal (r := a.sub.length) (w := hst.out) hbal0
  have hperm_cur : (p0 ++ p1).Perm ((hst.out ++ a.prevUsed).filter (· < a.sub.length)) := by
    have h1 : (p0 ++ p1).Perm ((a.p0 ++ a.p1) ++ (sp.1 ++ sp.2.1)) := by
      simp only [p0, p1]
      have ha : (a.p0 ++ sp.1) ++ (a.p1 ++ sp.2.1) = a.p0 ++ ((sp.1 ++ a.p1) ++ sp.2.1) := by
        simp [List.append_assoc]
      have hb : (a.p0 ++ a.p1) ++ (sp.1 ++ sp.2.1) = a.p0 ++ ((a.p1 ++ sp.1) ++ sp.2.1) := by
        simp [List.append_assoc]
      rw [ha, hb]
      exact List.Perm.append_left _ (List.Perm.append_right _ List.perm_append_comm)
    have h2 : ((a.p0 ++ a.p1) ++ (sp.1 ++ sp.2.1)).Perm
        (a.prevUsed.filter (· < a.sub.length) ++ hst.out.filter (· < a.sub.length)) :=
      hperm0.append (splitWalk_perm a.par hst.out)
    exact (h1.trans h2).trans (by rw [List.filter_append]; exact List.perm_append_comm)
  have hp01_le : p0.length ≤ a.cap0 ∧ p1.length ≤ a.cap1 := by
    have hlen := hperm_cur.length_eq
    have hnd_op : (hst.out ++ a.prevUsed).Nodup :=
      (List.nodup_append.1 (by simpa [List.append_assoc] using hinv.all_nodup)).2.1
    have hfilt : ((hst.out ++ a.prevUsed).filter (· < a.sub.length)).length ≤ a.sub.length :=
      nodup_lt_length_le (hnd_op.filter _) fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2
    rw [List.length_append] at hlen; split_ifs at hbal_cur <;> omega
  exact ⟨hinv_next, hmeas_dec, hfin_next, hRfin_le_next, hsv, hstk_le, htop_v, htop_e,
    hbal_cur, hperm_cur, hp01_le.1, hp01_le.2⟩

private theorem hier_pop_padZeros {stk rest : List (ℕ × ℕ)} {uVal inEVal stkCap : ℕ}
    (hstk_eq : stk = (uVal, inEVal) :: rest) (hstk_le : stk.length ≤ stkCap) :
    (padZeros (stk.map Prod.fst).reverse stkCap).set (stk.length - 1) 0 =
      padZeros (rest.map Prod.fst).reverse stkCap ∧
    (padZeros (stk.map Prod.snd).reverse stkCap).set (stk.length - 1) 0 =
      padZeros (rest.map Prod.snd).reverse stkCap := by
  have h1 : (stk.map Prod.fst).reverse = (rest.map Prod.fst).reverse ++ [uVal] := by rw [hstk_eq]; simp
  have h2 : stk.length - 1 = (rest.map Prod.fst).reverse.length := by rw [hstk_eq]; simp
  have h3 : (stk.map Prod.snd).reverse = (rest.map Prod.snd).reverse ++ [inEVal] := by rw [hstk_eq]; simp
  have h4 : stk.length - 1 = (rest.map Prod.snd).reverse.length := by rw [hstk_eq]; simp
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; exact padZeros_pop (by simp [hstk_eq] at hstk_le ⊢; omega)
  · rw [h3, h4]; exact padZeros_pop (by simp [hstk_eq] at hstk_le ⊢; omega)

private theorem hier_emit_caps {a : HierTourArg} {hst : HierState} {uVal inEVal : ℕ}
    {rest : List (ℕ × ℕ)}
    (hinv : HierInv (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.next a.prevUsed a.s0 hst)
    (hstk_eq : hst.stack = (uVal, inEVal) :: rest) (hinE_ne : inEVal ≠ 0)
    (hperm_cur : ((a.p0 ++ (splitWalk a.sub.length a.par hst.out).1) ++
      (a.p1 ++ (splitWalk a.sub.length a.par hst.out).2.1)).Perm
      ((hst.out ++ a.prevUsed).filter (· < a.sub.length)))
    (hbal_cur : (a.p0 ++ (splitWalk a.sub.length a.par hst.out).1).length =
      if (splitWalk a.sub.length a.par hst.out).2.2 then
        (a.p1 ++ (splitWalk a.sub.length a.par hst.out).2.1).length + 1
      else (a.p1 ++ (splitWalk a.sub.length a.par hst.out).2.1).length)
    (hcap0 : (a.sub.length + 1) / 2 ≤ a.cap0) (hcap1 : a.sub.length / 2 ≤ a.cap1) :
    let sp := splitWalk a.sub.length a.par hst.out
    (inEVal - 1 < a.sub.length → sp.2.2 = false → (a.p0 ++ sp.1).length < a.cap0) ∧
    (inEVal - 1 < a.sub.length → sp.2.2 = true → (a.p1 ++ sp.2.1).length < a.cap1) := by
  have hlt_emit : inEVal - 1 < a.sub.length →
      (a.p0 ++ (splitWalk a.sub.length a.par hst.out).1).length +
      (a.p1 ++ (splitWalk a.sub.length a.par hst.out).2.1).length < a.sub.length := by
    intro hlt_r
    have hmem_se : inEVal - 1 ∈ stackEdges hst.stack := by
      rw [hstk_eq]; simp [stackEdges, hinE_ne]
    have hnot_op : inEVal - 1 ∉ hst.out ++ a.prevUsed := by
      have hnd := List.nodup_append.1 (by simpa [List.append_assoc] using hinv.all_nodup)
      exact fun h => hnd.2.2 _ hmem_se _ h rfl
    have hnd_op : (hst.out ++ a.prevUsed).Nodup :=
      (List.nodup_append.1 (by simpa [List.append_assoc] using hinv.all_nodup)).2.1
    have hnd_cons : ((inEVal - 1) :: (hst.out ++ a.prevUsed).filter (· < a.sub.length)).Nodup :=
      List.nodup_cons.2 ⟨fun h => hnot_op (List.mem_filter.1 h).1, hnd_op.filter _⟩
    have hlen_le : ((inEVal - 1) :: (hst.out ++ a.prevUsed).filter (· < a.sub.length)).length ≤
        a.sub.length :=
      nodup_lt_length_le hnd_cons fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hlt_r
        · exact of_decide_eq_true (List.mem_filter.1 hx').2
    have hplen := hperm_cur.length_eq
    rw [List.length_append] at hplen; simp only [List.length_cons] at hlen_le; omega
  refine ⟨fun hlt hpf => ?_, fun hlt hpt => ?_⟩
  · have := hlt_emit hlt; rw [hpf] at hbal_cur; simp only [Bool.false_eq_true, ↓reduceIte] at hbal_cur; omega
  · have := hlt_emit hlt; rw [hpt] at hbal_cur; simp only [↓reduceIte] at hbal_cur; omega

private theorem hier_push_stk_lt {a : HierTourArg} {hst : HierState} {uVal inEVal pVal : ℕ}
    {rest : List (ℕ × ℕ)}
    (hinv : HierInv (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.next a.prevUsed a.s0 hst)
    (hsv : StackValid (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.s0 ((uVal, inEVal) :: rest))
    (hstk_eq : hst.stack = (uVal, inEVal) :: rest)
    (hstkCap : (augEdges a.es a.sub a.dummyEnd).length + 1 ≤ a.stkCap)
    (he_lt : (pVal - 1) / 2 < (augEdges a.es a.sub a.dummyEnd).length)
    (hue0 : hst.used.getD ((pVal - 1) / 2) 0 = 0) :
    hst.stack.length < a.stkCap := by
  have hnot_used : (pVal - 1) / 2 ∉ stackEdges hst.stack := fun hmem =>
    (hinv.used_iff _ he_lt).2 (List.mem_append_left _ (List.mem_append_left _ hmem)) hue0
  have hnd_se : (stackEdges hst.stack).Nodup :=
    (List.nodup_append.1 (List.nodup_append.1 hinv.all_nodup).1).1
  have hle := nodup_lt_length_le (List.nodup_cons.2 ⟨hnot_used, hnd_se⟩) fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact he_lt
    · exact hinv.all_lt x (List.mem_append_left _ (List.mem_append_left _ hx'))
  have h1 := hsv.length_eq
  rw [hstk_eq] at hle ⊢; simp only [List.length_cons] at hle h1 ⊢; omega

/-- Branch A (`p = 0`, pop stack and optionally emit real edge) of `hierholzerTour`'s `while` body. -/
private theorem hier_branchA_se {w : ℕ} {p : Program} {emitP otherP : ℕ} (isPriv : ℕ → Bool)
    {a : HierTourArg} {hst : HierState} {uVal inEVal : ℕ} {rest : List (ℕ × ℕ)}
    {eP sP headP nextP dummyP usedP vStkP eStkP o1P o2P stP tr1 th tnxt te tue tw : ℕ}
    {c : ℤ}
    (hemit : OMeets (Oracle.priv isPriv) w p emitP
      (((hierEmitSpec w).withCost fun _ _ => 60).toOSpec Unit))
    (hinv : HierInv (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.next a.prevUsed a.s0 hst)
    (hstk_eq : hst.stack = (uVal, inEVal) :: rest)
    (hp0_eq : hst.head.getD uVal 0 = 0)
    (hstk_le : hst.stack.length ≤ a.stkCap)
    (hperm_cur : ((a.p0 ++ (splitWalk a.sub.length a.par hst.out).1) ++
      (a.p1 ++ (splitWalk a.sub.length a.par hst.out).2.1)).Perm
      ((hst.out ++ a.prevUsed).filter (· < a.sub.length)))
    (hbal_cur : (a.p0 ++ (splitWalk a.sub.length a.par hst.out).1).length =
      if (splitWalk a.sub.length a.par hst.out).2.2 then
        (a.p1 ++ (splitWalk a.sub.length a.par hst.out).2.1).length + 1
      else (a.p1 ++ (splitWalk a.sub.length a.par hst.out).2.1).length)
    (hp0_le : (a.p0 ++ (splitWalk a.sub.length a.par hst.out).1).length ≤ a.cap0)
    (hp1_le : (a.p1 ++ (splitWalk a.sub.length a.par hst.out).2.1).length ≤ a.cap1)
    (hcap0 : (a.sub.length + 1) / 2 ≤ a.cap0) (hcap1 : a.sub.length / 2 ≤ a.cap1)
    (hc0W : a.cap0 < 2 ^ w) (hc1W : a.cap1 < 2 ^ w) (hw2 : 2 < 2 ^ w) :
    let E := augEdges a.es a.sub a.dummyEnd
    let hst' := hierStep E a.next hst
    let sp := splitWalk a.sub.length a.par hst.out
    let sp' := splitWalk a.sub.length a.par hst'.out
    let p0 := a.p0 ++ sp.1
    let p1 := a.p1 ++ sp.2.1
    let p0' := a.p0 ++ sp'.1
    let p1' := a.p1 ++ sp'.2.1
    OSE (Oracle.priv isPriv) w p []
      [eP, sP, a.sub.length, a.n, headP, nextP, dummyP, usedP,
       vStkP, eStkP, o1P, o2P, stP, a.s0,
       hst.stack.length, uVal, inEVal, 0, tr1, th, tnxt, te, tue, tw]
      () c
      [Assn.list eP (edgeCells (toNatEdges a.es)),
       Assn.list sP a.sub,
       Assn.list headP hst.head,
       Assn.list nextP a.next,
       Assn.list dummyP (padZeros a.dummyEnd a.dCap),
       Assn.list usedP hst.used,
       Assn.list vStkP (padZeros (hst.stack.map Prod.fst).reverse a.stkCap),
       Assn.list eStkP (padZeros (hst.stack.map Prod.snd).reverse a.stkCap),
       Assn.list o1P (padZeros (p0.map fun k => a.sub.getD k 0) a.cap0),
       Assn.list o2P (padZeros (p1.map fun k => a.sub.getD k 0) a.cap1),
       stP ↦ p0.length,
       (stP + 1) ↦ p1.length,
       (stP + 2) ↦ if sp.2.2 then 1 else 0]
      (hierBranchA emitP otherP)
      (fun o ρ _ => ⨆ (r1' : ℕ),
        ⌜o = .normal ∧ ρ = argRegs [eP, sP, a.sub.length, a.n, headP, nextP, dummyP, usedP,
          vStkP, eStkP, o1P, o2P, stP, a.s0,
          hst'.stack.length, uVal, inEVal, 0, r1', th, tnxt, te, tue, tw]⌝ *
        $ (c - 105) *
        Assn.list eP (edgeCells (toNatEdges a.es)) *
        Assn.list sP a.sub *
        Assn.list headP hst'.head *
        Assn.list nextP a.next *
        Assn.list dummyP (padZeros a.dummyEnd a.dCap) *
        Assn.list usedP hst'.used *
        Assn.list vStkP (padZeros (hst'.stack.map Prod.fst).reverse a.stkCap) *
        Assn.list eStkP (padZeros (hst'.stack.map Prod.snd).reverse a.stkCap) *
        Assn.list o1P (padZeros (p0'.map fun k => a.sub.getD k 0) a.cap0) *
        Assn.list o2P (padZeros (p1'.map fun k => a.sub.getD k 0) a.cap1) *
        (stP ↦ p0'.length) *
        ((stP + 1) ↦ p1'.length) *
        ((stP + 2) ↦ if sp'.2.2 then 1 else 0)) := by
  dsimp only [hierBranchA, hierholzerTour]
  set E := augEdges a.es a.sub a.dummyEnd
  set hst' := hierStep E a.next hst
  set sp := splitWalk a.sub.length a.par hst.out
  set p0 := a.p0 ++ sp.1
  set p1 := a.p1 ++ sp.2.1
  have hvStk_len : (padZeros (hst.stack.map Prod.fst).reverse a.stkCap).length = a.stkCap :=
    length_padZeros (by simp; omega)
  have heStk_len : (padZeros (hst.stack.map Prod.snd).reverse a.stkCap).length = a.stkCap :=
    length_padZeros (by simp; omega)
  obtain ⟨hpop_v, hpop_e⟩ := hier_pop_padZeros hstk_eq hstk_le
  have hsp_pos : 1 ≤ hst.stack.length := by rw [hstk_eq]; simp
  sep_step; sep_step; sep_step; sep_step
  · -- Branch A1: `inEVal = 0`
    have hstep_eq : hst' = { head := hst.head, used := hst.used, stack := rest, out := hst.out } := by
      simp only [hst', hierStep, hstk_eq, hp0_eq, hcond, ↓reduceIte]
    sep_apply (congrArg (Assn.list vStkP) hpop_v)
    sep_apply (congrArg (Assn.list eStkP) hpop_e)
    have hhd_r : hst.head = hst'.head := by rw [hstep_eq]
    have hus_r : hst.used = hst'.used := by rw [hstep_eq]
    have hstk_r : rest = hst'.stack := by rw [hstep_eq]
    have hsp_r : sp = splitWalk a.sub.length a.par hst'.out := by rw [hstep_eq]
    have hp0_r : p0 = a.p0 ++ (splitWalk a.sub.length a.par hst'.out).1 := by rw [hstep_eq]
    have hp1_r : p1 = a.p1 ++ (splitWalk a.sub.length a.par hst'.out).2.1 := by rw [hstep_eq]
    rw [hhd_r, hus_r, hstk_r, hp0_r, hp1_r, hsp_r]
    sep_step
    · rw [hstep_eq]; dsimp only; rw [hx, hstk_eq]; simp
  · -- Branch A2: `inEVal ≠ 0`
    have hstep_eq : hst' =
        { head := hst.head, used := hst.used, stack := rest, out := hst.out ++ [inEVal - 1] } := by
      simp only [hst', hierStep, hstk_eq, hp0_eq, hcond, ↓reduceIte]
    obtain ⟨hlt_em0, hlt_em1⟩ := hier_emit_caps hinv hstk_eq hcond hperm_cur hbal_cur hcap0 hcap1
    have hsp_app := splitWalk_append_singleton a.sub.length a.par hst.out (inEVal - 1)
    sep_apply (congrArg (Assn.list vStkP) hpop_v)
    sep_apply (congrArg (Assn.list eStkP) hpop_e)
    have hhd_r : hst.head = hst'.head := by rw [hstep_eq]
    have hus_r : hst.used = hst'.used := by rw [hstep_eq]
    have hstk_r : rest = hst'.stack := by rw [hstep_eq]
    rw [hhd_r, hus_r, hstk_r]
    sep_step from (a.sub, p0, p1, sp.2.2, a.cap0, a.cap1, inEVal - 1)
    · rw [hstep_eq]; simp only [hsp_app, p0, List.append_assoc]; rfl
    · rw [hstep_eq]; simp only [hsp_app, p1, List.append_assoc]; rfl
    · rw [hstep_eq]
      simp only [hsp_app, p0, p1, List.length_append, Nat.add_assoc]
      rw [mul_comm]; exact Assn.mul_le_mul_gc (Assn.noDebt_credits (by omega))
    · rw [hstep_eq]; dsimp only; rw [hx, hstk_eq]; simp

/-- Branch B (`p ≠ 0`, advance cursor and optionally traverse unused edge) of `hierholzerTour`. -/
private theorem hier_branchB_se {w : ℕ} {p : Program} {emitP otherP : ℕ} (isPriv : ℕ → Bool)
    {a : HierTourArg} {hst : HierState} {uVal inEVal pVal : ℕ} {rest : List (ℕ × ℕ)}
    {eP sP headP nextP dummyP usedP vStkP eStkP o1P o2P stP tr1 th tnxt te tue tw : ℕ}
    {c : ℤ}
    (hother : OMeets (Oracle.priv isPriv) w p otherP
      (((hierOtherEndSpec w).withCost fun _ _ => 60).toOSpec Unit))
    (hsub : ∀ x ∈ a.sub, x < a.es.length)
    (hinv : HierInv (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.next a.prevUsed a.s0 hst)
    (hsv : StackValid (a.n + 1) (augEdges a.es a.sub a.dummyEnd) a.s0 ((uVal, inEVal) :: rest))
    (hstk_eq : hst.stack = (uVal, inEVal) :: rest)
    (hp_eq : hst.head.getD uVal 0 = pVal) (hp_ne : pVal ≠ 0)
    (hnextLen : 2 * (augEdges a.es a.sub a.dummyEnd).length ≤ a.next.length)
    (hdCap : a.dummyEnd.length ≤ a.dCap)
    (hstkCap : (augEdges a.es a.sub a.dummyEnd).length + 1 ≤ a.stkCap)
    (hstkW : a.stkCap < 2 ^ w) (hEW : (augEdges a.es a.sub a.dummyEnd).length + 1 < 2 ^ w)
    (hw2 : 2 < 2 ^ w) :
    let E := augEdges a.es a.sub a.dummyEnd
    let hst' := hierStep E a.next hst
    let sp := splitWalk a.sub.length a.par hst.out
    let sp' := splitWalk a.sub.length a.par hst'.out
    let p0 := a.p0 ++ sp.1
    let p1 := a.p1 ++ sp.2.1
    let p0' := a.p0 ++ sp'.1
    let p1' := a.p1 ++ sp'.2.1
    OSE (Oracle.priv isPriv) w p []
      [eP, sP, a.sub.length, a.n, headP, nextP, dummyP, usedP,
       vStkP, eStkP, o1P, o2P, stP, a.s0,
       hst.stack.length, uVal, inEVal, pVal, tr1, th, tnxt, te, tue, tw]
      () c
      [Assn.list eP (edgeCells (toNatEdges a.es)),
       Assn.list sP a.sub,
       Assn.list headP hst.head,
       Assn.list nextP a.next,
       Assn.list dummyP (padZeros a.dummyEnd a.dCap),
       Assn.list usedP hst.used,
       Assn.list vStkP (padZeros (hst.stack.map Prod.fst).reverse a.stkCap),
       Assn.list eStkP (padZeros (hst.stack.map Prod.snd).reverse a.stkCap),
       Assn.list o1P (padZeros (p0.map fun k => a.sub.getD k 0) a.cap0),
       Assn.list o2P (padZeros (p1.map fun k => a.sub.getD k 0) a.cap1),
       stP ↦ p0.length,
       (stP + 1) ↦ p1.length,
       (stP + 2) ↦ if sp.2.2 then 1 else 0]
      (hierBranchB emitP otherP)
      (fun o ρ _ => ⨆ (h' : ℕ) (nxt' : ℕ) (e' : ℕ) (ue' : ℕ) (w' : ℕ),
        ⌜o = .normal ∧ ρ = argRegs [eP, sP, a.sub.length, a.n, headP, nextP, dummyP, usedP,
          vStkP, eStkP, o1P, o2P, stP, a.s0,
          hst'.stack.length, uVal, inEVal, pVal, tr1, h', nxt', e', ue', w']⌝ *
        $ (c - 130) *
        Assn.list eP (edgeCells (toNatEdges a.es)) *
        Assn.list sP a.sub *
        Assn.list headP hst'.head *
        Assn.list nextP a.next *
        Assn.list dummyP (padZeros a.dummyEnd a.dCap) *
        Assn.list usedP hst'.used *
        Assn.list vStkP (padZeros (hst'.stack.map Prod.fst).reverse a.stkCap) *
        Assn.list eStkP (padZeros (hst'.stack.map Prod.snd).reverse a.stkCap) *
        Assn.list o1P (padZeros (p0'.map fun k => a.sub.getD k 0) a.cap0) *
        Assn.list o2P (padZeros (p1'.map fun k => a.sub.getD k 0) a.cap1) *
        (stP ↦ p0'.length) *
        ((stP + 1) ↦ p1'.length) *
        ((stP + 2) ↦ if sp'.2.2 then 1 else 0)) := by
  dsimp only [hierBranchB, hierholzerTour]
  set E := augEdges a.es a.sub a.dummyEnd
  set hst' := hierStep E a.next hst
  set sp := splitWalk a.sub.length a.par hst.out
  set p0 := a.p0 ++ sp.1
  set p1 := a.p1 ++ sp.2.1
  have hu_lt : uVal < a.n + 1 := hsv.top_lt
  have hhd_len : hst.head.length = a.n + 1 := hinv.head_len
  have hused_len : hst.used.length = E.length := hinv.used_len
  have hp_le : pVal ≤ 2 * E.length := by rw [← hp_eq]; exact hinv.head_le uVal hu_lt
  have hh_lt : pVal - 1 < 2 * E.length := by omega
  have he_lt : (pVal - 1) / 2 < E.length := by omega
  have hstk_le : hst.stack.length ≤ a.stkCap := by
    have h1 := hsv.length_eq
    have h2 : (stackEdges hst.stack).length ≤ E.length :=
      nodup_lt_length_le ((List.nodup_append.1 (List.nodup_append.1 hinv.all_nodup).1).1)
        fun x hx => hinv.all_lt x (List.mem_append_left _ (List.mem_append_left _ hx))
    rw [hstk_eq] at h2 ⊢; omega
  have hElen : E.length = a.sub.length + a.dummyEnd.length := by
    unfold E augEdges; rw [List.length_append, List.length_map, List.length_map,
      subgraphEdges_length hsub]
  have hvStk_len : (padZeros (hst.stack.map Prod.fst).reverse a.stkCap).length = a.stkCap :=
    length_padZeros (by simp; omega)
  have heStk_len : (padZeros (hst.stack.map Prod.snd).reverse a.stkCap).length = a.stkCap :=
    length_padZeros (by simp; omega)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  · -- Branch B1: `ue = 0` (traverse unused edge, push `(w', e + 1)`)
    have hue0 : hst.used.getD ((pVal - 1) / 2) 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa [hx_1] using hx_2.symm.trans hcond
    have hstk_push_lt : hst.stack.length < a.stkCap :=
      hier_push_stk_lt hinv hsv hstk_eq hstkCap he_lt hue0
    sep_step
    sep_step from (⟨a.n, a.es, a.sub, a.dummyEnd, a.dCap, pVal - 1⟩ :
      Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ × ℕ × ℕ)
    sep_step; sep_step
    have hstep_eq : hst' =
        { head := hst.head.set uVal x
          used := hst.used.set ((pVal - 1) / 2) 1
          stack := (x_3, (pVal - 1) / 2 + 1) :: hst.stack
          out := hst.out } := by
      simp only [hst', hierStep, hstk_eq, hp_eq, hp_ne, ↓reduceIte, hue0, ne_eq, not_true_eq_false]
      congr 1
      · rw [hx, List.getD_eq_getElem _ _ (by wr_omega)]
      · simp only [hx_3, E]
    have hv_push : (padZeros (hst.stack.map Prod.fst).reverse a.stkCap).set hst.stack.length x_3 =
        padZeros (hst'.stack.map Prod.fst).reverse a.stkCap := by
      rw [hstep_eq]; simp only [List.map_cons, List.reverse_cons]
      have hlen : (hst.stack.map Prod.fst).reverse.length = hst.stack.length := by simp
      rw [← hlen]; exact padZeros_set_append (by rw [hlen]; exact hstk_push_lt)
    have he_push : (padZeros (hst.stack.map Prod.snd).reverse a.stkCap).set hst.stack.length (x_1 + 1) =
        padZeros (hst'.stack.map Prod.snd).reverse a.stkCap := by
      rw [hstep_eq, hx_1]; simp only [List.map_cons, List.reverse_cons]
      have hlen : (hst.stack.map Prod.snd).reverse.length = hst.stack.length := by simp
      rw [← hlen]; exact padZeros_set_append (by rw [hlen]; exact hstk_push_lt)
    have hhd_r : hst.head.set uVal x = hst'.head := by rw [hstep_eq]
    have hus_r : hst.used.set x_1 1 = hst'.used := by rw [hstep_eq, hx_1]
    have hsp_r : sp = splitWalk a.sub.length a.par hst'.out := by rw [hstep_eq]
    have hp0_r : p0 = a.p0 ++ (splitWalk a.sub.length a.par hst'.out).1 := by rw [hstep_eq]
    have hp1_r : p1 = a.p1 ++ (splitWalk a.sub.length a.par hst'.out).2.1 := by rw [hstep_eq]
    sep_apply (congrArg (Assn.list headP) hhd_r)
    sep_apply (congrArg (Assn.list usedP) hus_r)
    sep_apply (congrArg (Assn.list vStkP) hv_push)
    sep_apply (congrArg (Assn.list eStkP) he_push)
    rw [hp0_r, hp1_r, hsp_r]
    sep_step
  · -- Branch B2: `ue ≠ 0` (skip already-used edge)
    have hue_ne : hst.used.getD ((pVal - 1) / 2) 0 ≠ 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa [hx_1] using hx_2.symm.trans_ne hcond
    have hstep_eq : hst' =
        { head := hst.head.set uVal x, used := hst.used, stack := hst.stack, out := hst.out } := by
      simp only [hst', hierStep, hstk_eq, hp_eq, hp_ne, ↓reduceIte]
      rw [ite_eq_left_iff.2 fun h => absurd hue_ne h]
      congr 1; rw [hx, List.getD_eq_getElem _ _ (by wr_omega)]
    have hhd_r : hst.head.set uVal x = hst'.head := by rw [hstep_eq]
    have hus_r : hst.used = hst'.used := by rw [hstep_eq]
    have hstk_r : hst.stack = hst'.stack := by rw [hstep_eq]
    have hsp_r : sp = splitWalk a.sub.length a.par hst'.out := by rw [hstep_eq]
    have hp0_r : p0 = a.p0 ++ (splitWalk a.sub.length a.par hst'.out).1 := by rw [hstep_eq]
    have hp1_r : p1 = a.p1 ++ (splitWalk a.sub.length a.par hst'.out).2.1 := by rw [hstep_eq]
    sep_apply (congrArg (Assn.list headP) hhd_r)
    rw [hus_r, hp0_r, hp1_r, hsp_r]
    sep_apply (congrArg (fun s => Assn.list vStkP (padZeros (s.map Prod.fst).reverse a.stkCap)) hstk_r)
    sep_apply (congrArg (fun s => Assn.list eStkP (padZeros (s.map Prod.snd).reverse a.stkCap)) hstk_r)
    sep_step
    · rw [hstk_r]

private theorem hierholzerTour_omeets {w : ℕ} {p : Program} {f emitP otherP : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (hierholzerTour emitP otherP))
    (hemit : OMeets (Oracle.priv isPriv) w p emitP
      (((hierEmitSpec w).withCost fun _ _ => 60).toOSpec Unit))
    (hother : OMeets (Oracle.priv isPriv) w p otherP
      (((hierOtherEndSpec w).withCost fun _ _ => 60).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((hierholzerTourSpec w).withCost fun a _ => hierTourCost a).toOSpec Unit) := by
  sep_enter a with hsub hG hbt hnextLen hdCap hstkCap hs0 hperm0 hbal0 hcap0 hcap1
    hstkW hEW hc0W hc1W hw2
  set E := augEdges a.es a.sub a.dummyEnd
  set hst0 : HierState := ⟨a.head, a.used, [(a.s0, 0)], []⟩
  set hstFin := hierTourEnd a
  set Rfin := remChainSum (a.n + 1) E.length hstFin.head a.next
  obtain ⟨hElen, hR0_le, hinit_inv, hRfin_le0, hp0_le, hp1_le⟩ :=
    hier_init_facts hsub hG hbt hs0 hperm0 hbal0 hcap0 hcap1
  have hcost_eq : hierTourCost a =
      400 * (remChainSum (a.n + 1) E.length a.head a.next - Rfin) + 260 := rfl
  sep_step; sep_step; sep_step
  have hv0 : (List.replicate a.stkCap 0).set 0 a.s0 = padZeros [a.s0] a.stkCap := by
    simpa [padZeros] using padZeros_set_append (xs := []) (u := a.s0) (cap := a.stkCap) (by simp; omega)
  have he0 : (List.replicate a.stkCap 0).set 0 0 = padZeros [0] a.stkCap := by
    simpa [padZeros] using padZeros_set_append (xs := []) (u := 0) (cap := a.stkCap) (by simp; omega)
  sep_apply (congrArg (Assn.list vStkP) hv0)
  sep_apply (congrArg (Assn.list eStkP) he0)
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let t := q.1
      let hst := (hierStep E a.next)^[t] hst0
      let sp := splitWalk a.sub.length a.par hst.out
      let p0 := a.p0 ++ sp.1
      let p1 := a.p1 ++ sp.2.1
      let pot := hierMeasure (a.n + 1) E.length a.next hst - 2 * Rfin
      ⟨[eP, sP, a.sub.length, a.n, headP, nextP, dummyP, usedP,
        vStkP, eStkP, o1P, o2P, stP, a.s0,
        hst.stack.length, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1,
        q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2], (),
        HierInv (a.n + 1) E a.next a.prevUsed a.s0 hst ∧
        hierRun E a.next (hierMeasure (a.n + 1) E.length a.next hst) hst = hstFin ∧
        2 * Rfin ≤ hierMeasure (a.n + 1) E.length a.next hst,
        200 * pot + 10,
        [Assn.list eP (edgeCells (toNatEdges a.es)),
         Assn.list sP a.sub,
         Assn.list headP hst.head,
         Assn.list nextP a.next,
         Assn.list dummyP (padZeros a.dummyEnd a.dCap),
         Assn.list usedP hst.used,
         Assn.list vStkP (padZeros (hst.stack.map Prod.fst).reverse a.stkCap),
         Assn.list eStkP (padZeros (hst.stack.map Prod.snd).reverse a.stkCap),
         Assn.list o1P (padZeros (p0.map fun k => a.sub.getD k 0) a.cap0),
         Assn.list o2P (padZeros (p1.map fun k => a.sub.getD k 0) a.cap1),
         stP ↦ p0.length,
         (stP + 1) ↦ p1.length,
         (stP + 2) ↦ if sp.2.2 then 1 else 0]⟩)
    (fun q => hierMeasure (a.n + 1) E.length a.next ((hierStep E a.next)^[q.1] hst0) - 2 * Rfin)
    from (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨t, tu, tinE, tp, tr1, th, tnxt, te, tue, tw⟩
  · -- Loop body: `hst.stack.length ≠ 0`
    set hst := (hierStep E a.next)^[t] hst0
    set hst' := (hierStep E a.next)^[t + 1] hst0
    have hstk_ne : hst.stack ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    obtain ⟨⟨uVal, inEVal⟩, rest, hstk_eq⟩ : ∃ hd rest, hst.stack = hd :: rest :=
      List.exists_cons_of_ne_nil hstk_ne
    have hiter_succ : hst' = hierStep E a.next hst :=
      Function.iterate_succ_apply' (hierStep E a.next) t hst0
    obtain ⟨hinv_next, hmeas_dec, hfin_next, hRfin_le_next, hsv, hstk_le, htop_v, htop_e,
        hbal_cur, hperm_cur, hp0_c, hp1_c⟩ :=
      hier_step_meta hG hbt hinv hinv_1 hstk_eq hstkCap hperm0 hbal0 hcap0 hcap1
    have hinv_n : HierInv (a.n + 1) E a.next a.prevUsed a.s0 hst' := by
      rw [hiter_succ]; exact hinv_next
    have hfin_n : hierRun E a.next (hierMeasure (a.n + 1) E.length a.next hst') hst' = hstFin := by
      rw [hiter_succ]; exact hfin_next
    have hRfin_n : 2 * Rfin ≤ hierMeasure (a.n + 1) E.length a.next hst' := by
      rw [hiter_succ]; exact hRfin_le_next
    have hmeas_n : hierMeasure (a.n + 1) E.length a.next hst' <
        hierMeasure (a.n + 1) E.length a.next hst := by
      rw [hiter_succ]; exact hmeas_dec
    have hu_lt : uVal < a.n + 1 := hsv.top_lt
    have hstk_cap : hst.stack.length ≤ a.stkCap := by dsimp only [E] at hstkCap; omega
    have hvStk_len : (padZeros (hst.stack.map Prod.fst).reverse a.stkCap).length = a.stkCap :=
      length_padZeros (by simp; omega)
    have heStk_len : (padZeros (hst.stack.map Prod.snd).reverse a.stkCap).length = a.stkCap :=
      length_padZeros (by simp; omega)
    have htop_v' : (padZeros (hst.stack.map Prod.fst).reverse a.stkCap)[hst.stack.length - 1]'(by wr_omega) =
        uVal := by rw [← List.getD_eq_getElem _ 0]; exact htop_v
    have hhd_len : hst.head.length = a.n + 1 := hinv.head_len
    sep_step; sep_step; sep_step; sep_step
    · -- Branch A: `p_1 = 0`
      have hu_eq : u = uVal := by
        rw [hu, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact htop_v
      have hinE_eq : inE = inEVal := by
        rw [hinE, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact htop_e
      have hp0_eq : hst.head.getD uVal 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa [hu_eq] using hp_1.symm.trans hcond_1
      subst hu_eq; subst hinE_eq
      rw [hcond_1]
      refine OTri.conseq (hier_branchA_se (otherP := otherP) isPriv hemit hinv hstk_eq hp0_eq hstk_cap
        hperm_cur hbal_cur hp0_c hp1_c hcap0 hcap1 hc0W hc1W hw2)
        (fun _ _ => Assn.le_mul_gc _) fun o ρ ds' => iSup_le fun r1' => ?_
      cases o with
      | returned _ => sep_entail
      | normal =>
        dsimp only [OSE.loopPost]
        refine le_trans ?_ (Assn.mul_le_mul_of_le
          (Assn.le_iSup_of (t + 1, u, inE, 0, r1', th, tnxt, te, tue, tw) le_rfl) le_rfl)
        rw [← hiter_succ]
        sep_entail
        all_goals
          dsimp only [hst, hst'] at hmeas_n hRfin_n hinv_2 ⊢; wr_omega
    · -- Branch B: `p_1 ≠ 0`
      have hu_eq : u = uVal := by
        rw [hu, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact htop_v
      have hinE_eq : inE = inEVal := by
        rw [hinE, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact htop_e
      have hp_eq : hst.head.getD uVal 0 = p_1 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa [hu_eq] using hp_1.symm
      subst hu_eq; subst hinE_eq
      refine OTri.conseq (hier_branchB_se (emitP := emitP) isPriv hother hsub hinv hsv hstk_eq hp_eq hcond_1
        hnextLen hdCap hstkCap hstkW hEW hw2)
        (fun _ _ => Assn.le_mul_gc _) fun o ρ ds' =>
          iSup_le fun h' => iSup_le fun nxt' => iSup_le fun e' => iSup_le fun ue' => iSup_le fun w' => ?_
      cases o with
      | returned _ => sep_entail
      | normal =>
        dsimp only [OSE.loopPost]
        refine le_trans ?_ (Assn.mul_le_mul_of_le
          (Assn.le_iSup_of (t + 1, u, inE, p_1, tr1, h', nxt', e', ue', w') le_rfl) le_rfl)
        rw [← hiter_succ]
        sep_entail
        all_goals
          dsimp only [hst, hst'] at hmeas_n hRfin_n hinv_2 ⊢; wr_omega
  · -- Loop exit: `hst.stack.length = 0`
    set hst := (hierStep E a.next)^[t] hst0
    have hstk0 : hst.stack = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
    have hfin_eq : hst = hstFin := by
      rw [← hinv_1, hierRun_of_nil E a.next _ hst hstk0]
    have hv_z : padZeros (hst.stack.map Prod.fst).reverse a.stkCap = List.replicate a.stkCap 0 := by
      rw [hstk0]; simp [padZeros]
    have he_z : padZeros (hst.stack.map Prod.snd).reverse a.stkCap = List.replicate a.stkCap 0 := by
      rw [hstk0]; simp [padZeros]
    sep_apply (congrArg (Assn.list vStkP) hv_z)
    sep_apply (congrArg (Assn.list eStkP) he_z)
    rw [hfin_eq]
    sep_run
  · -- Initial state goals
    simp only [Function.iterate_zero_apply, hst0, splitWalk, List.append_nil]
  · simp only [Function.iterate_zero_apply, hst0, splitWalk, List.append_nil]
  · simp only [Function.iterate_zero_apply, hst0, splitWalk, List.append_nil]
    sep_entail
    have hm0 : hierMeasure (a.n + 1) E.length a.next hst0 =
        1 + 2 * remChainSum (a.n + 1) E.length a.head a.next := by
      unfold hierMeasure; simp [hst0]
    rw [hm0]; dsimp only [Rfin, E, hstFin] at hcost_eq hRfin_le0 ⊢; wr_omega
  · exact (hierRun_eq_of_nil E a.next
      (by unfold hierMeasure; simp only [hst0, List.length_singleton]; dsimp only [E] at hR0_le ⊢; omega)
      (hierRun_inv hG hbt.prev_even (hierMeasure (a.n + 1) E.length a.next hst0) hst0 hinit_inv le_rfl).1).symm
  · have hm0 : hierMeasure (a.n + 1) E.length a.next hst0 =
        1 + 2 * remChainSum (a.n + 1) E.length a.head a.next := by
      unfold hierMeasure; simp [hst0]
    simp only [Function.iterate_zero_apply, hm0]; dsimp only [Rfin, E, hstFin] at hRfin_le0 ⊢; omega

theorem hierholzerTour_meetsPriv {w : ℕ} {p : Program} {f emitP otherP : ℕ}
    (hp : p.procs[f]? = some (hierholzerTour emitP otherP))
    (hemit : MeetsPriv w p emitP ((hierEmitSpec w).withCost fun _ _ => 60))
    (hother : MeetsPriv w p otherP ((hierOtherEndSpec w).withCost fun _ _ => 60)) :
    MeetsPriv w p f ((hierholzerTourSpec w).withCost fun a _ => hierTourCost a) :=
  fun isPriv => hierholzerTour_omeets isPriv hp (hemit isPriv) (hother isPriv)

theorem hierholzerTour_meets {w : ℕ} {p : Program} {f emitP otherP : ℕ}
    (hp : p.procs[f]? = some (hierholzerTour emitP otherP))
    (hemit : Meets w p emitP ((hierEmitSpec w).withCost fun _ _ => 60))
    (hother : Meets w p otherP ((hierOtherEndSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((hierholzerTourSpec w).withCost fun a _ => hierTourCost a) :=
  meets_iff_omeets_none.mpr
    (hierholzerTour_omeets (fun _ => false) hp
      (meets_iff_omeets_none.mp hemit) (meets_iff_omeets_none.mp hother))

end Vizing
