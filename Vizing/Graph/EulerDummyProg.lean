module

public import Vizing.Graph.IncidenceProg

/-!
# WordRAM dummy-vertex augmentation (`eulerAddDummies`)

Implements and verifies `eulerAddDummies`, matching `addDummiesRun` from
`Vizing/Graph/IncidenceModel.lean`: iterates over `active[0 .. actLen - 1]`, and for each vertex
`u` with odd `deg[u]`, inserts a dummy edge `(n, u)` at edge index `r + d` into `(head, next)`
and records `dummyEnd[d] := u`. Runs in `O(actLen + 1)` time with no `n` term.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### `eulerAddDummies` -/

/-- Add dummy edges `(n, u)` for every odd-degree vertex `u ∈ active[0 .. actLen - 1]`,
pushing half-edges `2*(r+d)` onto `head[n]` and `2*(r+d)+1` onto `head[u]`, and storing
`dummyEnd[d] := u`. Returns the number of dummy edges `d`. -/
wram_def eulerAddDummies (n, r, head, deg, next, active, actLen, dummyEnd) {
  d := 0
  for i in 0 .. actLen {
    u := mem[active + i]
    du := mem[deg + u]
    if du % 2 == 1 {
      eIdx := r + d
      h1 := eIdx + eIdx
      h2 := h1 + 1
      hn := mem[head + n]
      mem[next + h1] := hn
      mem[head + n] := h1 + 1
      hu := mem[head + u]
      mem[next + h2] := hu
      mem[head + u] := h2 + 1
      mem[dummyEnd + d] := u
      d := d + 1
    } else {
      skip
    }
  }
  return d
}

/-- Specification of `eulerAddDummies`: matches `addDummiesRun n r head₀ deg next₀ active`
in `O(active.length + 1)` time. -/
def eulerAddDummiesSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (n, r, head₀, deg, next₀, active, actCap, dCap) args =>
    ⨆ (headP : ℕ) (degP : ℕ) (nextP : ℕ) (actP : ℕ) (dummyP : ℕ),
      ⌜args = [n, r, headP, degP, nextP, actP, active.length, dummyP] ∧
        head₀.length = n ∧
        deg.length = n ∧
        2 * (r + active.length) ≤ next₀.length ∧
        active.length ≤ actCap ∧
        active.length ≤ dCap ∧
        (∀ u ∈ active, u < n) ∧
        2 * (r + active.length) + 2 < 2 ^ w ∧
        dCap < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list headP (head₀ ++ [0]) *
      Assn.list degP deg *
      Assn.list nextP next₀ *
      Assn.list actP (padZeros active actCap) *
      Assn.list dummyP (List.replicate dCap 0)
  post := fun (n, r, head₀, deg, next₀, active, actCap, dCap) args res =>
    let st := addDummiesRun n r head₀ deg next₀ active
    ⨆ (headP : ℕ) (degP : ℕ) (nextP : ℕ) (actP : ℕ) (dummyP : ℕ),
      ⌜args = [n, r, headP, degP, nextP, actP, active.length, dummyP] ∧
        res = st.dummyEnd.length⌝ *
      Assn.list headP st.head *
      Assn.list degP deg *
      Assn.list nextP st.next *
      Assn.list actP (padZeros active actCap) *
      Assn.list dummyP (padZeros st.dummyEnd dCap)

theorem addDummiesRun_prefix_lens (n r : ℕ) (head₀ deg next₀ active : List ℕ)
    (hh : head₀.length = n) (i : ℕ) (hi : i ≤ active.length) :
    let st := (active.take i).foldl (addDummyStep n r deg) ⟨head₀ ++ [0], next₀, []⟩
    st.head.length = n + 1 ∧ st.next.length = next₀.length ∧ st.dummyEnd.length ≤ i := by
  induction i with
  | zero => simp [hh]
  | succ i ih =>
    have hi' : i < active.length := by omega
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have htake : (active.take (i + 1)).foldl (addDummyStep n r deg) ⟨head₀ ++ [0], next₀, []⟩ =
        addDummyStep n r deg
          ((active.take i).foldl (addDummyStep n r deg) ⟨head₀ ++ [0], next₀, []⟩) active[i] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']
      simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [htake]
    simp only [addDummyStep]
    split_ifs
    · exact ⟨by simp [h1], by simp [h2], by simp; omega⟩
    · exact ⟨h1, h2, by omega⟩

/-- Explicit cost bound for `eulerAddDummies`. -/
def eulerAddDummiesCost (actLen : ℕ) : ℕ := 100 * actLen + 25

theorem eulerAddDummies_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some eulerAddDummies) :
    MeetsPriv w p f ((eulerAddDummiesSpec w).withCost fun x _ =>
      eulerAddDummiesCost x.2.2.2.2.2.1.length) := by
  intro isPriv
  sep_enter ⟨n, r, head₀, deg, next₀, active, actCap, dCap⟩ with
    hh hd hnext hactCap hdCap hactLt h2w hdCapW hw2
  sep_apply (congrArg (Assn.list dummyP) (padZeros_nil dCap)).symm
  have hcost_eq : eulerAddDummiesCost active.length = 100 * active.length + 25 := rfl
  sep_step
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let st := (active.take i).foldl (addDummyStep n r deg) ⟨head₀ ++ [0], next₀, []⟩
      ⟨[n, r, headP, degP, nextP, actP, active.length, dummyP, st.dummyEnd.length,
        i, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2], (),
        i ≤ active.length, 90 * (active.length - i) + 10,
        [Assn.list headP st.head,
         Assn.list degP deg,
         Assn.list nextP st.next,
         Assn.list actP (padZeros active actCap),
         Assn.list dummyP (padZeros st.dummyEnd dCap)]⟩) with ⟨tu, tdu, te, th1, th2, thn, thu⟩
  · -- Loop body: `i < active.length`
    have hi : i < active.length := hhi
    set st := (active.take i).foldl (addDummyStep n r deg) ⟨head₀ ++ [0], next₀, []⟩
    have hst_hl : st.head.length = n + 1 :=
      (addDummiesRun_prefix_lens n r head₀ deg next₀ active hh i (by omega)).1
    have hst_nl : st.next.length = next₀.length :=
      (addDummiesRun_prefix_lens n r head₀ deg next₀ active hh i (by omega)).2.1
    have hst_dl : st.dummyEnd.length ≤ i :=
      (addDummiesRun_prefix_lens n r head₀ deg next₀ active hh i (by omega)).2.2
    have hact_pad_len : (padZeros active actCap).length = actCap := length_padZeros hactCap
    have hu_get : (padZeros active actCap)[i]'(by wr_omega) = active[i] := by
      simp only [padZeros, List.getElem_append_left hi]
    have hu_lt : active[i] < n := hactLt _ (List.getElem_mem hi)
    have hpadD_len : (padZeros st.dummyEnd dCap).length = dCap := length_padZeros (by wr_omega)
    have hfold_succ : (active.take (i + 1)).foldl (addDummyStep n r deg) ⟨head₀ ++ [0], next₀, []⟩ =
        addDummyStep n r deg st active[i] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]
      simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    sep_step; sep_step; sep_step
    · -- Odd degree branch: `du % 2 = 1`
      have hu_eq : u = active[i] := by rw [hu, hu_get]
      have hdeg_odd : deg.getD active[i] 0 % 2 = 1 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        simpa [hu_eq] using hcond
      have hstep : addDummyStep n r deg st active[i] =
          { head := (st.head.set n (2 * (r + st.dummyEnd.length) + 1)).set active[i]
              (2 * (r + st.dummyEnd.length) + 1 + 1)
            next := (st.next.set (2 * (r + st.dummyEnd.length)) (st.head[n]'(by wr_omega))).set
              (2 * (r + st.dummyEnd.length) + 1) (st.head[active[i]]'(by wr_omega))
            dummyEnd := st.dummyEnd ++ [active[i]] } := by
        simp only [addDummyStep, hdeg_odd, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by wr_omega : n < st.head.length),
            List.getD_eq_getElem _ _ (by wr_omega : active[i] < st.head.length)]
      sep_run
      · rw [hfold_succ, hstep]; dsimp only; congr 1
        · congr 1; wr_omega
        · wr_omega
      · rw [hfold_succ, hstep]; dsimp only
        have hget_u : hu_1 = st.head[active[i]]'(by wr_omega) := by
          rw [hhu_1, List.getElem_set_ne (by wr_omega)]; simp [hu_eq]
        rw [hget_u]
        congr 1
        · congr 1; wr_omega
        · wr_omega
      · rw [hfold_succ, hstep]; dsimp only; rw [hu_eq]; exact padZeros_set_append (by wr_omega)
    · -- Even degree branch: `du % 2 ≠ 1`
      have hu_eq : u = active[i] := by rw [hu, hu_get]
      have hdeg_even : deg.getD active[i] 0 % 2 ≠ 1 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        simpa [hu_eq] using hcond
      have hstep : addDummyStep n r deg st active[i] = st := by
        simp only [addDummyStep, hdeg_even, ↓reduceIte]
      sep_run
  · -- Loop exit: `i = active.length`
    have hrun : (active.take active.length).foldl (addDummyStep n r deg) ⟨head₀ ++ [0], next₀, []⟩ =
        addDummiesRun n r head₀ deg next₀ active := by
      rw [List.take_length]; rfl
    rw [hrun]
    sep_run

theorem eulerAddDummies_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some eulerAddDummies) :
    Meets w p f ((eulerAddDummiesSpec w).withCost fun x _ =>
      eulerAddDummiesCost x.2.2.2.2.2.1.length) :=
  (eulerAddDummies_meetsPriv hp).meets

theorem eulerAddDummies_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some eulerAddDummies) :
    MeetsPrivO w p f (eulerAddDummiesSpec w) fun x _ => x.2.2.2.2.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (eulerAddDummies_meetsPriv hp)
    ⟨100, fun x => by simp only [eulerAddDummiesCost]; wr_omega⟩

theorem eulerAddDummies_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some eulerAddDummies) :
    MeetsO w p f (eulerAddDummiesSpec w) fun x _ => x.2.2.2.2.2.1.length + 1 :=
  (eulerAddDummies_meetsPrivO hp).meetsO

end Vizing
