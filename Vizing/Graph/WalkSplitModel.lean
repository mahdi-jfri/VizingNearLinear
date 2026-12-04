module

public import Vizing.Graph.IncidenceModel

/-!
# Undirected edge-index walks and alternating walk-coloring bounds

This file defines:
1. `EdgeWalk E u v w`: edge-index walks in an undirected edge list `E : List (ℕ × ℕ)`.
2. `walkDeg` and `walkDeg_parity`: the parity of incident edges along any walk from `u` to `v`.
3. `EdgeWalk.bipartite_even`: every closed walk in a bipartite graph has even length.
4. `splitWalk`: splitting a walk (containing real edges `< r` and dummy edges `≥ r`) into two
   edge-disjoint parts by alternating on real edges and ignoring dummy edges.
5. `splitWalk_real_degDiff`: exact `ℤ`-telescoping degree-difference formula for purely real walks.
6. `splitWalk_dummy_degDiff_abs`: degree-difference bound `|degDiff x| ≤ walkDummyDeg` for closed
   walks starting and ending at the dummy vertex `n`.
-/

@[expose] public section

namespace Vizing

/-! ### Undirected edge-index walks -/

/-- `EdgeWalk E u v w` says that the list `w` of edge indices (`< E.length`) forms a walk from
vertex `u` to vertex `v` in the undirected edge list `E : List (ℕ × ℕ)`. -/
inductive EdgeWalk (E : List (ℕ × ℕ)) : ℕ → ℕ → List ℕ → Prop
  | nil (u : ℕ) : EdgeWalk E u u []
  | cons {u w₁ v e : ℕ} {rest : List ℕ}
      (he : e < E.length)
      (hend : (E[e].1 = u ∧ E[e].2 = w₁) ∨ (E[e].1 = w₁ ∧ E[e].2 = u))
      (hrest : EdgeWalk E w₁ v rest) : EdgeWalk E u v (e :: rest)

theorem EdgeWalk.snoc {E : List (ℕ × ℕ)} {u w₁ v e : ℕ} {pref : List ℕ}
    (hp : EdgeWalk E u w₁ pref) (he : e < E.length)
    (hend : (E[e].1 = w₁ ∧ E[e].2 = v) ∨ (E[e].1 = v ∧ E[e].2 = w₁)) :
    EdgeWalk E u v (pref ++ [e]) := by
  induction hp with
  | nil _ => exact .cons he hend (.nil v)
  | cons he' hend' _ ih => exact .cons he' hend' (ih hend)

theorem EdgeWalk.mem_lt {E : List (ℕ × ℕ)} {u v : ℕ} {w : List ℕ}
    (hw : EdgeWalk E u v w) {e : ℕ} (he : e ∈ w) : e < E.length := by
  induction hw with
  | nil _ => simp at he
  | cons hlt _ _ ih =>
    rcases List.mem_cons.1 he with h | he
    · subst h; exact hlt
    · exact ih he

/-- Number of edges in `w` incident to vertex `x` (assuming loopless `E`). -/
def walkDeg (E : List (ℕ × ℕ)) (w : List ℕ) (x : ℕ) : ℕ :=
  w.countP fun e =>
    match E[e]? with
    | some p => decide (p.1 = x ∨ p.2 = x)
    | none => false

theorem walkDeg_nil (E : List (ℕ × ℕ)) (x : ℕ) : walkDeg E [] x = 0 := rfl

theorem walkDeg_cons {E : List (ℕ × ℕ)} {e : ℕ} (he : e < E.length) (w : List ℕ) (x : ℕ) :
    walkDeg E (e :: w) x = (if E[e].1 = x ∨ E[e].2 = x then 1 else 0) + walkDeg E w x := by
  simp only [walkDeg, List.countP_cons, List.getElem?_eq_getElem he, decide_eq_true_eq]
  split_ifs <;> omega

theorem walkDeg_append (E : List (ℕ × ℕ)) (w₁ w₂ : List ℕ) (x : ℕ) :
    walkDeg E (w₁ ++ w₂) x = walkDeg E w₁ x + walkDeg E w₂ x := by
  simp [walkDeg, List.countP_append]

theorem walkDeg_perm (E : List (ℕ × ℕ)) {w₁ w₂ : List ℕ} (hp : w₁.Perm w₂) (x : ℕ) :
    walkDeg E w₁ x = walkDeg E w₂ x :=
  hp.countP_eq _

/-- Parity of `walkDeg E w x` along any walk from `u` to `v` in a loopless graph:
it is odd iff `u ≠ v` and `x ∈ {u, v}`. -/
theorem walkDeg_parity {E : List (ℕ × ℕ)} (hloop : ∀ p ∈ E, p.1 ≠ p.2)
    {u v : ℕ} {w : List ℕ} (hw : EdgeWalk E u v w) (x : ℕ) :
    walkDeg E w x % 2 = if u = v then 0 else if x = u ∨ x = v then 1 else 0 := by
  induction hw with
  | nil _ => simp [walkDeg_nil]
  | @cons u w₁ v e rest he hend hrest ih =>
    rw [walkDeg_cons he]
    have hne : E[e].1 ≠ E[e].2 := hloop _ (List.getElem_mem he)
    have hneq : u ≠ w₁ := by rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
    have hinc : (E[e].1 = x ∨ E[e].2 = x) ↔ (x = u ∨ x = w₁) := by
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
      · rw [h1, h2]; exact ⟨fun h => (h.imp Eq.symm Eq.symm).symm, fun h => (h.imp Eq.symm Eq.symm).symm⟩
    have h1 : (if E[e].1 = x ∨ E[e].2 = x then 1 else 0) = if x = u ∨ x = w₁ then 1 else 0 := by
      by_cases h : x = u ∨ x = w₁
      · simp [h, hinc.2 h]
      · simp [h, mt hinc.1 h]
    rw [h1]
    by_cases hxu : x = u <;> by_cases hxw : x = w₁ <;> by_cases hxv : x = v <;>
      by_cases huv : u = v <;> by_cases hwv : w₁ = v <;>
      simp_all <;> omega

/-- Every walk in a bipartite graph changes vertex side at each step; hence every closed walk has
even length. -/
theorem EdgeWalk.bipartite_parity {E : List (ℕ × ℕ)} {side : ℕ → Bool}
    {u v : ℕ} {w : List ℕ} (hw : EdgeWalk E u v w)
    (hbip : ∀ e ∈ w, ∀ he : e < E.length, side E[e].1 ≠ side E[e].2) :
    (w.length % 2 = 0) ↔ side u = side v := by
  induction hw with
  | nil _ => simp
  | @cons u w₁ v e rest he hend hrest ih =>
    have hdiff : side u ≠ side w₁ := by
      have h := hbip e (List.mem_cons_self ..) he
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
    have hih := ih fun e' he' hlt' => hbip e' (List.mem_cons_of_mem _ he') hlt'
    simp only [List.length_cons]
    cases hsu : side u <;> cases hsw : side w₁ <;> cases hsv : side v <;>
      simp_all <;> omega

theorem EdgeWalk.bipartite_even {E : List (ℕ × ℕ)} {side : ℕ → Bool}
    {u : ℕ} {w : List ℕ} (hw : EdgeWalk E u u w)
    (hbip : ∀ e ∈ w, ∀ he : e < E.length, side E[e].1 ≠ side E[e].2) :
    w.length % 2 = 0 :=
  (hw.bipartite_parity hbip).2 rfl

/-! ### Alternating walk-coloring degree-balance bounds (`splitWalk`) -/

/-- Sign of a parity bit: `false ↦ +1` (part 0), `true ↦ -1` (part 1). -/
def paritySign (p : Bool) : ℤ := if p then -1 else 1

/-- Split a walk `w` of edge indices (`< r` are real edges, `≥ r` are dummy edges) into
`(part0, part1, nextParity)`, alternating on real edges and skipping dummy edges. -/
def splitWalk (r : ℕ) : Bool → List ℕ → List ℕ × List ℕ × Bool
  | p, [] => ([], [], p)
  | p, e :: rest =>
    if e < r then
      let (a, b, p') := splitWalk r (!p) rest
      if p then (a, e :: b, p') else (e :: a, b, p')
    else
      splitWalk r p rest

theorem splitWalk_perm {r : ℕ} (p : Bool) (w : List ℕ) :
    let res := splitWalk r p w
    (res.1 ++ res.2.1).Perm (w.filter (· < r)) := by
  induction w generalizing p with
  | nil => simp [splitWalk]
  | cons e rest ih =>
    by_cases he : e < r
    · simp only [splitWalk, he, ↓reduceIte, List.filter_cons, decide_true]
      have hih := ih (!p)
      cases p
      · simpa using hih.cons e
      · exact List.perm_middle.trans (hih.cons e)
    · simp only [splitWalk, he, ↓reduceIte, List.filter_cons, decide_false]
      exact ih p

theorem splitWalk_lengths {r : ℕ} (p : Bool) (w : List ℕ) :
    let res := splitWalk r p w
    let k := (w.filter (· < r)).length
    (if p then res.2.1.length = (k + 1) / 2 ∧ res.1.length = k / 2
     else res.1.length = (k + 1) / 2 ∧ res.2.1.length = k / 2) ∧
    res.2.2 = xor p (decide (k % 2 = 1)) := by
  induction w generalizing p with
  | nil => cases p <;> simp [splitWalk]
  | cons e rest ih =>
    by_cases he : e < r
    · simp only [splitWalk, he, ↓reduceIte, List.filter_cons, decide_true, List.length_cons]
      have hih := ih (!p)
      cases p
      · rcases hsp : splitWalk r true rest with ⟨a, b, p'⟩
        simp only [Bool.not_false, hsp, ↓reduceIte, Bool.true_xor] at hih
        simp only [Bool.not_false, hsp, Bool.false_eq_true, ↓reduceIte, List.length_cons,
          Bool.false_xor]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hih.2]
        by_cases hm : (rest.filter fun x => decide (x < r)).length % 2 = 1
        · have hm' : ((rest.filter fun x => decide (x < r)).length + 1) % 2 ≠ 1 := by omega
          simp [hm, hm']
        · have hm' : ((rest.filter fun x => decide (x < r)).length + 1) % 2 = 1 := by omega
          simp [hm, hm']
      · rcases hsp : splitWalk r false rest with ⟨a, b, p'⟩
        simp only [Bool.not_true, hsp, Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at hih
        simp only [Bool.not_true, hsp, ↓reduceIte, List.length_cons, Bool.true_xor]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hih.2]
        by_cases hm : (rest.filter fun x => decide (x < r)).length % 2 = 1
        · have hm' : ((rest.filter fun x => decide (x < r)).length + 1) % 2 ≠ 1 := by omega
          simp [hm, hm']
        · have hm' : ((rest.filter fun x => decide (x < r)).length + 1) % 2 = 1 := by omega
          simp [hm, hm']
    · simp only [splitWalk, he, ↓reduceIte, List.filter_cons, decide_false]
      exact ih p

/-- Degree difference `deg_A(x) - deg_B(x)` in `ℤ`. -/
def walkDegDiff (E : List (ℕ × ℕ)) (A B : List ℕ) (x : ℕ) : ℤ :=
  (walkDeg E A x : ℤ) - (walkDeg E B x : ℤ)

/-- **Exact telescoping identity for purely real walks (`∀ e ∈ w, e < r`)**:
`deg_A(x) - deg_B(x) = [u = x] · sgn(p) - [v = x] · sgn(p')`. -/
theorem splitWalk_real_degDiff {E : List (ℕ × ℕ)} {r : ℕ}
    (hloop : ∀ q ∈ E, q.1 ≠ q.2)
    {u v : ℕ} {w : List ℕ} (hw : EdgeWalk E u v w) (hreal : ∀ e ∈ w, e < r)
    (p : Bool) (x : ℕ) :
    let res := splitWalk r p w
    walkDegDiff E res.1 res.2.1 x =
      (if u = x then paritySign p else 0) - (if v = x then paritySign res.2.2 else 0) := by
  induction hw generalizing p with
  | nil u =>
    simp [splitWalk, walkDegDiff, walkDeg_nil]
  | @cons u w₁ v e rest he hend hrest ih =>
    have her : e < r := hreal e (List.mem_cons_self ..)
    have hrest_r : ∀ e' ∈ rest, e' < r := fun e' he' => hreal e' (List.mem_cons_of_mem _ he')
    have hih := ih hrest_r (!p)
    have hne : E[e].1 ≠ E[e].2 := hloop _ (List.getElem_mem he)
    have hneq : u ≠ w₁ := by rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
    have hinc : (if E[e].1 = x ∨ E[e].2 = x then (1 : ℤ) else 0) =
        (if u = x then 1 else 0) + (if w₁ = x then 1 else 0) := by
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; by_cases hux : u = x <;> by_cases hwx : w₁ = x <;> simp_all
      · rw [h1, h2]; by_cases hux : u = x <;> by_cases hwx : w₁ = x <;> simp_all
    dsimp only
    simp only [splitWalk, her, ↓reduceIte]
    cases p
    · rcases hsp : splitWalk r true rest with ⟨A, B, p'⟩
      simp only [Bool.not_false, hsp] at hih
      simp only [Bool.not_false, hsp, Bool.false_eq_true, ↓reduceIte, walkDegDiff,
        walkDeg_cons he, paritySign] at hih ⊢
      push_cast
      rw [hinc]
      by_cases hux : u = x <;> by_cases hwx : w₁ = x <;> by_cases hvx : v = x <;>
        simp_all <;> omega
    · rcases hsp : splitWalk r false rest with ⟨A, B, p'⟩
      simp only [Bool.not_true, hsp] at hih
      simp only [Bool.not_true, hsp, ↓reduceIte, walkDegDiff,
        walkDeg_cons he, paritySign] at hih ⊢
      push_cast
      rw [hinc]
      by_cases hux : u = x <;> by_cases hwx : w₁ = x <;> by_cases hvx : v = x <;>
        simp_all <;> omega

/-- Number of dummy edges (`≥ r`) in `w` incident to vertex `x`. -/
def walkDummyDeg (E : List (ℕ × ℕ)) (r : ℕ) (w : List ℕ) (x : ℕ) : ℕ :=
  walkDeg E (w.filter (fun e => decide (r ≤ e))) x

/-- Whether a walk starts with a real edge (`< r`). -/
def startsReal (r : ℕ) : List ℕ → Bool
  | [] => false
  | e :: _ => decide (e < r)

/-- **General walk degree-balance bound (with dummy edges between `n` and `< n`)**:
for any walk `w` from `u` to `v` and any real vertex `x < n`:
`|degDiff x - [u = x ∧ startsReal w] · sgn(p)| ≤ [v = x] + walkDummyDeg E r w x`.
In particular, for a closed walk starting and ending at `n`, `|degDiff x| ≤ walkDummyDeg E r w x`. -/
theorem splitWalk_dummy_degDiff_abs {E : List (ℕ × ℕ)} {n r : ℕ}
    (hloop : ∀ q ∈ E, q.1 ≠ q.2)
    (hreal_lt : ∀ e (he : e < E.length), e < r → E[e].1 < n ∧ E[e].2 < n)
    (hdummy_n : ∀ e (he : e < E.length), r ≤ e → E[e].1 = n ∧ E[e].2 < n)
    {u v : ℕ} {w : List ℕ} (hw : EdgeWalk E u v w) (p : Bool) {x : ℕ} (hx : x < n) :
    let res := splitWalk r p w
    Int.natAbs (walkDegDiff E res.1 res.2.1 x - (if u = x ∧ startsReal r w then paritySign p else 0)) ≤
      (if v = x then 1 else 0) + walkDummyDeg E r w x := by
  suffices h : ∀ k (u v : ℕ) (w : List ℕ), w.length ≤ k → EdgeWalk E u v w → ∀ p : Bool,
      let res := splitWalk r p w
      Int.natAbs (walkDegDiff E res.1 res.2.1 x - (if u = x ∧ startsReal r w then paritySign p else 0)) ≤
        (if v = x then 1 else 0) + walkDummyDeg E r w x from
    h w.length u v w le_rfl hw p
  intro k
  induction k with
  | zero =>
    intro u v w hlen hw p
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
    subst hw0
    simp [splitWalk, startsReal, walkDegDiff, walkDeg_nil, walkDummyDeg]
  | succ k ih =>
    intro u v w hlen hw p
    cases hw with
    | nil u =>
      simp [splitWalk, startsReal, walkDegDiff, walkDeg_nil, walkDummyDeg]
    | @cons u w₁ v e rest he hend hrest =>
      have hrest_len : rest.length ≤ k := by simp at hlen; omega
      dsimp only
      by_cases her : e < r
      · -- Real edge `e`: endpoints `u, w₁ < n`
        have hne : E[e].1 ≠ E[e].2 := hloop _ (List.getElem_mem he)
        have hneq : u ≠ w₁ := by rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
        have hinc : (if E[e].1 = x ∨ E[e].2 = x then (1 : ℤ) else 0) =
            (if u = x then 1 else 0) + (if w₁ = x then 1 else 0) := by
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; by_cases hux : u = x <;> by_cases hwx : w₁ = x <;> simp_all
          · rw [h1, h2]; by_cases hux : u = x <;> by_cases hwx : w₁ = x <;> simp_all
        have hdm : walkDummyDeg E r (e :: rest) x = walkDummyDeg E r rest x := by
          simp [walkDummyDeg, Nat.not_le.2 her]
        simp only [splitWalk, her, ↓reduceIte, startsReal, decide_true, and_true, hdm]
        set res := splitWalk r (!p) rest
        have hdiff_step :
            walkDegDiff E (if p then res.1 else e :: res.1)
              (if p then e :: res.2.1 else res.2.1) x -
              (if u = x then paritySign p else 0) =
            walkDegDiff E res.1 res.2.1 x + (if w₁ = x then paritySign p else 0) := by
          cases p <;> simp [walkDegDiff, walkDeg_cons he, paritySign] <;>
            rw [hinc] <;> split_ifs <;> omega
        have hstep_eq :
            (if p = true then (res.1, e :: res.2.1, res.2.2) else (e :: res.1, res.2.1, res.2.2)).1 =
              (if p then res.1 else e :: res.1) ∧
            (if p = true then (res.1, e :: res.2.1, res.2.2) else (e :: res.1, res.2.1, res.2.2)).2.1 =
              (if p then e :: res.2.1 else res.2.1) := by
          cases p <;> simp
        rw [hstep_eq.1, hstep_eq.2, hdiff_step]
        cases hrest with
        | nil _ =>
          have hres0 : res = ([], [], !p) := rfl
          rw [hres0]
          simp only [walkDegDiff, walkDeg_nil, Int.natCast_zero, sub_self, zero_add, walkDummyDeg,
            List.filter_nil, Nat.add_zero]
          by_cases hvx : v = x
          · cases p <;> simp [hvx, paritySign]
          · simp [hvx]
        | @cons _ w₂ _ e₂ rest₂ he₂ hend₂ hrest₂ =>
          by_cases her₂ : e₂ < r
          · -- Next edge `e₂` is also real: `w₁` cancels!
            have hih := ih w₁ v (e₂ :: rest₂) hrest_len (.cons he₂ hend₂ hrest₂) (!p)
            change Int.natAbs (walkDegDiff E res.1 res.2.1 x -
              (if w₁ = x ∧ startsReal r (e₂ :: rest₂) = true then paritySign (!p) else 0)) ≤
              (if v = x then 1 else 0) + walkDummyDeg E r (e₂ :: rest₂) x at hih
            have hsr : startsReal r (e₂ :: rest₂) = true := by simp [startsReal, her₂]
            simp only [hsr, and_true] at hih
            have hcancel : walkDegDiff E res.1 res.2.1 x + (if w₁ = x then paritySign p else 0) =
                walkDegDiff E res.1 res.2.1 x - (if w₁ = x then paritySign (!p) else 0) := by
              cases p <;> by_cases hwx : w₁ = x <;> simp [hwx, paritySign, sub_eq_add_neg]
            rw [hcancel]
            exact hih
          · -- Next edge `e₂` is a dummy edge `(n, w₁)`, so `w₂ = n`!
            have hrle₂ : r ≤ e₂ := by omega
            have ⟨hd1, _⟩ := hdummy_n e₂ he₂ hrle₂
            have ⟨hr1, hr2⟩ := hreal_lt e he her
            have hw₁_lt : w₁ < n := by rcases hend with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
            have hw₂n : w₂ = n := by
              rcases hend₂ with ⟨h1, _⟩ | ⟨h1, _⟩
              · omega
              · exact h1.symm.trans hd1
            have he2_eq : E[e₂].2 = w₁ := by
              rcases hend₂ with ⟨h1, _⟩ | ⟨_, h2⟩
              · omega
              · exact h2
            have hres₂ : res = splitWalk r (!p) rest₂ := by
              simp [res, splitWalk, her₂]
            have hih₂ := ih w₂ v rest₂ (by simp at hrest_len; omega) hrest₂ (!p)
            rw [← hres₂, hw₂n] at hih₂
            have hnx : n ≠ x := by omega
            simp only [hnx, false_and, ↓reduceIte, sub_zero] at hih₂
            have hdm₂ : walkDummyDeg E r (e₂ :: rest₂) x =
                (if w₁ = x then 1 else 0) + walkDummyDeg E r rest₂ x := by
              simp only [walkDummyDeg, List.filter_cons, decide_eq_true_eq, hrle₂, ↓reduceIte,
                walkDeg_cons he₂, hd1, he2_eq]
              by_cases hwx : w₁ = x
              · simp [hwx]
              · simp [hwx, hnx]
            rw [hdm₂]
            have htri : Int.natAbs (walkDegDiff E res.1 res.2.1 x +
                (if w₁ = x then paritySign p else 0)) ≤
                Int.natAbs (walkDegDiff E res.1 res.2.1 x) +
                Int.natAbs (if w₁ = x then paritySign p else 0) :=
              Int.natAbs_add_le _ _
            have hterm : Int.natAbs (if w₁ = x then paritySign p else 0) =
                if w₁ = x then 1 else 0 := by
              cases p <;> by_cases hwx : w₁ = x <;> simp [hwx, paritySign]
            omega
      · -- Dummy edge `e ≥ r`: `E[e] = (n, z)` with `z < n`
        have hrle : r ≤ e := by omega
        have ⟨hd1, _⟩ := hdummy_n e he hrle
        have hsr : startsReal r (e :: rest) = false := by simp [startsReal, her]
        simp only [splitWalk, her, ↓reduceIte, hsr, Bool.false_eq_true, and_false, sub_zero]
        set res := splitWalk r p rest
        have hih := ih w₁ v rest hrest_len hrest p
        change Int.natAbs (walkDegDiff E res.1 res.2.1 x -
          (if w₁ = x ∧ startsReal r rest = true then paritySign p else 0)) ≤
          (if v = x then 1 else 0) + walkDummyDeg E r rest x at hih
        have hdm : walkDummyDeg E r (e :: rest) x =
            (if E[e].2 = x then 1 else 0) + walkDummyDeg E r rest x := by
          simp only [walkDummyDeg, List.filter_cons, decide_eq_true_eq, hrle, ↓reduceIte,
            walkDeg_cons he, hd1]
          have hnx : n ≠ x := by omega
          by_cases h2x : E[e].2 = x
          · simp [h2x]
          · simp [h2x, hnx]
        rw [hdm]
        rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩
        · -- `u = n`, `w₁ = E[e].2`
          have htri : Int.natAbs (walkDegDiff E res.1 res.2.1 x) ≤
              Int.natAbs (walkDegDiff E res.1 res.2.1 x -
                (if w₁ = x ∧ startsReal r rest = true then paritySign p else 0)) +
              Int.natAbs (if w₁ = x ∧ startsReal r rest = true then paritySign p else 0) := by
            have := Int.natAbs_add_le
              (walkDegDiff E res.1 res.2.1 x -
                (if w₁ = x ∧ startsReal r rest = true then paritySign p else 0))
              (if w₁ = x ∧ startsReal r rest = true then paritySign p else 0)
            simpa using this
          have hterm : Int.natAbs (if w₁ = x ∧ startsReal r rest = true then paritySign p else 0) ≤
              if E[e].2 = x then 1 else 0 := by
            rw [h2]
            cases p <;> cases startsReal r rest <;> by_cases hwx : w₁ = x <;> simp [hwx, paritySign]
          omega
        · -- `u = E[e].2`, `w₁ = n`
          have hw₁n : w₁ = n := h1.symm.trans hd1
          have hnx : n ≠ x := by omega
          rw [hw₁n] at hih
          simp only [hnx, false_and, ↓reduceIte, sub_zero] at hih
          omega

end Vizing
