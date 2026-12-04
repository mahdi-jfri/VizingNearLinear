module

public import Vizing.MSVA.FanAlg
public import Vizing.MSVAProg.ColorScan

/-!
# Helper Definitions and Subprocedures for Vizing Fan WordRAM Programs

This file provides the array encodings, pure lemmas, and two small helper WordRAM procedures used
by `Vizing/MSVAProg/FanProg.lean`:

* `cursorList`, `inFanList`, `clearInFanPrefix`, `clearCursorPrefix` and their length/update/end
  lemmas.
* `vizingFanCursorLoop_steps_indep`: output `(fan, color, idx)` of `vizingFanCursorLoop` is
  independent of the initial step counter.
* `iteEqProg (a, b, v)`: returns `if a = b then v else 0` in `O(1)` time without branching the
  caller's symbolic-execution state.
* `vizingFanClean (otherEndP)`: resets `inFan` and `cursor` over the `≤ Δ` edges of a constructed
  fan in `O(|F| + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

namespace Vizing.MSVAProg

/-! ### Pure helpers for `cursor`, `inFan`, and `vizingFanCursorLoop` -/

/-- `n`-word array encoding a cursor function `cur : Fin n → ℕ`. -/
def cursorList {n : ℕ} (cur : Fin n → ℕ) : List ℕ :=
  List.ofFn cur

@[simp, sep_len] theorem length_cursorList {n : ℕ} (cur : Fin n → ℕ) :
    (cursorList cur).length = n := by
  simp [cursorList]

theorem cursorList_getElem {n : ℕ} (cur : Fin n → ℕ) {i : ℕ} (hi : i < n)
    {h : i < (cursorList cur).length} :
    (cursorList cur)[i]'h = cur ⟨i, hi⟩ := by
  simp [cursorList]

theorem cursorList_zero (n : ℕ) :
    cursorList (fun _ : Fin n => 0) = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun i _ _ => by simp [cursorList]

theorem cursorList_set_eq_update {n : ℕ} (cur : Fin n → ℕ) (v : Fin n) (val : ℕ) :
    (cursorList cur).set v.val val = cursorList (Function.update cur v val) := by
  refine List.ext_getElem (by simp) fun i _ hi₂ => ?_
  have hin : i < n := by simpa using hi₂
  rw [List.getElem_set, cursorList_getElem _ hin, cursorList_getElem _ hin]
  by_cases h : v.val = i
  · subst h; simp
  · have hne : (⟨i, hin⟩ : Fin n) ≠ v := fun heq => h (congrArg Fin.val heq).symm
    simp [h, Function.update_of_ne hne]

/-- `m`-word array encoding membership and 1-based index in a duplicate-free list `F : List (Fin m)`. -/
def inFanList {m : ℕ} (F : List (Fin m)) : List ℕ :=
  List.ofFn fun e : Fin m => if e ∈ F then F.idxOf e + 1 else 0

@[simp, sep_len] theorem length_inFanList {m : ℕ} (F : List (Fin m)) :
    (inFanList F).length = m := by
  simp [inFanList]

theorem inFanList_getElem {m : ℕ} (F : List (Fin m)) {i : ℕ} (hi : i < m)
    {h : i < (inFanList F).length} :
    (inFanList F)[i]'h = if (⟨i, hi⟩ : Fin m) ∈ F then F.idxOf ⟨i, hi⟩ + 1 else 0 := by
  simp [inFanList]

theorem inFanList_nil (m : ℕ) :
    inFanList ([] : List (Fin m)) = List.replicate m 0 := by
  refine List.ext_getElem (by simp) fun i _ _ => by simp [inFanList]

theorem inFanList_set_append {m : ℕ} {F : List (Fin m)} {e : Fin m} (hnot : e ∉ F) :
    (inFanList F).set e.val (F.length + 1) = inFanList (F ++ [e]) := by
  refine List.ext_getElem (by simp) fun i _ hi₂ => ?_
  have him : i < m := by simpa using hi₂
  rw [List.getElem_set, inFanList_getElem _ him, inFanList_getElem _ him]
  by_cases h : e.val = i
  · subst h
    have hidx : (F ++ [e]).idxOf e = F.length := by
      rw [List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, Nat.add_zero]
    simp [hidx]
  · have hne : (⟨i, him⟩ : Fin m) ≠ e := fun heq => h (congrArg Fin.val heq).symm
    simp only [h, ↓reduceIte, List.mem_append, List.mem_singleton, hne, or_false]
    by_cases hm : (⟨i, him⟩ : Fin m) ∈ F
    · simp only [hm, ↓reduceIte, List.idxOf_append_of_mem hm]
    · simp only [hm, ↓reduceIte]

/-- Partial clearing of `inFan` over the first `i` edges of `F`. -/
def clearInFanPrefix {m : ℕ} (inFan : List ℕ) (F : List (Fin m)) (i : ℕ) : List ℕ :=
  (F.take i).foldl (fun a e => a.set e.val 0) inFan

/-- Partial clearing of `cursor` over the leaves of the first `i` edges of `F`. -/
def clearCursorPrefix {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (x : Fin n) (cursor : List ℕ) (F : List (Fin es.length)) (i : ℕ) : List ℕ :=
  (F.take i).foldl
    (fun a e => if hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e then
      a.set ((EdgeGraph.ofEdgeList es hloop).otherEnd hx).val 0 else a)
    cursor

@[simp, sep_len] theorem length_clearInFanPrefix {m : ℕ} (inFan : List ℕ) (F : List (Fin m)) (i : ℕ) :
    (clearInFanPrefix inFan F i).length = inFan.length := by
  unfold clearInFanPrefix
  generalize F.take i = l
  induction l generalizing inFan with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp, sep_len] theorem length_clearCursorPrefix {n : ℕ} {es : List (Fin n × Fin n)}
    (hloop : IsLoopless es) (x : Fin n) (cursor : List ℕ) (F : List (Fin es.length)) (i : ℕ) :
    (clearCursorPrefix hloop x cursor F i).length = cursor.length := by
  unfold clearCursorPrefix
  generalize F.take i = l
  induction l generalizing cursor with
  | nil => rfl
  | cons e t ih =>
    simp only [List.foldl_cons]
    split_ifs <;> simp [ih]

theorem clearInFanPrefix_succ {m : ℕ} (inFan : List ℕ) {F : List (Fin m)} {i : ℕ}
    (hi : i < F.length) :
    clearInFanPrefix inFan F (i + 1) = (clearInFanPrefix inFan F i).set (F[i]).val 0 := by
  unfold clearInFanPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem clearCursorPrefix_succ {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (x : Fin n) (cursor : List ℕ) {F : List (Fin es.length)} {i : ℕ} (hi : i < F.length)
    (hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends F[i]) :
    clearCursorPrefix hloop x cursor F (i + 1) =
      (clearCursorPrefix hloop x cursor F i).set
        ((EdgeGraph.ofEdgeList es hloop).otherEnd hx).val 0 := by
  unfold clearCursorPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  simp only [hx, ↓reduceDIte]

theorem clearInFanPrefix_getD {m : ℕ} (inFan : List ℕ) (F : List (Fin m)) (i : ℕ)
    (hm : inFan.length = m) (e : Fin m) :
    (clearInFanPrefix inFan F i).getD e.val 0 =
      if e ∈ F.take i then 0 else inFan.getD e.val 0 := by
  unfold clearInFanPrefix
  generalize F.take i = l
  induction l generalizing inFan with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hlen' : (inFan.set a.val 0).length = m := by simp [hm]
    rw [ih _ hlen']
    by_cases ht : e ∈ t
    · simp [ht]
    · simp only [ht, or_false, ↓reduceIte]
      by_cases ha : e = a
      · subst ha; simp only [↓reduceIte]; exact getD_set_self' (by omega)
      · have hne : a.val ≠ e.val := fun h => ha (Fin.ext h.symm)
        simp only [ha, ↓reduceIte]; exact getD_set_ne' hne

theorem clearCursorPrefix_getD {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (x : Fin n) (cursor : List ℕ) (F : List (Fin es.length)) (i : ℕ)
    (hn : cursor.length = n) (hFinc : ∀ e ∈ F, x ∈ (EdgeGraph.ofEdgeList es hloop).ends e)
    (v : Fin n) :
    (clearCursorPrefix hloop x cursor F i).getD v.val 0 =
      if v ∈ fanLeaves (EdgeGraph.ofEdgeList es hloop) x (F.take i) then 0
      else cursor.getD v.val 0 := by
  unfold clearCursorPrefix
  have hFinc' : ∀ e ∈ F.take i, x ∈ (EdgeGraph.ofEdgeList es hloop).ends e :=
    fun e he => hFinc e (List.mem_of_mem_take he)
  generalize F.take i = l at hFinc' ⊢
  induction l generalizing cursor with
  | nil => simp [fanLeaves]
  | cons a t ih =>
    have ha_inc : x ∈ (EdgeGraph.ofEdgeList es hloop).ends a := hFinc' a List.mem_cons_self
    have ht_inc : ∀ e ∈ t, x ∈ (EdgeGraph.ofEdgeList es hloop).ends e :=
      fun e he => hFinc' e (List.mem_cons_of_mem _ he)
    simp only [List.foldl_cons, ha_inc, ↓reduceDIte, fanLeaves, List.map_cons, List.mem_cons]
    have hlen' : (cursor.set ((EdgeGraph.ofEdgeList es hloop).otherEnd ha_inc).val 0).length = n := by
      simp [hn]
    rw [ih _ hlen' ht_inc]
    by_cases ht : v ∈ fanLeaves (EdgeGraph.ofEdgeList es hloop) x t
    · simp [fanLeaves] at ht ⊢; simp [ht]
    · simp only [fanLeaves] at ht ⊢
      simp only [ht, or_false, ↓reduceIte]
      by_cases hv : v = (EdgeGraph.ofEdgeList es hloop).otherEnd ha_inc
      · subst hv; simp only [↓reduceIte]; exact getD_set_self' (by omega)
      · have hne : ((EdgeGraph.ofEdgeList es hloop).otherEnd ha_inc).val ≠ v.val :=
          fun h => hv (Fin.ext h.symm)
        simp only [hv, ↓reduceIte]; exact getD_set_ne' hne

theorem clearInFanPrefix_end {m : ℕ} (F : List (Fin m)) :
    clearInFanPrefix (inFanList F) F F.length = List.replicate m 0 := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have him : i < m := by simpa using hi₂
  rw [← List.getD_eq_getElem _ _ hi₁, clearInFanPrefix_getD _ F F.length (length_inFanList F) ⟨i, him⟩,
    List.take_length, List.getElem_replicate]
  split_ifs with hm
  · rfl
  · rw [List.getD_eq_getElem _ _ (by simp [him]), inFanList_getElem F him]
    simp [hm]

theorem clearCursorPrefix_end {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (x : Fin n) {cur : Fin n → ℕ} {F : List (Fin es.length)}
    (hFinc : ∀ e ∈ F, x ∈ (EdgeGraph.ofEdgeList es hloop).ends e)
    (hsupp : ∀ v : Fin n, cur v ≠ 0 → v ∈ fanLeaves (EdgeGraph.ofEdgeList es hloop) x F) :
    clearCursorPrefix hloop x (cursorList cur) F F.length = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hin : i < n := by simpa using hi₂
  rw [← List.getD_eq_getElem _ _ hi₁,
    clearCursorPrefix_getD hloop x _ F F.length (length_cursorList cur) hFinc ⟨i, hin⟩,
    List.take_length, List.getElem_replicate]
  split_ifs with hm
  · rfl
  · rw [List.getD_eq_getElem _ _ (by simp [hin]), cursorList_getElem cur hin]
    by_contra hne
    exact hm (hsupp ⟨i, hin⟩ hne)

/-- `vizingFanCursorLoop` output `(fan, color, idx)` is independent of the initial `steps` counter. -/
theorem vizingFanCursorLoop_steps_indep {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ) (x : V) (base : V → Finset ℕ)
    (stopColor : Option ℕ) :
    ∀ (fuel : ℕ) (F : List E) (yk : V) (cur : V → ℕ) (s₁ s₂ : ℕ),
      let r₁ := vizingFanCursorLoop G κ φ x base stopColor fuel F yk cur s₁
      let r₂ := vizingFanCursorLoop G κ φ x base stopColor fuel F yk cur s₂
      r₁.fan = r₂.fan ∧ r₁.color = r₂.color ∧ r₁.idx = r₂.idx
  | 0, _, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | fuel + 1, F, yk, cur, s₁, s₂ => by
    dsimp only [vizingFanCursorLoop]
    split_ifs
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases nbrEdge G φ x _ with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some eNext =>
        dsimp only
        split_ifs
        · exact ⟨rfl, rfl, rfl⟩
        · exact vizingFanCursorLoop_steps_indep G κ φ x base stopColor fuel _ _ _ (s₁ + 1) (s₂ + 1)
        · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

/-- Key cardinality helper: a duplicate-free list `F` of edges incident to `x` has length `≤ G.deg x`. -/
theorem fan_length_le_deg {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {x : Fin n} {F : List (Fin es.length)} (hnd : F.Nodup)
    (hinc : ∀ e ∈ F, x ∈ (EdgeGraph.ofEdgeList es hloop).ends e) :
    F.length ≤ (EdgeGraph.ofEdgeList es hloop).deg x := by
  rw [← List.toFinset_card_of_nodup hnd, EdgeGraph.deg]
  refine Finset.card_le_card fun e he => ?_
  exact EdgeGraph.mem_incident.mpr ⟨Finset.mem_univ _, hinc e (List.mem_toFinset.mp he)⟩

theorem fan_length_lt_deg_of_not_mem {n : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {x : Fin n} {F : List (Fin es.length)} (hnd : F.Nodup)
    (hinc : ∀ e ∈ F, x ∈ (EdgeGraph.ofEdgeList es hloop).ends e)
    {eNext : Fin es.length} (heNext : x ∈ (EdgeGraph.ofEdgeList es hloop).ends eNext)
    (hnot : eNext ∉ F) :
    F.length < (EdgeGraph.ofEdgeList es hloop).deg x := by
  have hnd' : (F ++ [eNext]).Nodup :=
    List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun a ha b hb hab => by
      simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hnot ha⟩
  have hinc' : ∀ e ∈ F ++ [eNext], x ∈ (EdgeGraph.ofEdgeList es hloop).ends e := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hinc e h1
    · rw [List.mem_singleton.mp h2]; exact heNext
  have hle := fan_length_le_deg hnd' hinc'
  simp only [List.length_append, List.length_singleton] at hle
  omega

/-! ### 1. Branchless-for-caller equality select: `iteEqProg` -/

/-- Return `v` if `a = b`, else `0`. Calling this avoids splitting the caller's continuation. -/
wram_def iteEqProg (a, b, v) {
  if a == b {
    return v
  } else {
    return 0
  }
}

/-- Specification of `iteEqProg`. -/
def iteEqSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (a, b, v) args => ⌜args = [a, b, v] ∧ 1 < 2 ^ w⌝
  post := fun (a, b, v) args r => ⌜args = [a, b, v] ∧ r = if a = b then v else 0⌝

theorem iteEqProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some iteEqProg) :
    MeetsPriv w p f ((iteEqSpec w).withCost fun _ _ => 15) := by
  intro isPriv
  sep_enter ⟨a, b, v⟩ with hw
  sep_run

theorem iteEqProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some iteEqProg) :
    Meets w p f ((iteEqSpec w).withCost fun _ _ => 15) :=
  (iteEqProg_meetsPriv hp).meets

/-! ### 2. Cleanup helper: `vizingFanClean` -/

/-- Zero `inFan[e]` and `cursor[otherEnd(e, x)]` for every edge `e` in `fanBuf[0 .. fLen - 1]`. -/
wram_def vizingFanClean (otherEndP : ℕ) (edges, x, fanBuf, fLen, cursor, inFan) {
  for i in 0 .. fLen {
    ei := mem[fanBuf + i]
    mem[inFan + ei] := 0
    yi := otherEndP(edges, ei, x)
    mem[cursor + yi] := 0
  }
  return 0
}

/-- Specification parameter for `vizingFanClean`. -/
structure FanCleanArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  x : Fin n
  F : List (Fin es.length)
  cap : ℕ
  cur : Fin n → ℕ

/-- Specification of `vizingFanClean`. -/
def vizingFanCleanSpec (w : ℕ) : Spec FanCleanArg where
  pre := fun a args =>
    ⨆ (eP : ℕ) (fanP : ℕ) (curP : ℕ) (inFanP : ℕ),
      ⌜args = [eP, a.x.val, fanP, a.F.length, curP, inFanP] ∧
        a.F.length ≤ a.cap ∧
        (∀ e ∈ a.F, a.x ∈ (EdgeGraph.ofEdgeList a.es a.hloop).ends e) ∧
        (∀ v : Fin a.n, a.cur v ≠ 0 →
          v ∈ fanLeaves (EdgeGraph.ofEdgeList a.es a.hloop) a.x a.F) ∧
        1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list fanP (finPad a.cap a.F) *
      Assn.list curP (cursorList a.cur) *
      Assn.list inFanP (inFanList a.F)
  post := fun a args r =>
    ⨆ (eP : ℕ) (fanP : ℕ) (curP : ℕ) (inFanP : ℕ),
      ⌜args = [eP, a.x.val, fanP, a.F.length, curP, inFanP] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list fanP (finPad a.cap a.F) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0)

private theorem vizingFanClean_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (vizingFanClean otherEndP))
    (hoth : OMeets (Oracle.priv isPriv) w p otherEndP
      (((otherEndSpec w).withCost fun _ _ => 30).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((vizingFanCleanSpec w).withCost fun a _ => 80 * a.F.length + 25).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, x, F, cap, cur⟩ with hcap hFinc hsupp hw
  have hpad_len : (finPad cap F).length = cap := length_finPad hcap
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[eP, x.val, fanP, F.length, curP, inFanP, i, t.1, t.2], (),
      i ≤ F.length,
      70 * (F.length - i) + 10,
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list fanP (finPad cap F),
       Assn.list curP (clearCursorPrefix hloop x (cursorList cur) F i),
       Assn.list inFanP (clearInFanPrefix (inFanList F) F i)]⟩) with ⟨ei, yi⟩
  · have hi : i < F.length := hhi
    have hei : (finPad cap F)[i]'(by wr_omega) = (F[i]'hi).val := finPad_getElem hi (by wr_omega)
    have hei_lt : (finPad cap F)[i]'(by wr_omega) < es.length := by
      rw [hei]; exact (F[i]'hi).isLt
    have hx_i : x ∈ (EdgeGraph.ofEdgeList es hloop).ends F[i] := hFinc _ (List.getElem_mem hi)
    sep_step
    have hei_1_lt : ei_1 < es.length := by rw [hei_1]; exact hei_lt
    sep_step
    have hei_1_eq : ei_1 = (F[i]'hi).val := by rw [hei_1]; exact hei
    sep_step from ⟨n, es, hloop, F[i]'hi, x, hx_i⟩
    sep_run
    · rw [hyi_1]; exact (clearCursorPrefix_succ hloop x (cursorList cur) hi hx_i).symm
    · rw [hei_1_eq]; exact (clearInFanPrefix_succ (inFanList F) hi).symm
  · sep_run
    · exact clearCursorPrefix_end hloop x hFinc hsupp
    · exact clearInFanPrefix_end F

theorem vizingFanClean_meetsPriv {w : ℕ} {p : Program} {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (vizingFanClean otherEndP))
    (hoth : MeetsPriv w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((vizingFanCleanSpec w).withCost fun a _ => 80 * a.F.length + 25) :=
  fun isPriv => vizingFanClean_omeets isPriv hp (hoth isPriv)

theorem vizingFanClean_meets {w : ℕ} {p : Program} {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (vizingFanClean otherEndP))
    (hoth : Meets w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((vizingFanCleanSpec w).withCost fun a _ => 80 * a.F.length + 25) :=
  meets_iff_omeets_none.mpr <|
    vizingFanClean_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hoth)

end Vizing.MSVAProg
