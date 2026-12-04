module

public import Vizing.FanProg.Lemma42Prog
public import Vizing.FanProg.MultiVizingUProg
public import Vizing.DS9.Bundle

/-!
# Linkability and non-recursive module bundle for `Vizing/FanProg/`

Verifies that all six `Vizing/FanProg/` modules (`fanProgMod`, `fanProgUMod`, `multiFanProgMod`,
`multiFanProgUMod`, `fanCommonMod`, `multiFanCommonMod`) have pairwise disjoint procedure names,
are deterministic (`Module.NoRand`), and link cleanly in strictly non-recursive order alongside
`Vizing.DS9.ds9CoreMods` / `Vizing.DS9.ds9Mods`:

* `fanProgMods_nodup`: distinctness of
  `linkNames [fanProgMod, fanProgUMod, multiFanProgMod, multiFanProgUMod, fanCommonMod,
  multiFanCommonMod]`.
* `fanProgAllMods`: all six modules in caller-before-callee order
  (`[fanProgMod, fanProgUMod, multiFanProgMod, multiFanProgUMod, multiFanCommonMod, fanCommonMod]`).
* `fanProgAllMods_nodup`, `fanProgAllMods_noRand`: distinct names and determinism.
* `fanProgAllMods_ds9CoreMods_nodup`, `fanProgAllMods_ds9Mods_nodup`: disjointness against `DS9`.
* `fanProgAllMods_ds9Mods_callsValid`: every procedure in `fanProgAllMods`, when linked in front
  of `ds9Mods`, calls only procedures at strictly higher indices within `fanProgAllMods ++ ds9Mods`
  (confirming both strict non-recursion and that every external callee name resolves).
-/

@[expose] public section

open WordRAM Vizing.DS9

namespace Vizing.FanProg

/-- All six `Vizing/FanProg/` modules have pairwise disjoint procedure names and can be linked
together without name collisions. -/
theorem fanProgMods_nodup :
    (linkNames [fanProgMod, fanProgUMod, multiFanProgMod, multiFanProgUMod,
      fanCommonMod, multiFanCommonMod]).Nodup :=
  nodup_of_check (by decide)

/-- All six `Vizing/FanProg/` modules ordered caller-before-callee for non-recursive linking
(`multiFanCommonMod` precedes `fanCommonMod` because `multiFindRepeat` calls `clearSeenColors`,
and all six precede `ds9CoreMods`). -/
def fanProgAllMods : List (Module String) :=
  [fanProgMod, fanProgUMod, multiFanProgMod, multiFanProgUMod, multiFanCommonMod, fanCommonMod]

theorem fanProgAllMods_nodup : (linkNames fanProgAllMods).Nodup :=
  nodup_of_check (by decide)

theorem fanProgAllMods_noRand : ∀ m ∈ fanProgAllMods, m.NoRand := by
  intro m hm
  simp only [fanProgAllMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fanProgMod_noRand
  · exact fanProgUMod_noRand
  · exact multiFanProgMod_noRand
  · exact multiFanProgUMod_noRand
  · exact multiFanCommonMod_noRand
  · exact fanCommonMod_noRand

private theorem linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  simp [linkNames, linkProcs_append]

theorem fanProgAllMods_ds9CoreMods_nodup :
    (linkNames (fanProgAllMods ++ ds9CoreMods)).Nodup := by
  rw [linkNames_append, List.nodup_append]
  refine ⟨fanProgAllMods_nodup, ds9CoreMods_nodup, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hall : (linkNames fanProgAllMods).all (fun s => decide (s ∉ linkNames ds9CoreMods)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall x hx) hy

theorem fanProgAllMods_ds9Mods_nodup :
    (linkNames (fanProgAllMods ++ ds9Mods)).Nodup := by
  rw [linkNames_append, List.nodup_append]
  refine ⟨fanProgAllMods_nodup, ds9Mods_nodup, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hall : (linkNames fanProgAllMods).all (fun s => decide (s ∉ linkNames ds9Mods)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall x hx) hy

private def stmtCallsInRange (lo hi : ℕ) : Stmt → Bool
  | .nop | .assign _ _ | .store _ _ | .rand _ | .ret _ => true
  | .call _ f _ => decide (lo < f ∧ f < hi)
  | .seq s₁ s₂ => stmtCallsInRange lo hi s₁ && stmtCallsInRange lo hi s₂
  | .cond _ s₁ s₂ => stmtCallsInRange lo hi s₁ && stmtCallsInRange lo hi s₂
  | .loop _ s => stmtCallsInRange lo hi s

private theorem stmtCallsInRange_sound {lo hi : ℕ} {s : Stmt}
    (h : stmtCallsInRange lo hi s = true) :
    ∀ j, s.Calls j → lo < j ∧ j < hi := by
  induction s with
  | nop | assign _ _ | store _ _ | rand _ | ret _ => intro j hj; cases hj
  | call _ f _ =>
    intro j hj
    simp only [Stmt.Calls] at hj; subst hj
    simpa [stmtCallsInRange] using h
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsInRange, Bool.and_eq_true] at h
    intro j hj; rcases hj with h1 | h2
    · exact ih₁ h.1 j h1
    · exact ih₂ h.2 j h2
  | cond _ s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsInRange, Bool.and_eq_true] at h
    intro j hj; rcases hj with h1 | h2
    · exact ih₁ h.1 j h1
    · exact ih₂ h.2 j h2
  | loop _ s ih =>
    intro j hj; exact ih h j hj

private def checkProcsInRange (idx : String → ℕ) (hi : ℕ) :
    ℕ → List (String × Body String) → Bool
  | _, [] => true
  | i, (_, b) :: rest => stmtCallsInRange i hi (b idx) && checkProcsInRange idx hi (i + 1) rest

private theorem checkProcsInRange_sound {idx : String → ℕ} {hi : ℕ} :
    ∀ {off : ℕ} {ps : List (String × Body String)},
      checkProcsInRange idx hi off ps = true →
      ∀ k (hk : k < ps.length) j, (ps[k].2 idx).Calls j → off + k < j ∧ j < hi
  | _, [], _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | off, (_, b) :: rest, h, 0, _, j, hj => by
    simp only [checkProcsInRange, Bool.and_eq_true] at h
    simpa using stmtCallsInRange_sound h.1 j hj
  | off, (_, _) :: rest, h, k + 1, hk, j, hj => by
    simp only [checkProcsInRange, Bool.and_eq_true] at h
    have ih := checkProcsInRange_sound h.2 k (by simpa using hk) j (by simpa using hj)
    omega

private theorem checkProcsInRange_append {idx : String → ℕ} {hi off : ℕ}
    {ps₁ ps₂ : List (String × Body String)}
    (h1 : checkProcsInRange idx hi off ps₁ = true)
    (h2 : checkProcsInRange idx hi (off + ps₁.length) ps₂ = true) :
    checkProcsInRange idx hi off (ps₁ ++ ps₂) = true := by
  induction ps₁ generalizing off with
  | nil => simpa using h2
  | cons q rest ih =>
    rcases q with ⟨nm, b⟩
    simp only [List.cons_append, checkProcsInRange, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2)⟩

private def fanDs9Idx : String → ℕ :=
  linkIndex (fanProgAllMods ++ ds9Mods)

private def chunk0 : List String := linkNames fanProgAllMods
private def chunk1 : List String := (ds9DetMod.procs.map Prod.fst).take 31
private def chunk2 : List String := (ds9DetMod.procs.map Prod.fst).drop 31
private def chunk3 : List String := linkNames [ds9SampleMod, dllMod, vsetsMod, idxSetMod]
private def chunk4 : List String := linkNames [colorCountMod, ds9RandLeafMod, rdictStubMod]

private def fastFanDs9Idx (s : String) : ℕ :=
  let i0 := chunk0.idxOf s
  if i0 < 34 then i0
  else
    let i1 := chunk1.idxOf s
    if i1 < 31 then 34 + i1
    else
      let i2 := chunk2.idxOf s
      if i2 < 30 then 65 + i2
      else
        let i3 := chunk3.idxOf s
        if i3 < 25 then 95 + i3
        else 120 + chunk4.idxOf s

private theorem list_idxOf_append_eq {α : Type*} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) (x : α) :
    (l₁ ++ l₂).idxOf x = if l₁.idxOf x < l₁.length then l₁.idxOf x else l₁.length + l₂.idxOf x := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    by_cases h : x = a
    · subst h; simp
    · simp only [List.cons_append, List.idxOf_cons_ne _ (Ne.symm h), List.length_cons, ih]
      split_ifs <;> omega

private theorem fanDs9Names_eq_chunks :
    linkNames (fanProgAllMods ++ ds9Mods) =
      chunk0 ++ (chunk1 ++ (chunk2 ++ (chunk3 ++ chunk4))) := by
  have h12 : chunk1 ++ chunk2 = ds9DetMod.procs.map Prod.fst := List.take_append_drop 31 _
  rw [← List.append_assoc chunk1, h12]
  simp [chunk0, chunk3, chunk4, ds9Mods, ds9CoreMods, linkNames, linkProcs, List.map_append,
    List.append_assoc]

private theorem fanDs9Idx_eq_fast : fanDs9Idx = fastFanDs9Idx := by
  funext s
  change (linkNames (fanProgAllMods ++ ds9Mods)).idxOf s = fastFanDs9Idx s
  rw [fanDs9Names_eq_chunks]
  simp only [list_idxOf_append_eq, fastFanDs9Idx]
  have h0 : chunk0.length = 34 := rfl
  have h1 : chunk1.length = 31 := rfl
  have h2 : chunk2.length = 30 := rfl
  have h3 : chunk3.length = 25 := rfl
  simp only [h0, h1, h2, h3]
  split_ifs <;> omega

private theorem checkProcsInRange_fanProgAllMods :
    checkProcsInRange fanDs9Idx (linkProcs (fanProgAllMods ++ ds9Mods)).length 0
      (linkProcs fanProgAllMods) = true := by
  have hlen : (linkProcs (fanProgAllMods ++ ds9Mods)).length = 138 := rfl
  rw [hlen, fanDs9Idx_eq_fast]
  have h1 : checkProcsInRange fastFanDs9Idx 138 0 fanProgMod.procs = true := by decide
  have h2 : checkProcsInRange fastFanDs9Idx 138 4 fanProgUMod.procs = true := by decide
  have h3 : checkProcsInRange fastFanDs9Idx 138 8 multiFanProgMod.procs = true := by decide
  have h4 : checkProcsInRange fastFanDs9Idx 138 19 multiFanProgUMod.procs = true := by decide
  have h5 : checkProcsInRange fastFanDs9Idx 138 25 multiFanCommonMod.procs = true := by decide
  have h6 : checkProcsInRange fastFanDs9Idx 138 32 fanCommonMod.procs = true := by decide
  simp only [fanProgAllMods, linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsInRange_append h1 (checkProcsInRange_append h2 (checkProcsInRange_append h3
    (checkProcsInRange_append h4 (checkProcsInRange_append h5 h6))))

/-- When `fanProgAllMods` is linked in front of `ds9Mods`, every procedure `i` in `fanProgAllMods`
calls only valid indices `j` strictly above `i` and within the linked program. -/
theorem fanProgAllMods_ds9Mods_callsValid :
    let p := link (fanProgAllMods ++ ds9Mods)
    ∀ i s, i < (linkProcs fanProgAllMods).length →
      p.procs[i]? = some s → ∀ j, s.Calls j → i < j ∧ j < p.procs.length := by
  intro p i s hi hs j hj
  have hi_all : i < (linkProcs (fanProgAllMods ++ ds9Mods)).length := by
    rw [linkProcs_append, List.length_append]; omega
  have hget : p.procs[i]? = some ((linkProcs fanProgAllMods)[i].2 fanDs9Idx) := by
    simp only [p, link, fanDs9Idx, List.getElem?_map, List.getElem?_eq_getElem hi_all,
      Option.map_some, Option.some.injEq]
    simp [linkProcs_append, List.getElem_append_left hi]
  rw [hget, Option.some.injEq] at hs
  subst hs
  have hres := checkProcsInRange_sound checkProcsInRange_fanProgAllMods i hi j hj
  simpa [p, link] using hres

end Vizing.FanProg
