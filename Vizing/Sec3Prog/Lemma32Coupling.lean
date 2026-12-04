module

public import Vizing.Sec3Prog.Lemma32PinBase

/-!
# Per-copy isolated coupling and Markov good-copy guarantee (`Lemma32Coupling`)

Couples a single copy `j < r` inside the interleaved parallel batch of Lemma 3.2 (`bipartite.tex`)
to its own isolated deterministic **while**-loop state machine:

* `FootRuns.change_omega_pos`: `FootRuns` has no `.rand` constructor, so executions transfer across
  arbitrary random tapes `ω` and bit positions `pos`.
* `withValsOk` & `TriP.intro_withValsOk`: records `∀ a v, h a = some v → v < 2 ^ w` on a pre-state
  heap so isolated per-copy initial memories are automatically word-bounded.
* `tapePosAt` & `tapeDrawModel_of_tapeExtractSeq`: links `Sec3Prob.tapeExtractSeq` on slice `j`
  to iterative `tapeDrawModel` calls on the full flat tape `xs`.
* `IsoCopyCtx`, `IsoCopySnap`, `isoStep`, `isoChOf`, `isoNext`, `isoBadIdxSet`: builds the isolated
  deterministic state machine for copy `j` from the pinned frozen-base heap `h_base` and initial
  copy/view heaps, applying `Sec3Prob.singleRunGen_markov_half` at `singleWhileBudget` to obtain a
  bad-sequence set `Bad j` with `2 * (Bad j).card ≤ uList.length ^ (B + 1)` such that every
  `seqIdx ∉ Bad j` terminates the **while** loop in `≤ B` steps without truncation.
* `CopyTracksIso`, `lemma32AdvanceCopy_tracks_iso`, `CopyTracksIso.tick_lt_maxTick`: proves that
  a good copy `j` tracks its isolated trajectory in lockstep throughout the interleaved execution,
  never enters `.failedPhase`, and always has `tick < parMaxTick m Δ`, ruling out `win = r`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory
open scoped ENNReal

namespace Vizing

open Bipartite EdgeGraph

namespace Sec3

/-! ### 1. `FootRuns.change_omega_pos`, `withValsOk`, and `exists_matchingChoices_of_pairs` -/

private theorem expr_eval_change_pos {w : ℕ} {st : State} (pos₂ : ℕ) :
    ∀ (e : Expr), e.eval w { st with pos := pos₂ } = e.eval w st
  | .const _ => rfl
  | .reg _ => rfl
  | .load a => by simp only [Expr.eval, expr_eval_change_pos pos₂ a]
  | .bin _ a b => by simp only [Expr.eval, expr_eval_change_pos pos₂ a, expr_eval_change_pos pos₂ b]

theorem evalArgs_change_pos {w : ℕ} {st : State} (pos₂ : ℕ) :
    ∀ (args : List Expr), evalArgs w { st with pos := pos₂ } args = evalArgs w st args
  | [] => rfl
  | e :: es => by simp only [evalArgs, expr_eval_change_pos pos₂ e, evalArgs_change_pos pos₂ es]

theorem _root_.WordRAM.Expr.ReadsIn.change_pos {w : ℕ} {st : State} {R : ℕ → Prop} (pos₂ : ℕ) :
    ∀ {e : Expr}, e.ReadsIn w st R → e.ReadsIn w { st with pos := pos₂ } R
  | .const _, _ => trivial
  | .reg _, _ => trivial
  | .load a, ⟨ha, hx⟩ =>
    ⟨ha.change_pos pos₂, fun x h => hx x (by rwa [expr_eval_change_pos pos₂ a] at h)⟩
  | .bin _ _ _, ⟨ha, hb⟩ => ⟨ha.change_pos pos₂, hb.change_pos pos₂⟩

theorem FootRuns.change_omega_pos {w : ℕ} {p : Program} {ω₁ ω₂ : ℕ → Bool} {R W : ℕ → Prop}
    {s : Stmt} {st st' : State} {o : Outcome} {k : ℕ} (pos₂ : ℕ)
    (hf : FootRuns w p ω₁ R W s st o st' k) :
    FootRuns w p ω₂ R W s { st with pos := pos₂ } o { st' with pos := pos₂ } k := by
  induction hf generalizing pos₂ with
  | nop st => exact .nop _
  | assign r e st v hre he =>
    exact .assign r e { st with pos := pos₂ } v (hre.change_pos pos₂)
      (by rwa [expr_eval_change_pos])
  | store a e st x v hra hre ha he hwx =>
    exact .store a e { st with pos := pos₂ } x v (hra.change_pos pos₂) (hre.change_pos pos₂)
      (by rwa [expr_eval_change_pos]) (by rwa [expr_eval_change_pos]) hwx
  | ret e st v hre he =>
    exact .ret e { st with pos := pos₂ } v (hre.change_pos pos₂) (by rwa [expr_eval_change_pos])
  | seq_ret s t st st₁ v c₁ _ ih =>
    exact .seq_ret s t _ _ v c₁ (ih pos₂)
  | seq_norm s t st st₁ st₂ o c₁ c₂ _ _ ih1 ih2 =>
    exact .seq_norm s t _ _ _ o c₁ c₂ (ih1 pos₂) (ih2 pos₂)
  | cond_true e s t st st' v o c hre he hv _ ih =>
    exact .cond_true e s t _ _ v o c (hre.change_pos pos₂)
      (by rwa [expr_eval_change_pos]) hv (ih pos₂)
  | cond_false e s t st st' o c hre he _ ih =>
    exact .cond_false e s t _ _ o c (hre.change_pos pos₂)
      (by rwa [expr_eval_change_pos]) (ih pos₂)
  | loop_false e body st hre he =>
    exact .loop_false e body { st with pos := pos₂ } (hre.change_pos pos₂)
      (by rwa [expr_eval_change_pos])
  | loop_ret e body st st₁ v u c₁ hre he hv _ ih =>
    exact .loop_ret e body _ _ v u c₁ (hre.change_pos pos₂)
      (by rwa [expr_eval_change_pos]) hv (ih pos₂)
  | loop_next e body st st₁ st₂ v o c₁ c₂ hre he hv _ _ ih1 ih2 =>
    exact .loop_next e body _ _ _ v o c₁ c₂ (hre.change_pos pos₂)
      (by rwa [expr_eval_change_pos]) hv (ih1 pos₂) (ih2 pos₂)
  | call r f args st st₁ vs body o₁ c₁ hargs heval hp _ ih =>
    exact .call r f args { st with pos := pos₂ } { st₁ with pos := pos₂ } vs body o₁ c₁
      (fun e he => (hargs e he).change_pos pos₂) (by rwa [evalArgs_change_pos]) hp (ih pos₂)

/-- Strengthen an assertion `P` with the fact that all stored heap values are `< 2 ^ w`. -/
def withValsOk (w : ℕ) (P : Assn) : Assn :=
  fun h c => P h c ∧ ∀ a v, h a = some v → v < 2 ^ w

theorem withValsOk_le (w : ℕ) (P : Assn) : withValsOk w P ≤ P :=
  fun _ _ hx => hx.1

theorem TriP.intro_withValsOk {w : ℕ} {p : Program} {ρ : Regs} {c : ℤ} {R1 R2 : Assn}
    {s : Stmt} {Q : Outcome → Regs → Assn} {ε : ENNReal}
    (h : TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * (R1 * withValsOk w R2)) s Q ε) :
    TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * (R1 * R2)) s Q ε := by
  intro st hp hf c₀ hpre hd hin hok hw
  obtain ⟨hρ, hRest⟩ := Assn.pure_credits_apply.mp hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, hc0, hR1, hR2⟩ := hRest
  have hvals2 : ∀ a v, h2 a = some v → v < 2 ^ w := by
    intro a v hav
    have h12 : (h1.union h2).In st.mem := (Heap.in_union hd).mp hin |>.1
    have h2in : h2.In st.mem := (Heap.in_union hd12).mp h12 |>.2
    rw [← h2in a v hav]
    exact hw.2 a
  have hpre' : (⌜st.regs = ρ⌝ * $ c * (R1 * withValsOk w R2)) (h1.union h2) c₀ := by
    refine Assn.pure_credits_apply.mpr ⟨hρ, ?_⟩
    exact ⟨h1, h2, c1, c2, hd12, rfl, hc0, hR1, hR2, hvals2⟩
  exact h st (h1.union h2) hf c₀ hpre' hd hin hok hw

/-- Build a `BipExtChoices G Δ` agreeing with per-edge endpoint orientation `(u0 e, v0 e)` and
missing colors `(cu0 e, cv0 e)` on every edge `e ∈ U \ (Φ ∪ C)`. -/
theorem exists_matchingChoices_of_pairs {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {U Phi C : Finset (Fin m)} (hU : G.IsMatching U) {χ : Fin m → Option ℕ}
    (u0 v0 cu0 cv0 : Fin m → ℕ)
    (hvalid : ∀ e ∈ U, e ∉ Phi ∪ C →
      ∃ (hu : u0 e < n) (hv : v0 e < n),
        G.ends e = s(⟨u0 e, hu⟩, ⟨v0 e, hv⟩) ∧
        cu0 e ∈ G.miss Δ χ ⟨u0 e, hu⟩ ∧
        cv0 e ∈ G.miss Δ χ ⟨v0 e, hv⟩) :
    ∃ ch : BipExtChoices G Δ,
      ∀ e ∈ U, e ∉ Phi ∪ C →
        (ch.orient e).1.1 = u0 e ∧ (ch.orient e).2.1 = v0 e ∧
        ch.pickMiss χ (ch.orient e).1 = cu0 e ∧
        ch.pickMiss χ (ch.orient e).2 = cv0 e := by
  classical
  obtain ⟨ch₀⟩ := exists_bipExtChoices G Δ
  let orientFn : Fin m → Fin n × Fin n := fun e =>
    if h : e ∈ U ∧ e ∉ Phi ∪ C then
      let hv := hvalid e h.1 h.2
      (⟨u0 e, hv.choose⟩, ⟨v0 e, hv.choose_spec.choose⟩)
    else ch₀.orient e
  have horient_spec : ∀ e ∈ G.edges, G.ends e = s((orientFn e).1, (orientFn e).2) := by
    intro e he
    dsimp only [orientFn]
    split_ifs with h
    · exact (hvalid e h.1 h.2).choose_spec.choose_spec.1
    · exact ch₀.orient_spec e he
  let pickMissFn : (Fin m → Option ℕ) → Fin n → ℕ := fun χ' w =>
    if h1 : ∃ e ∈ U, e ∉ Phi ∪ C ∧ (orientFn e).1 = w ∧ χ' = χ then
      cu0 h1.choose
    else if h2 : ∃ e ∈ U, e ∉ Phi ∪ C ∧ (orientFn e).2 = w ∧ χ' = χ then
      cv0 h2.choose
    else
      ch₀.pickMiss χ' w
  have hpickMiss_mem : ∀ χ' w, (G.miss Δ χ' w).Nonempty → pickMissFn χ' w ∈ G.miss Δ χ' w := by
    intro χ' w hne
    dsimp only [pickMissFn]
    split_ifs with h1 h2
    · set e₀ := h1.choose
      obtain ⟨heU, hnot, hwu, rfl⟩ := h1.choose_spec
      have he_or : orientFn e₀ = (⟨u0 e₀, (hvalid e₀ heU hnot).choose⟩,
          ⟨v0 e₀, (hvalid e₀ heU hnot).choose_spec.choose⟩) := by
        dsimp only [orientFn]; rw [dite_eq_left ⟨heU, hnot⟩]
      rw [← hwu, he_or]
      exact (hvalid e₀ heU hnot).choose_spec.choose_spec.2.1
    · set e₀ := h2.choose
      obtain ⟨heU, hnot, hwv, rfl⟩ := h2.choose_spec
      have he_or : orientFn e₀ = (⟨u0 e₀, (hvalid e₀ heU hnot).choose⟩,
          ⟨v0 e₀, (hvalid e₀ heU hnot).choose_spec.choose⟩) := by
        dsimp only [orientFn]; rw [dite_eq_left ⟨heU, hnot⟩]
      rw [← hwv, he_or]
      exact (hvalid e₀ heU hnot).choose_spec.choose_spec.2.2
    · exact ch₀.pickMiss_mem χ' w hne
  refine ⟨⟨orientFn, horient_spec, pickMissFn, hpickMiss_mem, ch₀.pickPhi, ch₀.pickPhi_mem⟩, ?_⟩
  intro e heU hnot
  have heE : e ∈ G.edges := hU.1 heU
  have he_or : orientFn e = (⟨u0 e, (hvalid e heU hnot).choose⟩,
      ⟨v0 e, (hvalid e heU hnot).choose_spec.choose⟩) := by
    dsimp only [orientFn]; rw [dite_eq_left ⟨heU, hnot⟩]
  have hu_ne_v : (orientFn e).1 ≠ (orientFn e).2 := by
    have hdiag := G.loopless e heE
    rw [horient_spec e heE, Sym2.mk_isDiag_iff] at hdiag
    exact hdiag
  refine ⟨by simp [he_or], by simp [he_or], ?_, ?_⟩
  · dsimp only [pickMissFn]
    have h1 : ∃ e' ∈ U, e' ∉ Phi ∪ C ∧ (orientFn e').1 = (orientFn e).1 ∧ χ = χ :=
      ⟨e, heU, hnot, rfl, rfl⟩
    rw [dite_eq_left h1]
    set e₀ := h1.choose
    obtain ⟨he'U, _, he'u, _⟩ := h1.choose_spec
    have heq : e₀ = e := hU.eq_of_mem_ends (v := (orientFn e).1) he'U heU
      (by rw [horient_spec e₀ (hU.1 he'U), ← he'u]; exact Sym2.mem_mk_left _ _)
      (by rw [horient_spec e heE]; exact Sym2.mem_mk_left _ _)
    rw [heq]
  · dsimp only [pickMissFn]
    have hnot1 : ¬ ∃ e' ∈ U, e' ∉ Phi ∪ C ∧ (orientFn e').1 = (orientFn e).2 ∧ χ = χ := by
      rintro ⟨e', he'U, _, he'u, _⟩
      have heq : e' = e := hU.eq_of_mem_ends (v := (orientFn e).2) he'U heU
        (by rw [horient_spec e' (hU.1 he'U), ← he'u]; exact Sym2.mem_mk_left _ _)
        (by rw [horient_spec e heE]; exact Sym2.mem_mk_right _ _)
      subst heq; exact hu_ne_v he'u
    have h2 : ∃ e' ∈ U, e' ∉ Phi ∪ C ∧ (orientFn e').2 = (orientFn e).2 ∧ χ = χ :=
      ⟨e, heU, hnot, rfl, rfl⟩
    rw [dite_eq_right hnot1, dite_eq_left h2]
    set e₀ := h2.choose
    obtain ⟨he'U, _, he'v, _⟩ := h2.choose_spec
    have heq : e₀ = e := hU.eq_of_mem_ends (v := (orientFn e).2) he'U heU
      (by rw [horient_spec e₀ (hU.1 he'U), ← he'v]; exact Sym2.mem_mk_right _ _)
      (by rw [horient_spec e heE]; exact Sym2.mem_mk_right _ _)
    rw [heq]

/-! ### 2. `tapeDrawModel` vs `tapeExtractSeq` bridge -/

theorem tapeDrawModel_eq_some_of_first {tape : List ℕ} {endPos k pos target : ℕ}
    (hle : pos ≤ target) (hlt : target < endPos)
    (hacc : tape.getD target 0 < k)
    (hskip : ∀ p, pos ≤ p → p < target → k ≤ tape.getD p 0) :
    tapeDrawModel tape endPos k pos = some (tape.getD target 0, target + 1) := by
  by_cases hEq : pos = target
  · subst hEq
    unfold tapeDrawModel
    rw [dite_eq_left hlt, ite_eq_left hacc]
  · have hlt_pos : pos < endPos := by omega
    have hrej : ¬ (tape.getD pos 0 < k) := by
      have := hskip pos le_rfl (by omega); omega
    conv_lhs => unfold tapeDrawModel
    rw [dite_eq_left hlt_pos, ite_eq_right hrej]
    exact tapeDrawModel_eq_some_of_first (by omega) hlt hacc
      (fun p hp1 hp2 => hskip p (by omega) hp2)
termination_by target - pos

/-- Cursor position in the flat tape `xs` before draw `d` of copy `j` when copy `j`'s slice has
at least `t` accepted entries. -/
def tapePosAt {r t b k : ℕ} (xs : List ℕ) (hxs : xs.length = r * (8 * t))
    (hlt : ∀ x ∈ xs, x < 2 ^ b) (j : Fin r)
    (htI : t ≤ (acceptedIndices k (tapeSlice xs hxs hlt j)).card) (d : ℕ) : ℕ :=
  if hd : d = 0 then j.1 * (8 * t)
  else if hle : d ≤ t then
    j.1 * (8 * t) + ((acceptedIndices k (tapeSlice xs hxs hlt j)).orderEmbOfFin rfl
      ⟨d - 1, by omega⟩).1 + 1
  else (j.1 + 1) * (8 * t)

theorem tapePosAt_zero {r t b k : ℕ} (xs : List ℕ) (hxs : xs.length = r * (8 * t))
    (hlt : ∀ x ∈ xs, x < 2 ^ b) (j : Fin r)
    (htI : t ≤ (acceptedIndices k (tapeSlice xs hxs hlt j)).card) :
    tapePosAt xs hxs hlt j htI 0 = j.1 * (8 * t) := by
  simp [tapePosAt]

theorem tapeExtractSeq_card_ge {cap b k t : ℕ} {f : Fin cap → Fin (2 ^ b)} {seq : Fin t → Fin k}
    (h : tapeExtractSeq k f t = some seq) :
    t ≤ (acceptedIndices k f).card := by
  dsimp only [tapeExtractSeq] at h
  split_ifs at h with hle
  exact hle

theorem tapeDrawModel_of_tapeExtractSeq {r t b k : ℕ} {xs : List ℕ}
    {hxs : xs.length = r * (8 * t)} {hlt : ∀ x ∈ xs, x < 2 ^ b} {j : Fin r}
    {seq : Fin t → Fin k}
    (hex : tapeExtractSeq k (tapeSlice xs hxs hlt j) t = some seq)
    {d : ℕ} (hd : d < t) :
    tapeDrawModel xs ((j.1 + 1) * (8 * t)) k
      (tapePosAt xs hxs hlt j (tapeExtractSeq_card_ge hex) d) =
      some ((seq ⟨d, hd⟩).1, tapePosAt xs hxs hlt j (tapeExtractSeq_card_ge hex) (d + 1)) := by
  have htI : t ≤ (acceptedIndices k (tapeSlice xs hxs hlt j)).card := tapeExtractSeq_card_ge hex
  set I := acceptedIndices k (tapeSlice xs hxs hlt j)
  have hseq_eq : ∀ i : Fin t,
      (seq i).1 = (tapeSlice xs hxs hlt j (I.orderEmbOfFin rfl ⟨i.1, lt_of_lt_of_le i.2 htI⟩)).1 := by
    intro i
    dsimp only [tapeExtractSeq] at hex
    rw [dite_eq_left htI, Option.some.injEq] at hex
    exact (congrArg (fun g => (g i).1) hex).symm
  let idx_d : Fin (8 * t) := I.orderEmbOfFin rfl ⟨d, lt_of_lt_of_le hd htI⟩
  let target : ℕ := j.1 * (8 * t) + idx_d.1
  have htarget_lt_end : target < (j.1 + 1) * (8 * t) := by
    dsimp only [target]; rw [Nat.add_mul, Nat.one_mul]; omega
  have htarget_lt_xs : target < xs.length := by
    rw [hxs]
    exact lt_of_lt_of_le htarget_lt_end (Nat.mul_le_mul_right _ j.2)
  have hget_target : xs.getD target 0 = (seq ⟨d, hd⟩).1 := by
    rw [List.getD_eq_getElem _ _ htarget_lt_xs, hseq_eq ⟨d, hd⟩]
    rfl
  have hacc : xs.getD target 0 < k := by rw [hget_target]; exact (seq ⟨d, hd⟩).2
  have hpos_le : tapePosAt xs hxs hlt j htI d ≤ target := by
    dsimp only [tapePosAt]
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceDIte, target]; omega
    · have hle : d ≤ t := by omega
      simp only [hd0, ↓reduceDIte, hle, target]
      have hlt_emb : (I.orderEmbOfFin rfl ⟨d - 1, by omega⟩) < idx_d :=
        (I.orderEmbOfFin rfl).strictMono (show (⟨d - 1, by omega⟩ : Fin I.card) < ⟨d, by omega⟩ by
          simp [Fin.lt_def]; omega)
      have : (I.orderEmbOfFin rfl ⟨d - 1, by omega⟩).1 < idx_d.1 := hlt_emb
      dsimp only [I] at this
      omega
  have hskip : ∀ p, tapePosAt xs hxs hlt j htI d ≤ p → p < target → k ≤ xs.getD p 0 := by
    intro p hp1 hp2
    have hp_lo : j.1 * (8 * t) ≤ p := by
      dsimp only [tapePosAt] at hp1
      split_ifs at hp1 <;> omega
    let off : ℕ := p - j.1 * (8 * t)
    have hoff_lt : off < 8 * t := by dsimp only [off, target] at *; omega
    have hp_eq : p = j.1 * (8 * t) + off := by omega
    have hp_lt_xs : p < xs.length := by
      rw [hxs]; exact lt_of_lt_of_le (lt_trans hp2 htarget_lt_end) (Nat.mul_le_mul_right _ j.2)
    by_contra hlt_k
    push Not at hlt_k
    have hmemI : (⟨off, hoff_lt⟩ : Fin (8 * t)) ∈ I := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change xs[j.1 * (8 * t) + off]'_ < k
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hp_eq]
      exact hlt_k
    have hrange : (⟨off, hoff_lt⟩ : Fin (8 * t)) ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin I rfl]; exact hmemI
    obtain ⟨c, hc⟩ := hrange
    have hc_lt : c < ⟨d, lt_of_lt_of_le hd htI⟩ := by
      refine (I.orderEmbOfFin rfl).lt_iff_lt.mp ?_
      rw [hc]
      change off < idx_d.1
      dsimp only [off, target] at *; omega
    have hc_val : c.1 < d := hc_lt
    by_cases hd0 : d = 0
    · omega
    · have hle : d ≤ t := by omega
      have hpos_eq : tapePosAt xs hxs hlt j htI d =
          j.1 * (8 * t) + (I.orderEmbOfFin rfl ⟨d - 1, by omega⟩).1 + 1 := by
        dsimp only [tapePosAt]; simp [hd0, hle, I]
      have hle_emb : I.orderEmbOfFin rfl c ≤ I.orderEmbOfFin rfl ⟨d - 1, by omega⟩ :=
        (I.orderEmbOfFin rfl).monotone (show c ≤ ⟨d - 1, by omega⟩ by simp [Fin.le_def]; omega)
      rw [hc] at hle_emb
      have : off ≤ (I.orderEmbOfFin rfl ⟨d - 1, by omega⟩).1 := hle_emb
      omega
  have hnext_eq : target + 1 = tapePosAt xs hxs hlt j htI (d + 1) := by
    dsimp only [tapePosAt]
    have hne : d + 1 ≠ 0 := by omega
    have hle : d + 1 ≤ t := by omega
    simp only [hne, ↓reduceDIte, hle, Nat.add_sub_cancel, target, idx_d, I]
  rw [← hnext_eq, ← hget_target]
  exact tapeDrawModel_eq_some_of_first hpos_le htarget_lt_end hacc hskip

/-! ### 3. Isolated per-copy deterministic state machine & Markov bad-sequence set -/

theorem copyBlockVNode_le_stride (cb n m Δ : ℕ) :
    copyBlockVNode cb n m Δ ≤ cb + copyBlockStride n m Δ := by
  unfold copyBlockVNode copyBlockStride; dsimp only; omega

/-- Fixed copy-specific context for isolating copy `(cb, vh)` against a pinned `h_base`. -/
structure IsoCopyCtx (w : ℕ) (p : Program) (stepCred : ℕ) where
  P : Alg1StepProcs p
  hWS : Meets w p P.fWhileStep ((alg1WhileStepSpec stepCred).withCost fun _ _ => 0)
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  U : Finset (Fin cfg.m)
  α : ℕ
  β : ℕ
  bh : ℕ
  vh : ℕ
  cb : ℕ
  h_base : Heap
  h_base_ok : bipBaseFrozen bh cfg G χ_base missL0 h_base 0
  h_base_addr : h_base.AddrOk w
  h_edges : G.edges = Finset.univ
  hΔ_ge : 1 ≤ cfg.Δ
  hΔ_max : G.maxDeg ≤ cfg.Δ
  hΔ_le_m : cfg.Δ ≤ cfg.m
  hU_match : G.IsMatching U
  hU_pos : 0 < U.card
  hχ_part : G.IsPartialColoring cfg.Δ χ_base
  hU_uncol : ∀ e ∈ U, χ_base e = none
  hlc : G.IsTwoLeastCommon cfg.Δ χ_base α β
  hα_in : α ∈ Finset.Icc 1 cfg.Δ
  hβ_in : β ∈ Finset.Icc 1 cfg.Δ
  hαβ : α ≠ β
  hbh_w : bh < 2 ^ w
  hvh_w : vh < 2 ^ w
  hcb_w : cb < 2 ^ w
  hm_w : cfg.m < 2 ^ w
  hΔ_w : cfg.Δ < 2 ^ w
  hdisj_base : ∀ a, copyRW cb vh cfg.n cfg.m cfg.Δ (parViewCap cfg.m cfg.Δ) a → h_base a = none
  hdisj_vc : ∀ a, viewRW vh cfg.n cfg.m cfg.Δ (parViewCap cfg.m cfg.Δ) a →
    ¬ (cb ≤ a ∧ a < cb + copyBlockStride cfg.n cfg.m cfg.Δ)

/-- Concrete isolated snapshot of a single copy running `alg1WhileStep` on its own memory. -/
structure IsoCopySnap {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred) where
  mem : ℕ → ℕ
  h_view : Heap
  h_copy : Heap
  c_view : ℤ
  χ : Fin C.cfg.m → Option ℕ
  ns : ℕ
  phiL : List (Fin C.cfg.m)
  cL : List (Fin C.cfg.m)
  remCap : ℕ
  hmem_w : ∀ a, mem a < 2 ^ w
  hbase_in : C.h_base.In mem
  hview_ok : bipView C.vh
    (BipViewCfg.sequential C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ))
    C.G C.χ_base χ C.missL0 ns h_view c_view
  hcopy_ok : alg1CopyMem C.cb (copyBlockCfg C.cb C.cfg.n C.cfg.m C.cfg.Δ)
    C.G phiL cL remCap 0 h_copy 0
  hview_in : h_view.In mem
  hcopy_in : h_copy.In mem
  hview_addr : h_view.AddrOk w
  hcopy_addr : h_copy.AddrOk w
  hWInv : WhileInv C.G C.cfg.Δ C.U C.χ_base C.α C.β ⟨χ, phiL.toFinset, cL.toFinset, C.α, C.β⟩
  hns_rem : ns + 4 * remCap ≤ parViewCap C.cfg.m C.cfg.Δ

def IsoCopySnap.proj {w : ℕ} {p : Program} {stepCred : ℕ} {C : IsoCopyCtx w p stepCred}
    (s : IsoCopySnap C) : BipExtState (Fin C.cfg.m) :=
  ⟨s.χ, s.phiL.toFinset, s.cL.toFinset, C.α, C.β⟩

/-- Pairwise disjointness of `h_base`, `h_view`, `h_copy` from the layout disjointness facts. -/
theorem IsoCopySnap.disj {w : ℕ} {p : Program} {stepCred : ℕ} {C : IsoCopyCtx w p stepCred}
    (s : IsoCopySnap C) :
    C.h_base.Disjoint s.h_view ∧ (C.h_base.union s.h_view).Disjoint s.h_copy := by
  have hle := copyBlockVNode_le_stride C.cb C.cfg.n C.cfg.m C.cfg.Δ
  have hd_bv : C.h_base.Disjoint s.h_view := fun a => by
    by_cases hv : s.h_view a = none
    · exact Or.inr hv
    · exact Or.inl (C.hdisj_base a (Or.inr ((bipView_dom s.hview_ok a).mp hv)))
  have hd_bc : C.h_base.Disjoint s.h_copy := fun a => by
    by_cases hc : s.h_copy a = none
    · exact Or.inr hc
    · have hr := (alg1CopyMem_dom s.hcopy_ok a).mp hc
      exact Or.inl (C.hdisj_base a (Or.inl ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩))
  have hd_vc : s.h_view.Disjoint s.h_copy := fun a => by
    by_cases hv : s.h_view a = none
    · exact Or.inl hv
    · refine Or.inr ?_
      by_contra hc
      have hr := (alg1CopyMem_dom s.hcopy_ok a).mp hc
      exact C.hdisj_vc a ((bipView_dom s.hview_ok a).mp hv) ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩
  exact ⟨hd_bv, Heap.disjoint_union_left.mpr ⟨hd_bc, hd_vc⟩⟩

/-- Build the initial isolated snapshot `s₀` from the initial concrete heaps `h_view_0`, `h_copy_0`. -/
def IsoCopySnap.init {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    {h_view_0 h_copy_0 : Heap} {c_view_0 : ℤ}
    (hview_ok : bipView C.vh
      (BipViewCfg.sequential C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ))
      C.G C.χ_base C.χ_base C.missL0 0 h_view_0 c_view_0)
    (hcopy_ok : alg1CopyMem C.cb (copyBlockCfg C.cb C.cfg.n C.cfg.m C.cfg.Δ)
      C.G [] [] (parBudget C.cfg.m C.cfg.Δ) 0 h_copy_0 0)
    (hview_addr : h_view_0.AddrOk w) (hcopy_addr : h_copy_0.AddrOk w)
    (hbase_vals : ∀ a v, C.h_base a = some v → v < 2 ^ w)
    (hview_vals : ∀ a v, h_view_0 a = some v → v < 2 ^ w)
    (hcopy_vals : ∀ a v, h_copy_0 a = some v → v < 2 ^ w) :
    IsoCopySnap C := by
  have hle := copyBlockVNode_le_stride C.cb C.cfg.n C.cfg.m C.cfg.Δ
  have hd_bv : C.h_base.Disjoint h_view_0 := fun a => by
    by_cases hv : h_view_0 a = none
    · exact Or.inr hv
    · exact Or.inl (C.hdisj_base a (Or.inr ((bipView_dom hview_ok a).mp hv)))
  have hd_bc : C.h_base.Disjoint h_copy_0 := fun a => by
    by_cases hc : h_copy_0 a = none
    · exact Or.inr hc
    · have hr := (alg1CopyMem_dom hcopy_ok a).mp hc
      exact Or.inl (C.hdisj_base a (Or.inl ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩))
  have hd_vc : h_view_0.Disjoint h_copy_0 := fun a => by
    by_cases hv : h_view_0 a = none
    · exact Or.inl hv
    · refine Or.inr ?_
      by_contra hc
      have hr := (alg1CopyMem_dom hcopy_ok a).mp hc
      exact C.hdisj_vc a ((bipView_dom hview_ok a).mp hv) ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩
  have hd_bvc : (C.h_base.union h_view_0).Disjoint h_copy_0 :=
    Heap.disjoint_union_left.mpr ⟨hd_bc, hd_vc⟩
  let hU : Heap := (C.h_base.union h_view_0).union h_copy_0
  let mem0 : ℕ → ℕ := fun a => (hU a).getD 0
  have hU_in : hU.In mem0 := fun a v hav => by simp [mem0, hav]
  have h12_in := (Heap.in_union hd_bvc).mp hU_in
  have hbv_in := (Heap.in_union hd_bv).mp h12_in.1
  refine
    { mem := mem0
      h_view := h_view_0
      h_copy := h_copy_0
      c_view := c_view_0
      χ := C.χ_base
      ns := 0
      phiL := []
      cL := []
      remCap := parBudget C.cfg.m C.cfg.Δ
      hmem_w := fun a => by
        dsimp only [mem0, hU]
        cases h1 : C.h_base a with
        | some v =>
          have : ((C.h_base.union h_view_0).union h_copy_0) a = some v := by
            simp [Heap.union, h1]
          rw [this]; exact hbase_vals a v h1
        | none =>
          cases h2 : h_view_0 a with
          | some v =>
            have : ((C.h_base.union h_view_0).union h_copy_0) a = some v := by
              simp [Heap.union, h1, h2]
            rw [this]; exact hview_vals a v h2
          | none =>
            cases h3 : h_copy_0 a with
            | some v =>
              have : ((C.h_base.union h_view_0).union h_copy_0) a = some v := by
                simp [Heap.union, h1, h2, h3]
              rw [this]; exact hcopy_vals a v h3
            | none =>
              have : ((C.h_base.union h_view_0).union h_copy_0) a = none := by
                simp [Heap.union, h1, h2, h3]
              rw [this]; exact Nat.two_pow_pos w
      hbase_in := hbv_in.1
      hview_ok := hview_ok
      hcopy_ok := hcopy_ok
      hview_in := hbv_in.2
      hcopy_in := h12_in.2
      hview_addr := hview_addr
      hcopy_addr := hcopy_addr
      hWInv := by simpa [List.toFinset_nil, initState] using whileInv_init C.hχ_part C.hU_uncol
      hns_rem := by unfold parViewCap; omega }

/-- Result of one isolated call `alg1WhileStep(bh, vh, cb, e, α, β)` from snapshot `s`. -/
structure IsoStepOut {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    (s : IsoCopySnap C) (e : Fin C.cfg.m) where
  o : Outcome
  st' : State
  k : ℕ
  h_view' : Heap
  h_copy' : Heap
  c_view' : ℤ
  χ' : Fin C.cfg.m → Option ℕ
  ns' : ℕ
  phiL' : List (Fin C.cfg.m)
  cL' : List (Fin C.cfg.m)
  remCap' : ℕ
  u0 : ℕ
  v0 : ℕ
  cu0 : ℕ
  cv0 : ℕ
  hfoot : FootRuns w p (fun _ => false)
    (copyRO C.h_base C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ))
    (copyRW C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ))
    (alg1WhileStep C.P.fGetEnds C.P.fMiss C.P.fDirect C.P.fPaths)
    (startState [C.bh, C.vh, C.cb, e.1, C.α, C.β] s.mem 0) o st' k
  hmem_w' : ∀ a, st'.mem a < 2 ^ w
  hbase_in' : C.h_base.In st'.mem
  hview_ok' : bipView C.vh
    (BipViewCfg.sequential C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ))
    C.G C.χ_base χ' C.missL0 ns' h_view' c_view'
  hcopy_ok' : alg1CopyMem C.cb (copyBlockCfg C.cb C.cfg.n C.cfg.m C.cfg.Δ)
    C.G phiL' cL' remCap' o.value h_copy' 0
  hview_in' : h_view'.In st'.mem
  hcopy_in' : h_copy'.In st'.mem
  hview_addr' : h_view'.AddrOk w
  hcopy_addr' : h_copy'.AddrOk w
  hrem_lt : remCap' < s.remCap
  hns_rem' : ns' + 4 * remCap' ≤ parViewCap C.cfg.m C.cfg.Δ
  hvalid : e ∉ s.proj.Φ ∪ s.proj.C →
    ∃ (hu0 : u0 < C.cfg.n) (hv0 : v0 < C.cfg.n),
      C.G.ends e = s(⟨u0, hu0⟩, ⟨v0, hv0⟩) ∧
      cu0 ∈ C.G.miss C.cfg.Δ s.χ ⟨u0, hu0⟩ ∧
      cv0 ∈ C.G.miss C.cfg.Δ s.χ ⟨v0, hv0⟩
  hmatch : ∀ ch : BipExtChoices C.G C.cfg.Δ,
    (e ∉ s.proj.Φ ∪ s.proj.C →
      (ch.orient e).1.1 = u0 ∧ (ch.orient e).2.1 = v0 ∧
      ch.pickMiss s.χ (ch.orient e).1 = cu0 ∧
      ch.pickMiss s.χ (ch.orient e).2 = cv0) →
    let out := whileStep C.G C.cfg.Δ ch s.proj e
    (out.steps ≤ s.remCap →
      o.value = 0 ∧ remCap' = s.remCap - out.steps ∧
      χ' = out.state.χ ∧
      phiL'.toFinset = out.state.Φ ∧ cL'.toFinset = out.state.C) ∧
    (s.remCap < out.steps →
      o.value = 1 ∧ remCap' = 0 ∧
      χ' = s.χ ∧ phiL' = s.phiL ∧ cL' = s.cL)

theorem isoStep_nonempty {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    (s : IsoCopySnap C) (e : Fin C.cfg.m) (heU : e ∈ C.U) (hrem1 : 1 ≤ s.remCap) :
    Nonempty (IsoStepOut C s e) := by
  let cap := parViewCap C.cfg.m C.cfg.Δ
  let vcfg := BipViewCfg.sequential C.vh C.cfg.n C.cfg.m C.cfg.Δ cap
  let ccfg := copyBlockCfg C.cb C.cfg.n C.cfg.m C.cfg.Δ
  let D : Alg1WhileStepData :=
    ⟨C.cfg, vcfg, ccfg, C.G, C.χ_base, s.χ, C.missL0, s.ns, C.U, s.phiL, s.cL, s.remCap, e, C.α, C.β⟩
  obtain ⟨hd_bv, hd_bvc⟩ := s.disj
  let hOwn : Heap := (C.h_base.union s.h_view).union s.h_copy
  have hpre : ((alg1WhileStepSpec stepCred).withCost fun _ _ => 0).pre D
      [C.bh, C.vh, C.cb, e.1, C.α, C.β] hOwn ((stepCred * s.remCap : ℕ) + 0 + s.c_view + 0 + 0) := by
    refine ⟨hOwn, Heap.empty, (stepCred * s.remCap : ℕ) + 0 + s.c_view + 0, 0,
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, ⟨rfl, rfl⟩⟩
    simp only [alg1WhileStepSpec, Assn.iSup_apply]
    refine ⟨C.bh, C.vh, C.cb, C.h_base.union s.h_view, s.h_copy,
      (stepCred * s.remCap : ℕ) + 0 + s.c_view, 0, hd_bvc, rfl, rfl, ?_, s.hcopy_ok⟩
    refine ⟨C.h_base, s.h_view, (stepCred * s.remCap : ℕ) + 0, s.c_view, hd_bv, rfl, rfl, ?_, s.hview_ok⟩
    refine ⟨Heap.empty, C.h_base, (stepCred * s.remCap : ℕ), 0,
      Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl, ?_, C.h_base_ok⟩
    rw [Assn.pure_mul_apply]
    exact ⟨⟨rfl, hrem1, s.hns_rem, C.hU_match, heU, C.hα_in, C.hβ_in, C.hαβ, s.hWInv⟩, rfl, rfl⟩
  have hin : hOwn.In s.mem :=
    (Heap.in_union hd_bvc).mpr ⟨(Heap.in_union hd_bv).mpr ⟨s.hbase_in, s.hview_in⟩, s.hcopy_in⟩
  have hok : hOwn.AddrOk w :=
    Heap.addrOk_union.mpr ⟨Heap.addrOk_union.mpr ⟨C.h_base_addr, s.hview_addr⟩, s.hcopy_addr⟩
  have hwords : WordsOk w (startState [C.bh, C.vh, C.cb, e.1, C.α, C.β] s.mem 0) := by
    refine wordsOk_startState (fun v hv => ?_) s.hmem_w
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.hbh_w
    · exact C.hvh_w
    · exact C.hcb_w
    · exact lt_trans e.2 C.hm_w
    · exact lt_of_le_of_lt (Finset.mem_Icc.mp C.hα_in).2 C.hΔ_w
    · exact lt_of_le_of_lt (Finset.mem_Icc.mp C.hβ_in).2 C.hΔ_w
  obtain ⟨body, hp_ws, htri⟩ := C.hWS
  rw [C.P.hp_whileStep] at hp_ws; cases hp_ws
  obtain ⟨o, st', k, h', c', hrun, hq, _, hin', hok', _⟩ := htri D
    [C.bh, C.vh, C.cb, e.1, C.α, C.β]
    (startState [C.bh, C.vh, C.cb, e.1, C.α, C.β] s.mem 0) (fun _ => false)
    hOwn Heap.empty ((stepCred * s.remCap : ℕ) + 0 + s.c_view + 0 + 0)
    (by dsimp only; rw [Assn.pure_mul_apply]; exact ⟨rfl, hpre⟩)
    (Heap.disjoint_empty_right _)
    (by rwa [Heap.union_empty]) hok hwords
  have hpost : (((alg1WhileStepSpec stepCred).withCost fun _ _ => 0).post D
      [C.bh, C.vh, C.cb, e.1, C.α, C.β] o.value * Assn.gc) h' c' := hq
  rw [Heap.union_empty] at hin'
  have hw' : WordsOk w st' := (Runs.wordsOk hrun hwords).1
  have hb_raw : BaseRawOk C.h_base C.bh C.cfg s.mem :=
    BaseRawOk.of_bipBaseFrozen C.h_base_ok s.hbase_in
  obtain ⟨nE, nI, nC, nF, hnE_eq, hnI_le, hnC_le, hnF_le, hv_raw⟩ :=
    ViewRawOk.of_bipView C.h_edges s.hview_ok s.hview_in
  have hc_raw_pair := CopyRawOk.of_alg1CopyMem s.hcopy_ok s.hcopy_in
  have hrem_mem : s.mem (C.cb + 9) = s.remCap := hc_raw_pair.2.2.2
  have hcap_le := s.hns_rem
  have hfoot : FootRuns w p (fun _ => false)
      (copyRO C.h_base C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ cap)
      (copyRW C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ cap)
      (alg1WhileStep C.P.fGetEnds C.P.fMiss C.P.fDirect C.P.fPaths)
      (startState [C.bh, C.vh, C.cb, e.1, C.α, C.β] s.mem 0) o st' k :=
    footRuns_alg1WhileStep (P := C.P) hb_raw hv_raw hc_raw_pair.1 e.2 C.hΔ_ge
      (Finset.mem_Icc.mp C.hα_in).2 (Finset.mem_Icc.mp C.hβ_in).2
      (by omega) (by omega) (by omega) (by omega) (by omega)
      C.hdisj_base C.hdisj_vc hrun
  have hbase_in' : C.h_base.In st'.mem := fun a val hav => by
    have hnotW : ¬ copyRW C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ cap a := fun hw => by
      rw [C.hdisj_base a hw] at hav; cases hav
    have hpres := hfoot.mem_preserves a hnotW
    dsimp only [startState] at hpres
    rw [hpres]; exact s.hbase_in a val hav
  obtain ⟨h_main, _, _, _, hd_gc, rfl, _, hmain, _⟩ := hpost
  simp only [alg1WhileStepSpec, Spec.withCost, Assn.iSup_apply] at hmain
  obtain ⟨bh', vh', cs', χ', ns', phiL', cL', remCap', h3⟩ := hmain
  obtain ⟨h2, h_copy', _, c_copy', hd_c, rfl, _, h2', hcopy'⟩ := h3
  obtain ⟨h1, h_view', _, c_view', hd_v, rfl, _, h1', hview'⟩ := h2'
  obtain ⟨h0, h_base', _, _, hd_b, rfl, _, h0', _⟩ := h1'
  obtain ⟨⟨hargs', hrem_lt, hns_le, _, u0, v0, cu0, cv0, hval, hmat⟩, _⟩ :=
    Assn.pure_mul_apply.mp h0'
  injection hargs' with hbh_eq ha1
  injection ha1 with hvh_eq ha2
  injection ha2 with hcs_eq _
  subst hbh_eq hvh_eq hcs_eq
  have hin_main : ((h0.union h_base').union h_view' |>.union h_copy').In st'.mem :=
    ((Heap.in_union hd_gc).mp hin').1
  have hin_vc := (Heap.in_union hd_c).mp hin_main
  have hin_v : h_view'.In st'.mem := ((Heap.in_union hd_v).mp hin_vc.1).2
  have hok_main : ((h0.union h_base').union h_view' |>.union h_copy').AddrOk w :=
    (Heap.addrOk_union.mp hok').1
  have hok_vc := Heap.addrOk_union.mp hok_main
  have hok_v : h_view'.AddrOk w := (Heap.addrOk_union.mp hok_vc.1).2
  have hcc0 : c_copy' = 0 := zeroCredit_alg1CopyMem _ _ _ _ _ _ _ _ _ hcopy'
  subst hcc0
  exact ⟨⟨o, st', k, h_view', h_copy', c_view', χ', ns', phiL', cL', remCap', u0, v0, cu0, cv0,
    hfoot, hw'.2, hbase_in', hview', hcopy', hin_v, hin_vc.2, hok_v, hok_vc.2,
    hrem_lt, le_trans hns_le s.hns_rem, hval, hmat⟩⟩

/-- Execute one isolated step of `alg1WhileStep` on `(s, e)` with `ω := fun _ => false`. -/
noncomputable def isoStep {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    (s : IsoCopySnap C) (e : Fin C.cfg.m) (heU : e ∈ C.U) (hrem1 : 1 ≤ s.remCap) :
    IsoStepOut C s e :=
  Classical.choice (isoStep_nonempty C s e heU hrem1)

/-- State of the isolated deterministic copy machine: either `.live` with a concrete memory
snapshot, or `.ghost` (entered only after budget truncation or out-of-`U` draws). -/
inductive IsoState {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred) where
  | live (s : IsoCopySnap C)
  | ghost (st : BipExtState (Fin C.cfg.m))

def isoProj {w : ℕ} {p : Program} {stepCred : ℕ} {C : IsoCopyCtx w p stepCred} :
    IsoState C → BipExtState (Fin C.cfg.m)
  | .live s => s.proj
  | .ghost st => st

/-- State-dependent missing-color/orientation choice agreeing with `isoStep` on every `e ∈ U \ (Φ ∪ C)`. -/
noncomputable def isoChOf {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred) :
    IsoState C → BipExtChoices C.G C.cfg.Δ
  | .live s =>
    if hrem : 1 ≤ s.remCap then
      (exists_matchingChoices_of_pairs C.hU_match (χ := s.χ)
        (fun e => if he : e ∈ C.U then (isoStep C s e he hrem).u0 else 0)
        (fun e => if he : e ∈ C.U then (isoStep C s e he hrem).v0 else 0)
        (fun e => if he : e ∈ C.U then (isoStep C s e he hrem).cu0 else 0)
        (fun e => if he : e ∈ C.U then (isoStep C s e he hrem).cv0 else 0)
        (fun e he hnot => by
          simp only [dite_eq_left he]
          exact (isoStep C s e he hrem).hvalid hnot)).choose
    else
      Classical.choice (exists_bipExtChoices C.G C.cfg.Δ)
  | .ghost _ => Classical.choice (exists_bipExtChoices C.G C.cfg.Δ)

theorem isoChOf_spec {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    (s : IsoCopySnap C) (hrem : 1 ≤ s.remCap) {e : Fin C.cfg.m} (he : e ∈ C.U)
    (hnot : e ∉ s.proj.Φ ∪ s.proj.C) :
    ((isoChOf C (.live s)).orient e).1.1 = (isoStep C s e he hrem).u0 ∧
    ((isoChOf C (.live s)).orient e).2.1 = (isoStep C s e he hrem).v0 ∧
    (isoChOf C (.live s)).pickMiss s.χ ((isoChOf C (.live s)).orient e).1 =
      (isoStep C s e he hrem).cu0 ∧
    (isoChOf C (.live s)).pickMiss s.χ ((isoChOf C (.live s)).orient e).2 =
      (isoStep C s e he hrem).cv0 := by
  dsimp only [isoChOf]
  rw [dite_eq_left hrem]
  have hsp := (exists_matchingChoices_of_pairs C.hU_match (χ := s.χ)
    (fun e => if he : e ∈ C.U then (isoStep C s e he hrem).u0 else 0)
    (fun e => if he : e ∈ C.U then (isoStep C s e he hrem).v0 else 0)
    (fun e => if he : e ∈ C.U then (isoStep C s e he hrem).cu0 else 0)
    (fun e => if he : e ∈ C.U then (isoStep C s e he hrem).cv0 else 0)
    (fun e he hnot => by
      simp only [dite_eq_left he]
      exact (isoStep C s e he hrem).hvalid hnot)).choose_spec e he hnot
  simpa only [dite_eq_left he] using hsp

/-- Next concrete snapshot when `isoStep` fits within `s.remCap` (`whileCond` holds). -/
noncomputable def isoStepNext {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    (s : IsoCopySnap C) (e : Fin C.cfg.m) (he : e ∈ C.U) (hrem : 1 ≤ s.remCap)
    (hc : whileCond C.U C.cfg.Δ s.proj)
    (hfit : (whileStep C.G C.cfg.Δ (isoChOf C (.live s)) s.proj e).steps ≤ s.remCap) :
    IsoCopySnap C :=
  let res := isoStep C s e he hrem
  have hm := (res.hmatch (isoChOf C (.live s)) (isoChOf_spec C s hrem he)).1 hfit
  have hWInv' : WhileInv C.G C.cfg.Δ C.U C.χ_base C.α C.β
      ⟨res.χ', res.phiL'.toFinset, res.cL'.toFinset, C.α, C.β⟩ := by
    have hws := whileStep_preserves_inv (ch := isoChOf C (.live s)) C.hΔ_ge C.hΔ_max C.hU_match
      C.hα_in C.hβ_in C.hαβ s.hWInv hc he
    have heq : (⟨res.χ', res.phiL'.toFinset, res.cL'.toFinset, C.α, C.β⟩ : BipExtState (Fin C.cfg.m)) =
        (whileStep C.G C.cfg.Δ (isoChOf C (.live s)) s.proj e).state := by
      have hab := whileStep_preserves_alpha_beta' C.G C.cfg.Δ (isoChOf C (.live s)) s.proj e
      rcases hst : (whileStep C.G C.cfg.Δ (isoChOf C (.live s)) s.proj e).state with ⟨χ1, Φ1, C1, α1, β1⟩
      rw [hst] at hab hm
      dsimp only [IsoCopySnap.proj] at hab hm
      rw [hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, ← hab.1, ← hab.2]
    rw [heq]; exact hws.1
  { mem := res.st'.mem
    h_view := res.h_view'
    h_copy := res.h_copy'
    c_view := res.c_view'
    χ := res.χ'
    ns := res.ns'
    phiL := res.phiL'
    cL := res.cL'
    remCap := res.remCap'
    hmem_w := res.hmem_w'
    hbase_in := res.hbase_in'
    hview_ok := res.hview_ok'
    hcopy_ok := hm.1 ▸ res.hcopy_ok'
    hview_in := res.hview_in'
    hcopy_in := res.hcopy_in'
    hview_addr := res.hview_addr'
    hcopy_addr := res.hcopy_addr'
    hWInv := hWInv'
    hns_rem := res.hns_rem' }

/-- Deterministic transition function for the isolated copy machine. -/
noncomputable def isoNext {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred) :
    IsoState C → Fin C.cfg.m → IsoState C
  | .live s, e =>
    if h : e ∈ C.U ∧ 1 ≤ s.remCap ∧ whileCond C.U C.cfg.Δ s.proj ∧
        (whileStep C.G C.cfg.Δ (isoChOf C (.live s)) s.proj e).steps ≤ s.remCap then
      .live (isoStepNext C s e h.1 h.2.1 h.2.2.1 h.2.2.2)
    else
      .ghost (whileStep C.G C.cfg.Δ (isoChOf C (.live s)) s.proj e).state
  | .ghost st, e =>
    .ghost (whileStep C.G C.cfg.Δ (isoChOf C (.ghost st)) st e).state

theorem isoProj_isoNext {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    (st : IsoState C) (e : Fin C.cfg.m) :
    isoProj (isoNext C st e) = (whileStep C.G C.cfg.Δ (isoChOf C st) (isoProj st) e).state := by
  cases st with
  | ghost st => rfl
  | live s =>
    dsimp only [isoNext]
    split_ifs with h
    · dsimp only [isoProj, IsoCopySnap.proj, isoStepNext]
      have hm := ((isoStep C s e h.1 h.2.1).hmatch (isoChOf C (.live s))
        (isoChOf_spec C s h.2.1 h.1)).1 h.2.2.2
      have hab := whileStep_preserves_alpha_beta' C.G C.cfg.Δ (isoChOf C (.live s)) s.proj e
      rcases hst : (whileStep C.G C.cfg.Δ (isoChOf C (.live s)) s.proj e).state with ⟨χ1, Φ1, C1, α1, β1⟩
      rw [hst] at hab hm
      dsimp only [IsoCopySnap.proj] at hab hm
      change (⟨(isoStep C s e h.1 h.2.1).χ', (isoStep C s e h.1 h.2.1).phiL'.toFinset,
        (isoStep C s e h.1 h.2.1).cL'.toFinset, C.α, C.β⟩ : BipExtState (Fin C.cfg.m)) =
        (whileStep C.G C.cfg.Δ (isoChOf C (.live s)) s.proj e).state
      rw [hst, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hab.1, hab.2]
    · rfl

/-- Bijection between `Fin uList.length` and `U` given `uList.Nodup` and `uList.toFinset = U`. -/
noncomputable def uListEquiv {m : ℕ} {uList : List (Fin m)} {U : Finset (Fin m)}
    (hnd : uList.Nodup) (hfin : uList.toFinset = U) : Fin uList.length ≃ U := by
  let f : Fin uList.length → U := fun i =>
    ⟨uList[i.1]'i.2, by rw [← hfin]; exact List.mem_toFinset.mpr (List.getElem_mem i.2)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : uList[i.1]'i.2 = uList[j.1]'j.2 := congrArg Subtype.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  have hcard : Fintype.card (Fin uList.length) = Fintype.card U := by
    simp only [Fintype.card_fin, Fintype.card_coe, ← hfin, List.toFinset_card_of_nodup hnd]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

theorem uListEquiv_apply_val {m : ℕ} {uList : List (Fin m)} {U : Finset (Fin m)}
    (hnd : uList.Nodup) (hfin : uList.toFinset = U) (i : Fin uList.length) :
    (uListEquiv hnd hfin i).1 = uList[i.1]'i.2 :=
  rfl

/-- Bad index-sequence set for copy `C` starting from `s₀` (with `s₀.proj = initState χ_base α β`):
sequences whose isolated **while** run exceeds `parBudget cfg.m cfg.Δ` steps. -/
noncomputable def isoBadIdxSet {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    {uList : List (Fin C.cfg.m)} (hnd : uList.Nodup) (hfin : uList.toFinset = C.U)
    (s₀ : IsoCopySnap C) :
    Finset (Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length) :=
  let t := parBudget C.cfg.m C.cfg.Δ + 1
  let eU := uListEquiv hnd hfin
  let failU : Finset (Fin t → C.U) :=
    (Finset.univ : Finset (Fin t → C.U)).filter fun seq =>
      parBudget C.cfg.m C.cfg.Δ <
        (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C) t
          (.live s₀) (fun i => (seq i).1)).2.1
  failU.map (Equiv.arrowCongr (Equiv.refl (Fin t)) eU).symm.toEmbedding

/-- Half-Markov bound (`≤ 1/2` bad fraction) and termination guarantee for `isoBadIdxSet`. -/
theorem isoBadIdxSet_spec {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    {uList : List (Fin C.cfg.m)} (hnd : uList.Nodup) (hfin : uList.toFinset = C.U)
    {s₀ : IsoCopySnap C} (hs₀ : s₀.proj = initState C.χ_base C.α C.β) :
    2 * (isoBadIdxSet C hnd hfin s₀).card ≤ uList.length ^ (parBudget C.cfg.m C.cfg.Δ + 1) ∧
    ∀ seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length,
      seqIdx ∉ isoBadIdxSet C hnd hfin s₀ →
      let out := whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
        (parBudget C.cfg.m C.cfg.Δ + 1) (.live s₀) (fun i => uList[(seqIdx i).1]'(seqIdx i).2)
      out.2.1 ≤ parBudget C.cfg.m C.cfg.Δ ∧ out.2.2 = true := by
  have hed : C.G.edges.card = C.cfg.m := by
    rw [C.h_edges, Finset.card_univ, Fintype.card_fin]
  have hB_eq : singleWhileBudget C.G.edges.card C.cfg.Δ = parBudget C.cfg.m C.cfg.Δ := by
    rw [hed]; rfl
  have hT_eq : singleWhileHorizon C.G.edges.card C.cfg.Δ = parBudget C.cfg.m C.cfg.Δ + 1 := by
    unfold singleWhileHorizon; rw [hB_eq]
  have hmk := singleRunGen_markov_half (S := IsoState C) (G := C.G) (Δ := C.cfg.Δ) (U := C.U)
    (χ₀ := C.χ_base) (α := C.α) (β := C.β) (proj := isoProj) (chOf := isoChOf C)
    (nextS := isoNext C) (isoProj_isoNext C) C.hΔ_ge C.hΔ_max (hed.symm ▸ C.hΔ_le_m)
    C.hU_match C.hU_pos C.hχ_part C.hU_uncol C.hlc (s₀ := .live s₀) hs₀
  dsimp only at hmk
  rw [hB_eq, hT_eq] at hmk
  have hlenU : uList.length = C.U.card := by
    rw [← hfin, List.toFinset_card_of_nodup hnd]
  refine ⟨?_, ?_⟩
  · unfold isoBadIdxSet
    rw [Finset.card_map, hlenU]
    exact hmk.1
  · intro seqIdx hnot
    let eU := uListEquiv hnd hfin
    let seqU : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → C.U := fun i => eU (seqIdx i)
    have hnotU : ¬ (parBudget C.cfg.m C.cfg.Δ <
        (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
          (parBudget C.cfg.m C.cfg.Δ + 1) (.live s₀) (fun i => (seqU i).1)).2.1) := by
      intro hgt
      apply hnot
      unfold isoBadIdxSet
      rw [Finset.mem_map]
      refine ⟨seqU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      funext i
      simp [seqU, eU, Equiv.arrowCongr]
    have hle : (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
        (parBudget C.cfg.m C.cfg.Δ + 1) (.live s₀) (fun i => (seqU i).1)).2.1 ≤
        parBudget C.cfg.m C.cfg.Δ := by omega
    have hterm := hmk.2 seqU hle
    exact ⟨hle, hterm⟩

/-! ### 4. One-step unfolding of `whileRunGen` and `CopyTracksIso` -/

/-- Suffix of a draw sequence `seq : Fin t → α` starting at offset `d ≤ t`. -/
def tailSeq {α : Type*} {t : ℕ} (seq : Fin t → α) (d : ℕ) (hd : d ≤ t) : Fin (t - d) → α :=
  fun i => seq ⟨d + i.1, by omega⟩

private theorem whileRunGen_zero_term {V E S : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (U : Finset E)
    (proj : S → BipExtState E) (chOf : S → BipExtChoices G Δ) (nextS : S → E → S)
    (n : ℕ) (hn : n = 0) (s : S) (f : Fin n → E) :
    (whileRunGen G Δ U proj chOf nextS n s f).2.2 = decide (¬ whileCond U Δ (proj s)) := by
  subst hn; rfl

private theorem whileRunGen_succ_eq {V E S : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (U : Finset E)
    (proj : S → BipExtState E) (chOf : S → BipExtChoices G Δ) (nextS : S → E → S)
    {n m : ℕ} (hn : n = m + 1) (s : S) (f : Fin n → E) (e0 : E) (g : Fin m → E)
    (hc : whileCond U Δ (proj s))
    (hf0 : f ⟨0, by omega⟩ = e0)
    (hfg : ∀ i : Fin m, f ⟨i.1 + 1, by omega⟩ = g i) :
    whileRunGen G Δ U proj chOf nextS n s f =
      let res := whileStep G Δ (chOf s) (proj s) e0
      let tail := whileRunGen G Δ U proj chOf nextS m (nextS s e0) g
      (tail.1, res.steps + tail.2.1, tail.2.2) := by
  subst hn
  simp only [whileRunGen, hc, ↓reduceIte]
  have h0 : f 0 = e0 := hf0
  have hs : (fun i : Fin m => f i.succ) = g := funext fun i => hfg i
  rw [h0, hs]

theorem remRunOk_step {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    {seq : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin C.cfg.m}
    (hseqU : ∀ i, seq i ∈ C.U)
    {d : ℕ} (hd : d ≤ parBudget C.cfg.m C.cfg.Δ + 1) {snap : IsoCopySnap C}
    (hsteps : (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
      (parBudget C.cfg.m C.cfg.Δ + 1 - d) (.live snap) (tailSeq seq d hd)).2.1 ≤ snap.remCap)
    (hterm : (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
      (parBudget C.cfg.m C.cfg.Δ + 1 - d) (.live snap) (tailSeq seq d hd)).2.2 = true)
    (hc : whileCond C.U C.cfg.Δ snap.proj) :
    ∃ (hd_lt : d < parBudget C.cfg.m C.cfg.Δ + 1) (hrem1 : 1 ≤ snap.remCap)
      (hfit : (whileStep C.G C.cfg.Δ (isoChOf C (.live snap)) snap.proj (seq ⟨d, hd_lt⟩)).steps ≤
        snap.remCap),
      let snap' := isoStepNext C snap (seq ⟨d, hd_lt⟩) (hseqU ⟨d, hd_lt⟩) hrem1 hc hfit
      (isoStep C snap (seq ⟨d, hd_lt⟩) (hseqU ⟨d, hd_lt⟩) hrem1).o = .returned 0 ∧
      (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
        (parBudget C.cfg.m C.cfg.Δ + 1 - (d + 1)) (.live snap')
        (tailSeq seq (d + 1) (by omega))).2.1 ≤ snap'.remCap ∧
      (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
        (parBudget C.cfg.m C.cfg.Δ + 1 - (d + 1)) (.live snap')
        (tailSeq seq (d + 1) (by omega))).2.2 = true ∧
      (whileCond C.U C.cfg.Δ snap'.proj → 1 ≤ snap'.remCap) := by
  have hd_lt : d < parBudget C.cfg.m C.cfg.Δ + 1 := by
    by_contra hge
    have h0 := whileRunGen_zero_term C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
      (parBudget C.cfg.m C.cfg.Δ + 1 - d) (by omega) (.live snap) (tailSeq seq d hd)
    rw [hterm] at h0
    exact of_decide_eq_true h0.symm hc
  have hgen_eq := whileRunGen_succ_eq C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
    (n := parBudget C.cfg.m C.cfg.Δ + 1 - d) (m := parBudget C.cfg.m C.cfg.Δ + 1 - (d + 1))
    (by omega) (.live snap) (tailSeq seq d hd) (seq ⟨d, hd_lt⟩)
    (tailSeq seq (d + 1) (by omega)) hc
    (by simp [tailSeq]) (fun i => by simp [tailSeq]; congr 1; exact Fin.ext (by simp; omega))
  rw [hgen_eq] at hsteps hterm
  dsimp only [isoProj] at hsteps hterm
  have hpos : 1 ≤ (whileStep C.G C.cfg.Δ (isoChOf C (.live snap)) snap.proj (seq ⟨d, hd_lt⟩)).steps :=
    whileStep_steps_pos C.G C.cfg.Δ (isoChOf C (.live snap)) snap.proj (seq ⟨d, hd_lt⟩)
  have hfit : (whileStep C.G C.cfg.Δ (isoChOf C (.live snap)) snap.proj (seq ⟨d, hd_lt⟩)).steps ≤
      snap.remCap := by omega
  have hrem1 : 1 ≤ snap.remCap := by omega
  let snap' := isoStepNext C snap (seq ⟨d, hd_lt⟩) (hseqU ⟨d, hd_lt⟩) hrem1 hc hfit
  have hnext_eq : isoNext C (.live snap) (seq ⟨d, hd_lt⟩) = .live snap' := by
    dsimp only [isoNext]
    rw [dite_eq_left ⟨hseqU ⟨d, hd_lt⟩, hrem1, hc, hfit⟩]
  rw [hnext_eq] at hsteps hterm
  have hm := ((isoStep C snap (seq ⟨d, hd_lt⟩) (hseqU ⟨d, hd_lt⟩) hrem1).hmatch
    (isoChOf C (.live snap)) (isoChOf_spec C snap hrem1 (hseqU ⟨d, hd_lt⟩))).1 hfit
  have ho_ret : (isoStep C snap (seq ⟨d, hd_lt⟩) (hseqU ⟨d, hd_lt⟩) hrem1).o = .returned 0 := by
    have hval0 : (isoStep C snap (seq ⟨d, hd_lt⟩) (hseqU ⟨d, hd_lt⟩) hrem1).o.value = 0 := hm.1
    cases ho : (isoStep C snap (seq ⟨d, hd_lt⟩) (hseqU ⟨d, hd_lt⟩) hrem1).o with
    | normal =>
      exfalso
      have hfoot := (isoStep C snap (seq ⟨d, hd_lt⟩) (hseqU ⟨d, hd_lt⟩) hrem1).hfoot
      rw [ho] at hfoot
      have hrun := hfoot.toRuns
      have hret_only : ∀ {st1 o1 st2 k1},
          Runs w p (fun _ => false)
            (alg1WhileStep C.P.fGetEnds C.P.fMiss C.P.fDirect C.P.fPaths) st1 o1 st2 k1 →
          o1 ≠ .normal := by
        intro st1 o1 st2 k1 hr
        unfold alg1WhileStep at hr
        obtain ⟨_, _, _, hr1, _⟩ := runs_seq_assign hr
        obtain ⟨_, _, _, hr2, _⟩ := runs_seq_assign hr1
        obtain ⟨vc, _, _, hbr, _⟩ := runs_cond_iff.mp hr2
        by_cases hvc : vc = 0
        · simp only [hvc, ↓reduceIte] at hbr
          obtain ⟨_, _, _, h1, _⟩ := runs_seq_assign hbr
          obtain ⟨_, _, _, h2, _⟩ := runs_seq_assign h1
          obtain ⟨_, _, _, _, _, _, _, _, _, h3, _⟩ := runs_seq_call h2
          obtain ⟨_, _, _, h4, _⟩ := runs_seq_assign h3
          obtain ⟨_, _, _, h5, _⟩ := runs_seq_assign h4
          obtain ⟨_, _, _, _, _, h6, _⟩ := runs_seq_store h5
          obtain ⟨_, _, _, _, _, h7, _⟩ := runs_seq_store h6
          obtain ⟨_, _, _, _, _, _, _, _, _, h8, _⟩ := runs_seq_call h7
          obtain ⟨_, _, _, _, _, _, _, _, _, h9, _⟩ := runs_seq_call h8
          obtain ⟨vc2, _, _, hbr2, _⟩ := runs_cond_iff.mp h9
          by_cases hvc2 : vc2 = 0
          · simp only [hvc2, ↓reduceIte] at hbr2
            obtain ⟨vc3, _, _, hbr3, _⟩ := runs_cond_iff.mp hbr2
            by_cases hvc3 : vc3 = 0
            · simp only [hvc3, ↓reduceIte] at hbr3
              obtain ⟨vc4, _, _, hbr4, _⟩ := runs_cond_iff.mp hbr3
              by_cases hvc4 : vc4 = 0
              · simp only [hvc4, ↓reduceIte] at hbr4
                obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := runs_seq_call hbr4
                obtain ⟨_, _, rfl, _, _⟩ := runs_ret_iff.mp h10; simp
              · simp only [hvc4, ↓reduceIte] at hbr4
                obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := runs_seq_call hbr4
                obtain ⟨_, _, rfl, _, _⟩ := runs_ret_iff.mp h10; simp
            · simp only [hvc3, ↓reduceIte] at hbr3
              obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := runs_seq_call hbr3
              obtain ⟨_, _, rfl, _, _⟩ := runs_ret_iff.mp h10; simp
          · simp only [hvc2, ↓reduceIte] at hbr2
            obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := runs_seq_call hbr2
            obtain ⟨_, _, rfl, _, _⟩ := runs_ret_iff.mp h10; simp
        · simp only [hvc, ↓reduceIte] at hbr
          obtain ⟨_, _, _, h1, _⟩ := runs_seq_assign hbr
          obtain ⟨_, _, _, _, _, h2, _⟩ := runs_seq_store h1
          obtain ⟨_, _, rfl, _, _⟩ := runs_ret_iff.mp h2; simp
      exact hret_only hrun rfl
    | returned v =>
      rw [ho] at hval0; dsimp only [Outcome.value] at hval0; rw [hval0]
  have hrem_eq : snap'.remCap = snap.remCap -
      (whileStep C.G C.cfg.Δ (isoChOf C (.live snap)) snap.proj (seq ⟨d, hd_lt⟩)).steps := hm.2.1
  have hsteps' : (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
      (parBudget C.cfg.m C.cfg.Δ + 1 - (d + 1)) (.live snap')
      (tailSeq seq (d + 1) (by omega))).2.1 ≤ snap'.remCap := by
    rw [hrem_eq]; omega
  refine ⟨hd_lt, hrem1, hfit, ho_ret, hsteps', hterm, fun hc' => ?_⟩
  by_cases hsub0 : parBudget C.cfg.m C.cfg.Δ + 1 - (d + 1) = 0
  · exfalso
    have h0 := whileRunGen_zero_term C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
      (parBudget C.cfg.m C.cfg.Δ + 1 - (d + 1)) hsub0 (.live snap') (tailSeq seq (d + 1) (by omega))
    rw [hterm] at h0
    exact of_decide_eq_true h0.symm hc'
  · have hd1_lt : d + 1 < parBudget C.cfg.m C.cfg.Δ + 1 := by omega
    have hgen' := whileRunGen_succ_eq C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
      (n := parBudget C.cfg.m C.cfg.Δ + 1 - (d + 1))
      (m := parBudget C.cfg.m C.cfg.Δ + 1 - (d + 2)) (by omega)
      (.live snap') (tailSeq seq (d + 1) (by omega)) (seq ⟨d + 1, hd1_lt⟩)
      (tailSeq seq (d + 2) (by omega)) hc'
      (by simp [tailSeq]) (fun i => by simp [tailSeq]; congr 1; exact Fin.ext (by simp; omega))
    rw [hgen'] at hsteps'
    dsimp only [isoProj] at hsteps'
    have := whileStep_steps_pos C.G C.cfg.Δ (isoChOf C (.live snap')) snap'.proj (seq ⟨d + 1, hd1_lt⟩)
    change 1 ≤ snap'.remCap
    omega

/-- Lockstep invariant for a good copy `j` whose tape slice extracts `seqIdx ∉ isoBadIdxSet`:
copy `j` never enters `.failedPhase`, and while in `.whilePhase`, its tape cursor and private
memory (`copyRO`) exactly match an isolated `IsoCopySnap` with a terminating remaining run. -/
def CopyTracksIso {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    {b : ℕ} {uList : List (Fin C.cfg.m)} {xs : List ℕ}
    (hxs : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1)))
    (hlt : ∀ x ∈ xs, x < 2 ^ b) (j : Fin (parCopies C.cfg.n))
    (seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length)
    (htI : parBudget C.cfg.m C.cfg.Δ + 1 ≤
      (acceptedIndices uList.length (tapeSlice xs hxs hlt j)).card)
    (mem : ℕ → ℕ) (S : CopySlotState C.G C.cfg.Δ C.α C.β) : Prop :=
  S.phase ≠ .failedPhase ∧
  (S.phase = .whilePhase →
    ∃ (d : ℕ) (hd : d ≤ parBudget C.cfg.m C.cfg.Δ + 1) (snap : IsoCopySnap C),
      S.drawPos = tapePosAt xs hxs hlt j htI d ∧
      (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
        (parBudget C.cfg.m C.cfg.Δ + 1 - d) (.live snap)
        (tailSeq (fun i => uList[(seqIdx i).1]'(seqIdx i).2) d hd)).2.1 ≤ snap.remCap ∧
      (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
        (parBudget C.cfg.m C.cfg.Δ + 1 - d) (.live snap)
        (tailSeq (fun i => uList[(seqIdx i).1]'(seqIdx i).2) d hd)).2.2 = true ∧
      ∀ a, copyRO C.h_base C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) a →
        mem a = snap.mem a)

theorem CopyTracksIso.of_mem_agree {w : ℕ} {p : Program} {stepCred : ℕ} {C : IsoCopyCtx w p stepCred}
    {b : ℕ} {uList : List (Fin C.cfg.m)} {xs : List ℕ}
    {hxs : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1))}
    {hlt : ∀ x ∈ xs, x < 2 ^ b} {j : Fin (parCopies C.cfg.n)}
    {seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length}
    {htI : parBudget C.cfg.m C.cfg.Δ + 1 ≤
      (acceptedIndices uList.length (tapeSlice xs hxs hlt j)).card}
    {mem mem' : ℕ → ℕ} {S : CopySlotState C.G C.cfg.Δ C.α C.β}
    (htr : CopyTracksIso C hxs hlt j seqIdx htI mem S)
    (hag : ∀ a, copyRO C.h_base C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) a →
      mem' a = mem a) :
    CopyTracksIso C hxs hlt j seqIdx htI mem' S :=
  ⟨htr.1, fun hph => by
    obtain ⟨d, hd, snap, hpos, hst, htm, hmem⟩ := htr.2 hph
    exact ⟨d, hd, snap, hpos, hst, htm, fun a ha => (hag a ha).trans (hmem a ha)⟩⟩

private theorem mem_free_zero {a len : ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hf : Assn.free a len h c) (hin : h.In mem) {x : ℕ} (hx : a ≤ x ∧ x < a + len) :
    mem x = 0 := by
  induction len generalizing a h c with
  | zero => omega
  | succ k ih =>
    simp only [Assn.free, List.replicate_succ, Assn.list_cons] at hf
    obtain ⟨h1, h2, _, _, hd, rfl, _, ⟨rfl, _⟩, h2'⟩ := hf
    obtain ⟨hin1, hin2⟩ := (Heap.in_union hd).mp hin
    by_cases hxa : x = a
    · subst hxa; exact hin1 x 0 (by simp [Heap.single])
    · exact ih h2' hin2 (by omega)

theorem CopyTracksIso.init {w : ℕ} {p : Program} {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    {b : ℕ} {uList : List (Fin C.cfg.m)} {xs : List ℕ}
    (hxs : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1)))
    (hlt : ∀ x ∈ xs, x < 2 ^ b) (j : Fin (parCopies C.cfg.n))
    (seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length)
    (htI : parBudget C.cfg.m C.cfg.Δ + 1 ≤
      (acceptedIndices uList.length (tapeSlice xs hxs hlt j)).card)
    {h_view_0 h_copy_0 h_for_0 : Heap} {c_view_0 c_for_0 : ℤ}
    (hview_ok : bipView C.vh
      (BipViewCfg.sequential C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ))
      C.G C.χ_base C.χ_base C.missL0 0 h_view_0 c_view_0)
    (hcopy_ok : alg1CopyMem C.cb (copyBlockCfg C.cb C.cfg.n C.cfg.m C.cfg.Δ)
      C.G [] [] (parBudget C.cfg.m C.cfg.Δ) 0 h_copy_0 0)
    (hfor_ok : copySlotForMem (G := C.G) (Δ := C.cfg.Δ) (α := C.α) (β := C.β)
      (copyBlockVNode C.cb C.cfg.n C.cfg.m C.cfg.Δ)
      (copyBlockForScr C.cb C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m none h_for_0 c_for_0)
    (hview_addr : h_view_0.AddrOk w) (hcopy_addr : h_copy_0.AddrOk w)
    (hbase_vals : ∀ a v, C.h_base a = some v → v < 2 ^ w)
    (hview_vals : ∀ a v, h_view_0 a = some v → v < 2 ^ w)
    (hcopy_vals : ∀ a v, h_copy_0 a = some v → v < 2 ^ w)
    (hgood_st : (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
      (parBudget C.cfg.m C.cfg.Δ + 1)
      (.live (IsoCopySnap.init C hview_ok hcopy_ok hview_addr hcopy_addr
        hbase_vals hview_vals hcopy_vals))
      (fun i => uList[(seqIdx i).1]'(seqIdx i).2)).2.1 ≤ parBudget C.cfg.m C.cfg.Δ)
    (hgood_tm : (whileRunGen C.G C.cfg.Δ C.U isoProj (isoChOf C) (isoNext C)
      (parBudget C.cfg.m C.cfg.Δ + 1)
      (.live (IsoCopySnap.init C hview_ok hcopy_ok hview_addr hcopy_addr
        hbase_vals hview_vals hcopy_vals))
      (fun i => uList[(seqIdx i).1]'(seqIdx i).2)).2.2 = true)
    {mem : ℕ → ℕ}
    (hbase_in : C.h_base.In mem) (hview_in : h_view_0.In mem)
    (hcopy_in : h_copy_0.In mem) (hfor_in : h_for_0.In mem) :
    CopyTracksIso C hxs hlt j seqIdx htI mem (CopySlotState.init C.G C.cfg.Δ C.α C.β j.1) := by
  let s₀ := IsoCopySnap.init C hview_ok hcopy_ok hview_addr hcopy_addr
    hbase_vals hview_vals hcopy_vals
  have htail0 : tailSeq (fun i => uList[(seqIdx i).1]'(seqIdx i).2) 0 (Nat.zero_le _) =
      fun i => uList[(seqIdx i).1]'(seqIdx i).2 := by
    funext i; simp [tailSeq]
  refine ⟨by simp [CopySlotState.init], fun _ => ?_⟩
  refine ⟨0, Nat.zero_le _, s₀, ?_, ?_, ?_, ?_⟩
  · simp [CopySlotState.init, tapePosAt_zero, parMaxDraws, parHorizon, singleWhileHorizon, parBudget]
  · exact htail0.symm ▸ hgood_st
  · exact htail0.symm ▸ hgood_tm
  · intro a ha
    rcases ha with hb | (hc | hv)
    · cases hba : C.h_base a with
      | none => exact absurd hba hb
      | some v => rw [hbase_in a v hba, s₀.hbase_in a v hba]
    · by_cases hlt_vn : a < copyBlockVNode C.cb C.cfg.n C.cfg.m C.cfg.Δ
      · have hne : h_copy_0 a ≠ none := (alg1CopyMem_dom hcopy_ok a).mpr ⟨hc.1, hlt_vn⟩
        cases hca : h_copy_0 a with
        | none => exact absurd hca hne
        | some v =>
          have h1 : s₀.mem a = v := s₀.hcopy_in a v (by simpa [s₀, IsoCopySnap.init] using hca)
          rw [hcopy_in a v hca, h1]
      · have hb_none : C.h_base a = none := C.hdisj_base a (Or.inl hc)
        have hv_none : h_view_0 a = none := by
          by_contra hne
          exact C.hdisj_vc a ((bipView_dom hview_ok a).mp hne) hc
        have hc_none : h_copy_0 a = none := by
          by_contra hne
          have hr := (alg1CopyMem_dom hcopy_ok a).mp hne
          omega
        have hs0_zero : s₀.mem a = 0 := by
          dsimp only [s₀, IsoCopySnap.init]
          simp [Heap.union, hb_none, hv_none, hc_none]
        obtain ⟨hf1, hf2, _, _, hd_f, rfl, _, hf1', hf2'⟩ := hfor_ok
        obtain ⟨hinf1, hinf2⟩ := (Heap.in_union hd_f).mp hfor_in
        have hmem_zero : mem a = 0 := by
          by_cases ha_vn : a < copyBlockVNode C.cb C.cfg.n C.cfg.m C.cfg.Δ + C.cfg.n
          · exact mem_free_zero hf1' hinf1 ⟨by omega, ha_vn⟩
          · refine mem_free_zero hf2' hinf2 ?_
            unfold copyBlockForScr copyBlockVNode copyBlockStride alg1ForScratchSize at *
            dsimp only at *
            omega
        rw [hmem_zero, hs0_zero]
    · have hne : h_view_0 a ≠ none := (bipView_dom hview_ok a).mpr hv
      cases hva : h_view_0 a with
      | none => exact absurd hva hne
      | some v =>
        have h1 : s₀.mem a = v := s₀.hview_in a v (by simpa [s₀, IsoCopySnap.init] using hva)
        rw [hview_in a v hva, h1]

theorem CopyTracksIso.tick_lt_maxTick {w : ℕ} {p : Program} {stepCred : ℕ}
    {C : IsoCopyCtx w p stepCred} {b : ℕ} {uList : List (Fin C.cfg.m)} {xs : List ℕ}
    {hxs : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1))}
    {hlt : ∀ x ∈ xs, x < 2 ^ b} {j : Fin (parCopies C.cfg.n)}
    {seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length}
    {htI : parBudget C.cfg.m C.cfg.Δ + 1 ≤
      (acceptedIndices uList.length (tapeSlice xs hxs hlt j)).card}
    {baseABL : List ℕ} {tick ns : ℕ} {mem : ℕ → ℕ}
    {S : CopySlotState C.G C.cfg.Δ C.α C.β} {χ : Fin C.cfg.m → Option ℕ}
    (hInv : CopySlotInv C.G C.U C.χ_base baseABL j.1 tick S χ ns)
    (htr : CopyTracksIso C hxs hlt j seqIdx htI mem S) :
    tick < parMaxTick C.cfg.m C.cfg.Δ := by
  have hph := hInv.phase_inv
  have hpc := hInv.pc_rem_le
  unfold parMaxTick
  cases hS : S.phase <;> rw [hS] at hph
  · rcases hph with ⟨_, _, _, hle, hclk, _, _, _⟩; omega
  · rcases hph with ⟨_, _, hle, hclk, _, _, _⟩; omega
  · rcases hph with ⟨L, _, _, hle, hclk, _, hkPhi, hkAB, _, _, _, _, hf⟩; omega
  · exact absurd hS htr.1

/-! ### 5. Exact memory effect of `lemma32WhileFinish` and preservation of `CopyTracksIso` -/

private theorem eval_eq_zero_one_zero {w : ℕ} {st : State} {r : ℕ}
    (hr : st.regs r = 0) {v : ℕ}
    (he : (Expr.bin .eq (.reg r) (.const 1)).eval w st = some v) : v = 0 := by
  simp only [Expr.eval, hr] at he
  split_ifs at he
  simp only [BinOp.eval, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, Nat.two_pow_pos] at he
  cases he; rfl

private theorem eval_eq_const_iff {w : ℕ} {st : State} {r c v : ℕ}
    (he : (Expr.bin .eq (.reg r) (.const c)).eval w st = some v) :
    v ≠ 0 ↔ st.regs r = c := by
  simp only [Expr.eval] at he
  split_ifs at he
  simp only [BinOp.eval] at he
  by_cases h : st.regs r = c
  · simp only [h, ↓reduceIte] at he
    split_ifs at he
    cases he; simp [h]
  · simp only [h, ↓reduceIte, Nat.two_pow_pos] at he
    cases he; simp [h]

private theorem eval_eq_reg_iff {w : ℕ} {st : State} {r1 r2 v : ℕ}
    (he : (Expr.bin .eq (.reg r1) (.reg r2)).eval w st = some v) :
    v ≠ 0 ↔ st.regs r1 = st.regs r2 := by
  simp only [Expr.eval, BinOp.eval] at he
  by_cases h : st.regs r1 = st.regs r2
  · simp only [h, ↓reduceIte] at he
    split_ifs at he
    cases he; simp [h]
  · simp only [h, ↓reduceIte, Nat.two_pow_pos] at he
    cases he; simp [h]

private theorem eval_bin_some {w : ℕ} {st : State} {op : BinOp} {a b : Expr} {v : ℕ}
    (he : (Expr.bin op a b).eval w st = some v) :
    ∃ x y, a.eval w st = some x ∧ b.eval w st = some y ∧ op.eval x y = v ∧ v < 2 ^ w := by
  simp only [Expr.eval] at he
  cases ha : a.eval w st with
  | none => simp [ha] at he
  | some x =>
    cases hb : b.eval w st with
    | none => simp [ha, hb] at he
    | some y =>
      simp only [ha, hb] at he
      split_ifs at he with hlt
      cases he
      exact ⟨x, y, rfl, rfl, rfl, hlt⟩

private theorem eval_const_some {w : ℕ} {st : State} {c v : ℕ}
    (he : (Expr.const c).eval w st = some v) : v = c := by
  simp only [Expr.eval] at he
  split_ifs at he
  cases he; rfl

private theorem eval_whileCond_expr_iff {w : ℕ} {st : State} {v : ℕ}
    (he : (Expr.bin .lt (.bin .mul (.bin .mul (.const 10) (.reg 6))
        (.bin .add (.reg 8) (.reg 9))) (.reg 7)).eval w st = some v) :
    v ≠ 0 ↔ 10 * st.regs 6 * (st.regs 8 + st.regs 9) < st.regs 7 := by
  obtain ⟨lhs, rhs, hlhs, hrhs, hlt, _⟩ := eval_bin_some he
  cases hrhs
  obtain ⟨l1, l2, hl1, hl2, hmul1, _⟩ := eval_bin_some hlhs
  obtain ⟨c10, r6, hc10, hr6, hmul0, _⟩ := eval_bin_some hl1
  obtain ⟨r8, r9, hr8, hr9, hadd, _⟩ := eval_bin_some hl2
  have hc10' := eval_const_some hc10
  cases hr6; cases hr8; cases hr9
  subst hc10'
  simp only [BinOp.eval] at hmul0 hadd hmul1 hlt
  subst hmul0 hadd hmul1 hlt
  split_ifs with h <;> simp [h]

private theorem eval_add_mul_const_reg {w : ℕ} {st : State} {r1 r2 c v : ℕ}
    (he : (Expr.bin .add (.reg r1) (.bin .mul (.const c) (.reg r2))).eval w st = some v) :
    v = st.regs r1 + c * st.regs r2 := by
  obtain ⟨x, y, hx, hy, hadd, _⟩ := eval_bin_some he
  obtain ⟨xc, xr, hxc, hxr, hmul, _⟩ := eval_bin_some hy
  have hxc' := eval_const_some hxc
  cases hx; cases hxr; subst hxc'
  simp only [BinOp.eval] at hmul hadd
  omega

private theorem eval_add_mul_reg_reg {w : ℕ} {st : State} {r1 r2 r3 v : ℕ}
    (he : (Expr.bin .add (.reg r1) (.bin .mul (.reg r2) (.reg r3))).eval w st = some v) :
    v = st.regs r1 + st.regs r2 * st.regs r3 := by
  obtain ⟨x, y, hx, hy, hadd, _⟩ := eval_bin_some he
  obtain ⟨x2, x3, hx2, hx3, hmul, _⟩ := eval_bin_some hy
  cases hx; cases hx2; cases hx3
  simp only [BinOp.eval] at hmul hadd
  omega

/-- When `trunc = 0`, `lemma32WhileFinish` only writes to `ctrl` and `ctrl + 1`, leaving all other
addresses unchanged, and sets `mem[ctrl]` to `0` (stay in `.whilePhase`), `1` (enter `.forSetupPhase`),
or `3` (enter `.failedPhase` iff `remAfter = 0`). -/
theorem lemma32WhileFinish_exact {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {hdr ctrl cb tick remBefore Δ lenU lenPhi lenC remAfter : ℕ}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hhdr7 : mem (hdr + 7) = Δ) (hhdr11 : mem (hdr + 11) = lenU)
    (hcb7 : mem (cb + 7) = lenPhi) (hcb8 : mem (cb + 8) = lenC) (hcb9 : mem (cb + 9) = remAfter)
    (hctrl0 : mem ctrl = 0)
    (hrun : Runs w p ω lemma32WhileFinish
      (startState [hdr, ctrl, cb, tick, remBefore, 0] mem pos) o st' k) :
    (∀ a, a ≠ ctrl → a ≠ ctrl + 1 → st'.mem a = mem a) ∧
    st'.mem ctrl =
      if 10 * Δ * (lenPhi + lenC) < lenU then (if remAfter = 0 then 3 else 0) else 1 := by
  unfold lemma32WhileFinish at hrun
  let st0 := startState [hdr, ctrl, cb, tick, remBefore, 0] mem pos
  obtain ⟨vc0, _, hevc0, hbr0, rfl⟩ := runs_cond_iff.mp hrun
  have hvc0 : vc0 = 0 := eval_eq_zero_one_zero (by simp [startState]) hevc0
  simp only [hvc0, ↓reduceIte] at hbr0
  obtain ⟨vΔ, _, hevΔ, h1, rfl⟩ := runs_seq_assign hbr0
  have hvΔ : vΔ = Δ := by
    have := eval_load_reg_const hevΔ; simpa [st0, startState, hhdr7] using this
  subst vΔ
  let st1 := { st0 with regs := Function.update st0.regs 6 Δ }
  obtain ⟨vU, _, hevU, h2, rfl⟩ := runs_seq_assign h1
  have hvU : vU = lenU := by
    have := eval_load_reg_const hevU; simpa [st1, st0, startState, hhdr11] using this
  subst vU
  let st2 := { st1 with regs := Function.update st1.regs 7 lenU }
  obtain ⟨vP, _, hevP, h3, rfl⟩ := runs_seq_assign h2
  have hvP : vP = lenPhi := by
    have := eval_load_reg_const hevP; simpa [st2, st1, st0, startState, hcb7] using this
  subst vP
  let st3 := { st2 with regs := Function.update st2.regs 8 lenPhi }
  obtain ⟨vC, _, hevC, h4, rfl⟩ := runs_seq_assign h3
  have hvC : vC = lenC := by
    have := eval_load_reg_const hevC; simpa [st3, st2, st1, st0, startState, hcb8] using this
  subst vC
  let st4 := { st3 with regs := Function.update st3.regs 9 lenC }
  obtain ⟨vR, _, hevR, h5, rfl⟩ := runs_seq_assign h4
  have hvR : vR = remAfter := by
    have := eval_load_reg_const hevR; simpa [st4, st3, st2, st1, st0, startState, hcb9] using this
  subst vR
  let st5 := { st4 with regs := Function.update st4.regs 10 remAfter }
  obtain ⟨xa, va, _, hxa, _, h6, rfl⟩ := runs_seq_store h5
  have hxa_eq : xa = ctrl + 1 := by
    have := eval_add_reg_const hxa
    simpa [st5, st4, st3, st2, st1, st0, startState] using this
  subst xa
  let st6 := { st5 with mem := Function.update mem (ctrl + 1) va }
  obtain ⟨vc1, _, hevc1, hbr1, rfl⟩ := runs_cond_iff.mp h6
  have hvc1_iff : vc1 ≠ 0 ↔ 10 * Δ * (lenPhi + lenC) < lenU := by
    simpa [st6, st5, st4, st3, st2, st1, st0, startState] using eval_whileCond_expr_iff hevc1
  by_cases hlt_u : 10 * Δ * (lenPhi + lenC) < lenU
  · have hvc1_ne : vc1 ≠ 0 := hvc1_iff.mpr hlt_u
    simp only [hvc1_ne, ↓reduceIte] at hbr1
    obtain ⟨vc2, _, hevc2, hbr2, rfl⟩ := runs_cond_iff.mp hbr1
    have hvc2_iff : vc2 ≠ 0 ↔ remAfter = 0 := by
      simpa [st6, st5, st4, st3, st2, st1, st0, startState] using eval_eq_const_iff hevc2
    by_cases hr0 : remAfter = 0
    · have hvc2_ne : vc2 ≠ 0 := hvc2_iff.mpr hr0
      simp only [hvc2_ne, ↓reduceIte] at hbr2
      obtain ⟨xb, vb, _, hxb, hvb, h7, rfl⟩ := runs_seq_store hbr2
      have hxb_eq : xb = ctrl := by
        simp [Expr.eval, startState] at hxb; exact hxb.symm
      have hvb_eq : vb = 3 := by
        simp [Expr.eval] at hvb; exact hvb.2.symm
      subst xb vb
      obtain ⟨xc, vc', _, hxc, _, h8, rfl⟩ := runs_seq_store h7
      have hxc_eq : xc = ctrl + 1 := by
        have := eval_add_reg_const hxc
        simpa [st6, st5, st4, st3, st2, st1, st0, startState] using this
      subst xc
      obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp h8
      refine ⟨fun a ha1 ha2 => ?_, ?_⟩
      · simp only [Function.update_of_ne ha2, Function.update_of_ne ha1]; rfl
      · simp [hlt_u, hr0]
    · have hvc2_z : vc2 = 0 := by
        by_contra hne; exact hr0 (hvc2_iff.mp hne)
      simp only [hvc2_z, ↓reduceIte] at hbr2
      obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp hbr2
      refine ⟨fun a _ ha2 => ?_, ?_⟩
      · simp only [Function.update_of_ne ha2]; rfl
      · simp only [hlt_u, hr0, ↓reduceIte, Function.update_of_ne (by omega : ctrl ≠ ctrl + 1)]
        exact hctrl0
  · have hvc1_z : vc1 = 0 := by
      by_contra hne; exact hlt_u (hvc1_iff.mp hne)
    simp only [hvc1_z, ↓reduceIte] at hbr1
    obtain ⟨xb, vb, _, hxb, hvb, h7, rfl⟩ := runs_seq_store hbr1
    have hxb_eq : xb = ctrl := by
      simp [Expr.eval, startState] at hxb; exact hxb.symm
    have hvb_eq : vb = 1 := by
      simp [Expr.eval] at hvb; exact hvb.2.symm
    subst xb vb
    obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp h7
    refine ⟨fun a ha1 ha2 => ?_, ?_⟩
    · simp only [Function.update_of_ne ha1, Function.update_of_ne ha2]; rfl
    · simp [hlt_u]

private theorem mem_list_at {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hl : Assn.list a l h c) (hin : h.In mem) {i : ℕ} (hi : i < l.length) :
    mem (a + i) = l[i]'hi := by
  induction l generalizing a h c i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨h1, h2, c1, c2, hd, rfl, -, ⟨rfl, -⟩, h2'⟩ := hl
    obtain ⟨hin1, hin2⟩ := (Heap.in_union hd).mp hin
    cases i with
    | zero => simpa using hin1 a x (by simp [Heap.single])
    | succ i' =>
      have hstep := ih h2' hin2 (i := i') (by simp at hi; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hstep

private theorem copyPhase_eq_of_code {p₁ p₂ : CopyPhase} (h : p₁.code = p₂.code) : p₁ = p₂ := by
  cases p₁ <;> cases p₂ <;> simp [CopyPhase.code] at h ⊢

/-- Helper: `copySlotMem` pins `mem[ctrl] = S.phase.code`, `mem[ctrl + 1] = S.clock`, and
`mem[ctrl + 2] = S.drawPos`. -/
theorem copySlotMem_ctrl_vals {ctrlBase copyBase n m Δ α β j : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {S : CopySlotState G Δ α β}
    {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hsl : copySlotMem ctrlBase copyBase n m Δ j S h c) (hin : h.In mem) :
    mem (ctrlBase + 8 * j) = S.phase.code ∧
    mem (ctrlBase + 8 * j + 1) = S.clock ∧
    mem (ctrlBase + 8 * j + 2) = S.drawPos := by
  obtain ⟨h1, h2, _, _, hd1, rfl, _, h1', _⟩ := hsl
  obtain ⟨h_ctrl, h_copy, _, _, hd2, rfl, _, hctrl', _⟩ := h1'
  have hin_ctrl : h_ctrl.In mem := ((Heap.in_union hd2).mp ((Heap.in_union hd1).mp hin).1).1
  have hlen : (copySlotCtrlList S).length = 8 := length_copySlotCtrlList S
  have h0 := mem_list_at hctrl' hin_ctrl (i := 0) (by omega)
  have h1v := mem_list_at hctrl' hin_ctrl (i := 1) (by omega)
  have h2v := mem_list_at hctrl' hin_ctrl (i := 2) (by omega)
  rw [Nat.add_zero, copySlotCtrlList_zero] at h0
  rw [copySlotCtrlList_one] at h1v
  have hc2 : (copySlotCtrlList S)[2]'(by rw [hlen]; omega) = S.drawPos := by
    cases hfl : S.forLive with
    | none => simp [copySlotCtrlList, hfl]
    | some L => simp [copySlotCtrlList, hfl]
  rw [hc2] at h2v
  exact ⟨h0, h1v, h2v⟩

/-- Helper: unpack the straight-line argument loads and two calls (`fWhileStep`, `fWhileFinish`)
in the non-exhausted branch of `lemma32StepWhile`. -/
private theorem lemma32StepWhile_branch_calls {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {fWhileStep fWhileFinish : ℕ} {bodyWS bodyWF : Stmt}
    {bh hdr uArr j tick α β ctrlBase copyBase copyStride baseV viewStride idx e remCap : ℕ}
    {sc1 : State} {o : Outcome} {st' : State} {k : ℕ}
    (hpWS : p.procs[fWhileStep]? = some bodyWS)
    (hpWF : p.procs[fWhileFinish]? = some bodyWF)
    (hm0 : sc1.mem hdr = α) (hm1 : sc1.mem (hdr + 1) = β)
    (hm14 : sc1.mem (hdr + 14) = ctrlBase) (hm15 : sc1.mem (hdr + 15) = copyBase)
    (hm16 : sc1.mem (hdr + 16) = copyStride) (hm17 : sc1.mem (hdr + 17) = baseV)
    (hm18 : sc1.mem (hdr + 18) = viewStride)
    (hmCtrl6 : sc1.mem (ctrlBase + 8 * j + 6) = idx)
    (hmU : sc1.mem (uArr + idx) = e)
    (hmRem : sc1.mem (copyBase + j * copyStride + 9) = remCap)
    (hrun : Runs w p ω
      (.cond (.bin .eq (.reg 5) (.const 1)) (.ret (.const 0))
        (.seq (.assign 6 (.load (.reg 1)))
          (.seq (.assign 7 (.load (.bin .add (.reg 1) (.const 1))))
            (.seq (.assign 8 (.load (.bin .add (.reg 1) (.const 14))))
              (.seq (.assign 9 (.load (.bin .add (.reg 1) (.const 15))))
                (.seq (.assign 10 (.load (.bin .add (.reg 1) (.const 16))))
                  (.seq (.assign 11 (.load (.bin .add (.reg 1) (.const 17))))
                    (.seq (.assign 12 (.load (.bin .add (.reg 1) (.const 18))))
                      (.seq (.assign 13 (.bin .add (.reg 8) (.bin .mul (.const 8) (.reg 3))))
                        (.seq (.assign 14 (.load (.bin .add (.reg 13) (.const 6))))
                          (.seq (.assign 15 (.load (.bin .add (.reg 2) (.reg 14))))
                            (.seq (.assign 16 (.bin .add (.reg 9) (.bin .mul (.reg 3) (.reg 10))))
                              (.seq (.assign 17 (.bin .add (.reg 11) (.bin .mul (.reg 3) (.reg 12))))
                                (.seq (.assign 18 (.load (.bin .add (.reg 16) (.const 9))))
                                  (.seq (.call 19 fWhileStep [.reg 0, .reg 17, .reg 16, .reg 15, .reg 6, .reg 7])
                                    (.seq (.call 20 fWhileFinish [.reg 1, .reg 13, .reg 16, .reg 4, .reg 18, .reg 19])
                                      (.ret (.const 0))))))))))))))))))
      { sc1 with regs := Function.update (argRegs [bh, hdr, uArr, j, tick]) 5 0 } o st' k) :
    ∃ o2 sc2 k2 o3 sc3 k3,
      Runs w p ω bodyWS (startState [bh, baseV + j * viewStride, copyBase + j * copyStride, e, α, β] sc1.mem sc1.pos) o2 sc2 k2 ∧
      Runs w p ω bodyWF (startState [hdr, ctrlBase + 8 * j, copyBase + j * copyStride, tick, remCap, o2.value] sc2.mem sc2.pos) o3 sc3 k3 ∧
      st'.mem = sc3.mem := by
  let st1 : State := { sc1 with regs := Function.update (argRegs [bh, hdr, uArr, j, tick]) 5 0 }
  obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp hrun
  have hvc0 : vc = 0 := eval_eq_zero_one_zero (by simp) hevc
  simp only [hvc0, ↓reduceIte] at hbr
  obtain ⟨v6, _, hev6, r3, rfl⟩ := runs_seq_assign hbr
  have hv6 : v6 = α := by have := eval_load_reg_eq hev6; simpa [st1, argRegs, hm0] using this
  subst v6; let st2 := { st1 with regs := Function.update st1.regs 6 α }
  obtain ⟨v7, _, hev7, r4, rfl⟩ := runs_seq_assign r3
  have hv7 : v7 = β := by have := eval_load_reg_const hev7; simpa [st2, st1, argRegs, hm1] using this
  subst v7; let st3 := { st2 with regs := Function.update st2.regs 7 β }
  obtain ⟨v8, _, hev8, r5, rfl⟩ := runs_seq_assign r4
  have hv8 : v8 = ctrlBase := by have := eval_load_reg_const hev8; simpa [st3, st2, st1, argRegs, hm14] using this
  subst v8; let st4 := { st3 with regs := Function.update st3.regs 8 ctrlBase }
  obtain ⟨v9, _, hev9, r6, rfl⟩ := runs_seq_assign r5
  have hv9 : v9 = copyBase := by have := eval_load_reg_const hev9; simpa [st4, st3, st2, st1, argRegs, hm15] using this
  subst v9; let st5 := { st4 with regs := Function.update st4.regs 9 copyBase }
  obtain ⟨v10, _, hev10, r7, rfl⟩ := runs_seq_assign r6
  have hv10 : v10 = copyStride := by have := eval_load_reg_const hev10; simpa [st5, st4, st3, st2, st1, argRegs, hm16] using this
  subst v10; let st6 := { st5 with regs := Function.update st5.regs 10 copyStride }
  obtain ⟨v11, _, hev11, r8, rfl⟩ := runs_seq_assign r7
  have hv11 : v11 = baseV := by have := eval_load_reg_const hev11; simpa [st6, st5, st4, st3, st2, st1, argRegs, hm17] using this
  subst v11; let st7 := { st6 with regs := Function.update st6.regs 11 baseV }
  obtain ⟨v12, _, hev12, r9, rfl⟩ := runs_seq_assign r8
  have hv12 : v12 = viewStride := by have := eval_load_reg_const hev12; simpa [st7, st6, st5, st4, st3, st2, st1, argRegs, hm18] using this
  subst v12; let st8 := { st7 with regs := Function.update st7.regs 12 viewStride }
  obtain ⟨v13, _, hev13, r10, rfl⟩ := runs_seq_assign r9
  have hv13 : v13 = ctrlBase + 8 * j := by
    have := eval_add_mul_const_reg hev13; simpa [st8, st7, st6, st5, st4, st3, st2, st1, argRegs] using this
  subst v13; let st9 := { st8 with regs := Function.update st8.regs 13 (ctrlBase + 8 * j) }
  obtain ⟨v14, _, hev14, r11, rfl⟩ := runs_seq_assign r10
  have hv14 : v14 = idx := by
    have := eval_load_reg_const hev14; simpa [st9, st8, st7, st6, st5, st4, st3, st2, st1, argRegs, hmCtrl6] using this
  subst v14; let st10 := { st9 with regs := Function.update st9.regs 14 idx }
  obtain ⟨v15, _, hev15, r12, rfl⟩ := runs_seq_assign r11
  have hv15 : v15 = e := by
    have := eval_load_reg_reg hev15; simpa [st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, argRegs, hmU] using this
  subst v15; let st11 := { st10 with regs := Function.update st10.regs 15 e }
  obtain ⟨v16, _, hev16, r13, rfl⟩ := runs_seq_assign r12
  have hv16 : v16 = copyBase + j * copyStride := by
    have := eval_add_mul_reg_reg hev16; simpa [st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, argRegs] using this
  subst v16; let st12 := { st11 with regs := Function.update st11.regs 16 (copyBase + j * copyStride) }
  obtain ⟨v17, _, hev17, r14, rfl⟩ := runs_seq_assign r13
  have hv17 : v17 = baseV + j * viewStride := by
    have := eval_add_mul_reg_reg hev17; simpa [st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, argRegs] using this
  subst v17; let st13 := { st12 with regs := Function.update st12.regs 17 (baseV + j * viewStride) }
  obtain ⟨v18, _, hev18, r15, rfl⟩ := runs_seq_assign r14
  have hv18 : v18 = remCap := by
    have := eval_load_reg_const hev18; simpa [st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, argRegs, hmRem] using this
  subst v18; let st14 := { st13 with regs := Function.update st13.regs 18 remCap }
  have hr0 : st14.regs 0 = bh := by
    simp only [st14, st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1,
      Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true, argRegs,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
  have hr1 : st14.regs 1 = hdr := by
    simp only [st14, st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1,
      Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true, argRegs,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  have hr4 : st14.regs 4 = tick := by
    simp only [st14, st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1,
      Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true, argRegs,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  have hr6 : st14.regs 6 = α := by
    simp only [st14, st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2,
      Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have hr7 : st14.regs 7 = β := by
    simp only [st14, st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3,
      Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have hr13 : st14.regs 13 = ctrlBase + 8 * j := by
    simp only [st14, st13, st12, st11, st10, st9,
      Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have hr15 : st14.regs 15 = e := by
    simp only [st14, st13, st12, st11,
      Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have hr16 : st14.regs 16 = copyBase + j * copyStride := by
    simp only [st14, st13, st12,
      Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have hr17 : st14.regs 17 = baseV + j * viewStride := by
    simp only [st14, st13,
      Function.update_self, Function.update_of_ne, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  have hr18 : st14.regs 18 = remCap := by simp only [st14, Function.update_self]
  obtain ⟨vs2, b2, o2, sc2, k2, _, ha2, hp2, hb2, r16, rfl⟩ := runs_seq_call r15
  rw [hpWS] at hp2; cases hp2
  have hvs2 : vs2 = [bh, baseV + j * viewStride, copyBase + j * copyStride, e, α, β] := by
    change evalArgs w st14 [.reg 0, .reg 17, .reg 16, .reg 15, .reg 6, .reg 7] = some vs2 at ha2
    simp only [evalArgs, Expr.eval, hr0, hr17, hr16, hr15, hr6, hr7, Option.some.injEq] at ha2
    exact ha2.symm
  subst vs2
  obtain ⟨vs3, b3, o3, sc3, k3, _, ha3, hp3, hb3, r17, rfl⟩ := runs_seq_call r16
  rw [hpWF] at hp3; cases hp3
  have hvs3 : vs3 = [hdr, ctrlBase + 8 * j, copyBase + j * copyStride, tick, remCap, o2.value] := by
    change evalArgs w { sc2 with regs := Function.update st14.regs 19 o2.value }
      [.reg 1, .reg 13, .reg 16, .reg 4, .reg 18, .reg 19] = some vs3 at ha3
    simp only [evalArgs, Expr.eval, Function.update_self, Function.update_of_ne,
      hr1, hr13, hr16, hr4, hr18, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Option.some.injEq] at ha3
    exact ha3.symm
  subst vs3
  obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp r17
  exact ⟨o2, sc2, k2, o3, sc3, k3, hb2, hb3, rfl⟩

/-- **Lockstep preservation of `CopyTracksIso` across `lemma32StepWhile`**: when copy `j` is good
(`tapeExtractSeq` yields `seqIdx ∉ Bad j`) and currently in `.whilePhase`, running
`lemma32StepWhile` never hits tape exhaustion, never truncates `alg1WhileStep`, preserves exact
memory agreement with `isoStepNext` on `copyRO`, and never enters `.failedPhase`. -/
theorem lemma32StepWhile_tracks_iso {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {stepCred : ℕ} (C : IsoCopyCtx w p stepCred)
    {fDrawEdge fWhileFinish : ℕ} {b : ℕ}
    {uList : List (Fin C.cfg.m)} {mask kBaseA : ℕ} {baseABL xs : List ℕ}
    {j : Fin (parCopies C.cfg.n)} {tick ns : ℕ}
    {S S' : CopySlotState C.G C.cfg.Δ C.α C.β} {χ : Fin C.cfg.m → Option ℕ}
    {hdr uArr : ℕ}
    {h_hdr h_baseAB h_xs h_uArr h_slot h_view h_slot' : Heap}
    {c_hdr c_xs c_uArr c_slot c_view c_slot' : ℤ}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hDE : Meets w p fDrawEdge ((lemma32DrawEdgeSpec w).withCost fun D _ =>
      45 * tapeDrawSteps ⟨parTapeBase 0 D.m, D.drawPos, (D.j + 1) * parMaxDraws D.m D.Δ,
        D.lenU, 0, D.xs, D.tmpDraw⟩ + 130))
    (hpWF : p.procs[fWhileFinish]? = some lemma32WhileFinish)
    (hcb_eq : C.cb = copyBlockAddr (parCopyBase hdr C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ j.1)
    (hvh_eq : C.vh = bipViewAddr (parBaseV hdr C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ
      (parViewCap C.cfg.m C.cfg.Δ) j.1)
    (hCtx : Lemma32BatchCtxValid w
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs, j.1, tick, S, χ, ns⟩ hdr)
    (hInv : CopySlotInv C.G C.U C.χ_base baseABL j.1 tick S χ ns)
    (hph0 : S.phase = .whilePhase)
    (hhdr : Assn.list hdr (parBatchHdr hdr C.cfg.n C.cfg.m C.cfg.Δ uList.length mask
      C.α C.β kBaseA baseABL.length) h_hdr c_hdr)
    (hxs_h : Assn.list (parTapeBase hdr C.cfg.m) xs h_xs c_xs)
    (huArr_h : Assn.list uArr (edgeNatList uList) h_uArr c_uArr)
    (hslot_h : copySlotMem (parCtrlBase hdr C.cfg.n C.cfg.m C.cfg.Δ)
      (parCopyBase hdr C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ j.1 S h_slot c_slot)
    (hview_h : bipView C.vh
      (BipViewCfg.sequential C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ))
      C.G C.χ_base χ C.missL0 ns h_view c_view)
    (hdisj_all :
      let hPre := ((((C.h_base.union h_hdr).union h_baseAB).union h_xs).union h_uArr).union
        (h_slot.union h_view)
      C.h_base.Disjoint h_hdr ∧
      (C.h_base.union h_hdr).Disjoint h_baseAB ∧
      ((C.h_base.union h_hdr).union h_baseAB).Disjoint h_xs ∧
      (((C.h_base.union h_hdr).union h_baseAB).union h_xs).Disjoint h_uArr ∧
      ((((C.h_base.union h_hdr).union h_baseAB).union h_xs).union h_uArr).Disjoint (h_slot.union h_view) ∧
      h_slot.Disjoint h_view ∧
      hPre.In mem ∧ hPre.AddrOk w)
    (hwords : WordsOk w (startState [C.bh, hdr, uArr, j.1, tick] mem pos))
    (hxs_len' : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1)))
    (hxs_lt : ∀ x ∈ xs, x < 2 ^ b)
    (seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length)
    (hex : tapeExtractSeq uList.length (tapeSlice xs hxs_len' hxs_lt j)
      (parBudget C.cfg.m C.cfg.Δ + 1) = some seqIdx)
    (htr : CopyTracksIso C hxs_len' hxs_lt j seqIdx (tapeExtractSeq_card_ge hex) mem S)
    (hrun : Runs w p ω (lemma32StepWhile fDrawEdge C.P.fWhileStep fWhileFinish)
      (startState [C.bh, hdr, uArr, j.1, tick] mem pos) o st' k)
    (hslot'_h : copySlotMem (parCtrlBase hdr C.cfg.n C.cfg.m C.cfg.Δ)
      (parCopyBase hdr C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ j.1 S' h_slot' c_slot')
    (hslot'_in : h_slot'.In st'.mem) :
    CopyTracksIso C hxs_len' hxs_lt j seqIdx (tapeExtractSeq_card_ge hex) st'.mem S' := by
  have hpi := hInv.phase_inv
  rw [hph0] at hpi
  obtain ⟨hfl_none, _, _, _, _, _, hwc_S, _⟩ := hpi
  obtain ⟨d, hd, snap, hdrawPos, hrem_st, hrem_tm, hag0⟩ := htr.2 hph0
  -- Unpack `h_slot` into `h_ctrl`, `h_copy`, `h_for`
  obtain ⟨h_cc, h_for, _, _, hd_ccf, rfl, _, h_cc', h_for'⟩ := hslot_h
  obtain ⟨h_ctrl, h_copy, _, _, hd_cc, rfl, _, h_ctrl', h_copy'⟩ := h_cc'
  obtain ⟨hd_bh, hd_bhab, hd_xs, hd_u, hd_sv, hd_slv, hin_pre, hok_pre⟩ := hdisj_all
  have hin_l1 := (Heap.in_union hd_sv).mp hin_pre
  have hin_slv := (Heap.in_union hd_slv).mp hin_l1.2
  have hin_ccf := (Heap.in_union hd_ccf).mp hin_slv.1
  have hin_cc := (Heap.in_union hd_cc).mp hin_ccf.1
  have hin_u := (Heap.in_union hd_u).mp hin_l1.1
  have hin_xs := (Heap.in_union hd_xs).mp hin_u.1
  have hin_ab := (Heap.in_union hd_bhab).mp hin_xs.1
  have hin_bh := (Heap.in_union hd_bh).mp hin_ab.1
  have hok_l1 := Heap.addrOk_union.mp hok_pre
  have hok_slv := Heap.addrOk_union.mp hok_l1.2
  have hok_ccf := Heap.addrOk_union.mp hok_slv.1
  have hok_cc := Heap.addrOk_union.mp hok_ccf.1
  have hok_u := Heap.addrOk_union.mp hok_l1.1
  have hok_xs := Heap.addrOk_union.mp hok_u.1
  have hok_ab := Heap.addrOk_union.mp hok_xs.1
  have hok_bh := Heap.addrOk_union.mp hok_ab.1
  -- Show `whileCond C.U C.cfg.Δ snap.proj` from `hwc_S` and `hag0`
  have hcopy_raw_S := CopyRawOk.of_alg1CopyMem (hcb_eq ▸ h_copy') hin_cc.2
  have hcopy_raw_snap := CopyRawOk.of_alg1CopyMem snap.hcopy_ok snap.hcopy_in
  have hcb7_ag : mem (C.cb + 7) = snap.mem (C.cb + 7) :=
    hag0 _ (Or.inr (Or.inl (by unfold copyBlockStride; dsimp only; omega)))
  have hcb8_ag : mem (C.cb + 8) = snap.mem (C.cb + 8) :=
    hag0 _ (Or.inr (Or.inl (by unfold copyBlockStride; dsimp only; omega)))
  have hcb9_ag : mem (C.cb + 9) = snap.mem (C.cb + 9) :=
    hag0 _ (Or.inr (Or.inl (by unfold copyBlockStride; dsimp only; omega)))
  have hphi_len_eq : S.phiL.length = snap.phiL.length := by
    rw [← hcopy_raw_S.2.1, ← hcopy_raw_snap.2.1, hcb7_ag]
  have hc_len_eq : S.cL.length = snap.cL.length := by
    rw [← hcopy_raw_S.2.2.1, ← hcopy_raw_snap.2.2.1, hcb8_ag]
  have hrem_eq : S.remCap = snap.remCap := by
    rw [← hcopy_raw_S.2.2.2, ← hcopy_raw_snap.2.2.2, hcb9_ag]
  have hnd_S : S.phiL.Nodup ∧ S.cL.Nodup :=
    WordFact.alg1CopyMem_nodup (w := w) h_copy _ h_copy' hok_cc.2 mem hin_cc.2 hwords.2
  have hnd_snap : snap.phiL.Nodup ∧ snap.cL.Nodup :=
    WordFact.alg1CopyMem_nodup (w := w) snap.h_copy 0 snap.hcopy_ok snap.hcopy_addr
      snap.mem snap.hcopy_in snap.hmem_w
  have hwc_snap : whileCond C.U C.cfg.Δ snap.proj := by
    unfold whileCond at hwc_S ⊢
    dsimp only [IsoCopySnap.proj] at hwc_S ⊢
    rw [List.toFinset_card_of_nodup hnd_S.1, List.toFinset_card_of_nodup hnd_S.2] at hwc_S
    rw [List.toFinset_card_of_nodup hnd_snap.1, List.toFinset_card_of_nodup hnd_snap.2]
    rw [← hphi_len_eq, ← hc_len_eq]
    exact hwc_S
  -- Apply `remRunOk_step`
  have hseqU : ∀ i : Fin (parBudget C.cfg.m C.cfg.Δ + 1),
      uList[(seqIdx i).1]'(seqIdx i).2 ∈ C.U := fun i => by
    have hu := hCtx.u_finset; dsimp only at hu
    rw [← hu]; exact List.mem_toFinset.mpr (List.getElem_mem (seqIdx i).2)
  obtain ⟨hd_lt, hrem1_snap, hfit, ho_iso, hrem_st', hrem_tm', hrem1_next⟩ :=
    remRunOk_step C hseqU hd hrem_st hrem_tm hwc_snap
  let eDraw : Fin C.cfg.m := uList[(seqIdx ⟨d, hd_lt⟩).1]'(seqIdx ⟨d, hd_lt⟩).2
  let snap' : IsoCopySnap C :=
    isoStepNext C snap eDraw (hseqU ⟨d, hd_lt⟩) hrem1_snap hwc_snap hfit
  -- Unfold `lemma32StepWhile`
  unfold lemma32StepWhile at hrun
  let st0 := startState [C.bh, hdr, uArr, j.1, tick] mem pos
  obtain ⟨vs1, body1, o1, sc1, k1, _, ha1, hp1, hb1, r2, rfl⟩ := runs_seq_call hrun
  have hvs1 : vs1 = [hdr, j.1] := by
    simp [evalArgs, Expr.eval, startState] at ha1; exact ha1.symm
  subst vs1
  let ctrlBase := parCtrlBase hdr C.cfg.n C.cfg.m C.cfg.Δ
  let ctrl := ctrlBase + 8 * j.1
  let DE : Lemma32DrawEdgeData :=
    ⟨C.cfg.n, C.cfg.m, C.cfg.Δ, uList.length, mask, C.α, C.β, kBaseA, baseABL.length,
     xs, j.1, S.phase.code, S.clock, S.drawPos, 0, 0, 0, S.tmpDraw⟩
  have hctrl_list : copySlotCtrlList S =
      [S.phase.code, S.clock, S.drawPos, 0, 0, 0, S.tmpDraw, 0] := by
    unfold copySlotCtrlList; rw [hfl_none]
  rw [hctrl_list] at h_ctrl'
  -- Frame `h_fr1 := (((C.h_base ∪ h_copy) ∪ h_for) ∪ h_view) ∪ h_uArr` around `fDrawEdge`!
  let h_de := (h_hdr.union h_xs).union h_ctrl
  let h_fr1 := (((C.h_base.union h_copy).union h_for).union h_view).union h_uArr
  -- Decompose atomic disjointnesses cleanly once
  have ⟨hd_b_ab, hd_h_ab⟩ := Heap.disjoint_union_left.mp hd_bhab
  have ⟨hd_bh_xs, hd_ab_xs⟩ := Heap.disjoint_union_left.mp hd_xs
  have ⟨hd_b_xs, hd_h_xs⟩ := Heap.disjoint_union_left.mp hd_bh_xs
  have ⟨hd_bhx_u, hd_xs_u⟩ := Heap.disjoint_union_left.mp hd_u
  have ⟨hd_bh_u, hd_ab_u⟩ := Heap.disjoint_union_left.mp hd_bhx_u
  have ⟨hd_b_u, hd_h_u⟩ := Heap.disjoint_union_left.mp hd_bh_u
  have ⟨hd_l1_sl, hd_l1_v⟩ := Heap.disjoint_union_right.mp hd_sv
  have ⟨hd_bhx_sl, hd_u_sl⟩ := Heap.disjoint_union_left.mp hd_l1_sl
  have ⟨hd_bh_ab_sl, hd_xs_sl⟩ := Heap.disjoint_union_left.mp hd_bhx_sl
  have ⟨hd_bh_sl, _⟩ := Heap.disjoint_union_left.mp hd_bh_ab_sl
  have ⟨hd_b_sl, hd_h_sl⟩ := Heap.disjoint_union_left.mp hd_bh_sl
  have ⟨hd_b_cc, hd_b_for⟩ := Heap.disjoint_union_right.mp hd_b_sl
  have ⟨hd_b_ctrl, hd_b_copy⟩ := Heap.disjoint_union_right.mp hd_b_cc
  have ⟨hd_h_cc, hd_h_for⟩ := Heap.disjoint_union_right.mp hd_h_sl
  have ⟨hd_h_ctrl, hd_h_copy⟩ := Heap.disjoint_union_right.mp hd_h_cc
  have ⟨hd_xs_cc, hd_xs_for⟩ := Heap.disjoint_union_right.mp hd_xs_sl
  have ⟨hd_xs_ctrl, hd_xs_copy⟩ := Heap.disjoint_union_right.mp hd_xs_cc
  have ⟨hd_u_cc, hd_u_for⟩ := Heap.disjoint_union_right.mp hd_u_sl
  have ⟨hd_u_ctrl, hd_u_copy⟩ := Heap.disjoint_union_right.mp hd_u_cc
  have ⟨hd_bhx_v, hd_u_v⟩ := Heap.disjoint_union_left.mp hd_l1_v
  have ⟨hd_bh_ab_v, hd_xs_v⟩ := Heap.disjoint_union_left.mp hd_bhx_v
  have ⟨hd_bh_v, _⟩ := Heap.disjoint_union_left.mp hd_bh_ab_v
  have ⟨hd_b_v, hd_h_v⟩ := Heap.disjoint_union_left.mp hd_bh_v
  have ⟨hd_cc_v, hd_for_v⟩ := Heap.disjoint_union_left.mp hd_slv
  have ⟨hd_ctrl_v, hd_copy_v⟩ := Heap.disjoint_union_left.mp hd_cc_v
  have ⟨hd_ctrl_for, hd_copy_for⟩ := Heap.disjoint_union_left.mp hd_ccf
  have hd_de_fr1 : h_de.Disjoint h_fr1 := by
    refine Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Heap.disjoint_union_right.mpr
        ⟨Heap.disjoint_union_right.mpr
          ⟨Heap.disjoint_union_right.mpr
            ⟨Heap.disjoint_union_right.mpr ⟨hd_bh.symm, hd_h_copy⟩, hd_h_for⟩, hd_h_v⟩, hd_h_u⟩
    · exact Heap.disjoint_union_right.mpr
        ⟨Heap.disjoint_union_right.mpr
          ⟨Heap.disjoint_union_right.mpr
            ⟨Heap.disjoint_union_right.mpr ⟨hd_b_xs.symm, hd_xs_copy⟩, hd_xs_for⟩, hd_xs_v⟩, hd_xs_u⟩
    · exact Heap.disjoint_union_right.mpr
        ⟨Heap.disjoint_union_right.mpr
          ⟨Heap.disjoint_union_right.mpr
            ⟨Heap.disjoint_union_right.mpr ⟨hd_b_ctrl.symm, hd_cc⟩, hd_ctrl_for⟩, hd_ctrl_v⟩, hd_u_ctrl.symm⟩
  have hd_de_parts : h_hdr.Disjoint h_xs ∧ (h_hdr.union h_xs).Disjoint h_ctrl ∧
      h_de.Disjoint h_fr1 ∧
      C.h_base.Disjoint h_copy ∧ (C.h_base.union h_copy).Disjoint h_for ∧
      ((C.h_base.union h_copy).union h_for).Disjoint h_view ∧
      (((C.h_base.union h_copy).union h_for).union h_view).Disjoint h_uArr :=
    ⟨hd_h_xs, Heap.disjoint_union_left.mpr ⟨hd_h_ctrl, hd_xs_ctrl⟩, hd_de_fr1,
      hd_b_copy, Heap.disjoint_union_left.mpr ⟨hd_b_for, hd_copy_for⟩,
      Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨hd_b_v, hd_copy_v⟩, hd_for_v⟩,
      Heap.disjoint_union_left.mpr
        ⟨Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨hd_b_u, hd_u_copy.symm⟩, hd_u_for.symm⟩,
         hd_u_v.symm⟩⟩
  have hin_de_fr1 : (h_de.union h_fr1).In mem :=
    (Heap.in_union hd_de_parts.2.2.1).mpr
      ⟨(Heap.in_union hd_de_parts.2.1).mpr ⟨(Heap.in_union hd_de_parts.1).mpr ⟨hin_bh.2, hin_xs.2⟩, hin_cc.1⟩,
       (Heap.in_union hd_de_parts.2.2.2.2.2.2).mpr
        ⟨(Heap.in_union hd_de_parts.2.2.2.2.2.1).mpr
          ⟨(Heap.in_union hd_de_parts.2.2.2.2.1).mpr
            ⟨(Heap.in_union hd_de_parts.2.2.2.1).mpr ⟨hin_bh.1, hin_cc.2⟩, hin_ccf.2⟩,
           hin_slv.2⟩,
         hin_u.2⟩⟩
  have hok_de : h_de.AddrOk w :=
    Heap.addrOk_union.mpr ⟨Heap.addrOk_union.mpr ⟨hok_bh.2, hok_xs.2⟩, hok_cc.1⟩
  have hwords1 : WordsOk w (startState [hdr, j.1] mem pos) :=
    wordsOk_startState (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simpa [st0, startState] using hwords.1 1
      · simpa [st0, startState] using hwords.1 3) hwords.2
  have hpre1 : ((lemma32DrawEdgeSpec w).withCost fun D _ =>
      45 * tapeDrawSteps ⟨parTapeBase 0 D.m, D.drawPos, (D.j + 1) * parMaxDraws D.m D.Δ,
        D.lenU, 0, D.xs, D.tmpDraw⟩ + 130).pre DE [hdr, j.1] h_de
      ((0 + 0 + 0) + (45 * tapeDrawSteps ⟨parTapeBase 0 DE.m, DE.drawPos,
        (DE.j + 1) * parMaxDraws DE.m DE.Δ, DE.lenU, 0, DE.xs, DE.tmpDraw⟩ + 130)) := by
    refine ⟨h_de, Heap.empty, 0 + 0 + 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
      rfl, ?_, ⟨rfl, rfl⟩⟩
    simp only [lemma32DrawEdgeSpec, Assn.iSup_apply]
    refine ⟨hdr, h_hdr.union h_xs, h_ctrl, 0 + 0, 0, hd_de_parts.2.1, rfl, rfl, ?_,
      by rw [← zeroCredit_list _ _ _ _ h_ctrl']; exact h_ctrl'⟩
    refine ⟨h_hdr, h_xs, 0, 0, hd_de_parts.1, rfl, rfl, ?_,
      by rw [← zeroCredit_list _ _ _ _ hxs_h]; exact hxs_h⟩
    rw [Assn.pure_mul_apply]
    have hwb := hCtx.wb; unfold lemma32ParWordBound at hwb
    exact ⟨⟨rfl, hCtx.j_lt, hCtx.xs_len, hInv.draw_hi, hCtx.scr_end, by omega⟩,
      by rw [← zeroCredit_list _ _ _ _ hhdr]; exact hhdr⟩
  obtain ⟨h_de', _, hpost1, hd_de1, hin_de1, _, _, _⟩ :=
    Meets.run_step hDE hp1 hpre1 hd_de_parts.2.2.1 hin_de_fr1 hok_de hwords1 hb1
  have hdraw_eq : tapeDrawModel xs ((j.1 + 1) * parMaxDraws C.cfg.m C.cfg.Δ) uList.length S.drawPos =
      some ((seqIdx ⟨d, hd_lt⟩).1,
        tapePosAt xs hxs_len' hxs_lt j (tapeExtractSeq_card_ge hex) (d + 1)) := by
    rw [hdrawPos]
    exact tapeDrawModel_of_tapeExtractSeq hex hd_lt
  obtain ⟨h_dem, _, _, _, hd_degc, rfl, _, h_dem', _⟩ := hpost1
  simp only [lemma32DrawEdgeSpec, Spec.withCost, Assn.iSup_apply, DE, hdraw_eq] at h_dem'
  obtain ⟨hdr1, h_hx1, h_ctrl1, _, _, hd_hx1c, rfl, _, h_hx1', h_ctrl1'⟩ := h_dem'
  obtain ⟨h_hdr1, _, _, _, hd_h1x1, rfl, _, h_hdr1', _⟩ := h_hx1'
  obtain ⟨⟨hargs1, ho1_val, _, _, _⟩, h_ctrl1_list⟩ := Assn.pure_mul_apply.mp h_ctrl1'
  injection hargs1 with hhdr1_eq _; subst hhdr1_eq
  have hin_fr1_sc1 : h_fr1.In sc1.mem := ((Heap.in_union hd_de1).mp hin_de1).2
  have hin_u1 := (Heap.in_union hd_de_parts.2.2.2.2.2.2).mp hin_fr1_sc1
  have hin_v1 := (Heap.in_union hd_de_parts.2.2.2.2.2.1).mp hin_u1.1
  have hin_f1 := (Heap.in_union hd_de_parts.2.2.2.2.1).mp hin_v1.1
  have hin_bc1 := (Heap.in_union hd_de_parts.2.2.2.1).mp hin_f1.1
  have hin_ctrl1 : h_ctrl1.In sc1.mem :=
    ((Heap.in_union hd_hx1c).mp ((Heap.in_union hd_degc).mp ((Heap.in_union hd_de1).mp hin_de1).1).1).2
  have hin_hdr1 : h_hdr1.In sc1.mem :=
    ((Heap.in_union hd_h1x1).mp ((Heap.in_union hd_hx1c).mp ((Heap.in_union hd_degc).mp
      ((Heap.in_union hd_de1).mp hin_de1).1).1).1).1
  -- `sc1.mem` agrees with `snap.mem` on ALL of `copyRO`!
  have hsc1_ag_copyRO : ∀ a, copyRO C.h_base C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) a →
      sc1.mem a = snap.mem a := fun a ha => by
    have hsame : sc1.mem a = mem a := by
      rcases ha with hb | (hc | hv)
      · cases hba : C.h_base a with
        | none => exact absurd hba hb
        | some v => rw [hin_bc1.1 a v hba, hin_bh.1 a v hba]
      · by_cases hlt_vn : a < copyBlockVNode C.cb C.cfg.n C.cfg.m C.cfg.Δ
        · have hne : h_copy a ≠ none := (alg1CopyMem_dom (hcb_eq ▸ h_copy') a).mpr ⟨hc.1, hlt_vn⟩
          cases hca : h_copy a with
          | none => exact absurd hca hne
          | some v => rw [hin_bc1.2 a v hca, hin_cc.2 a v hca]
        · have hfor_ne : h_for a ≠ none := by
            rw [hfl_none] at h_for'
            obtain ⟨hf1, hf2, _, _, _, rfl, _, hf1', hf2'⟩ := h_for'
            rw [union_ne_none_iff, free_dom hf1', free_dom hf2', ← hcb_eq]
            unfold copyBlockForScr copyBlockVNode copyBlockStride alg1ForScratchSize at *
            dsimp only at *
            omega
          cases hfa : h_for a with
          | none => exact absurd hfa hfor_ne
          | some v => rw [hin_f1.2 a v hfa, hin_ccf.2 a v hfa]
      · have hne : h_view a ≠ none := (bipView_dom hview_h a).mpr hv
        cases hva : h_view a with
        | none => exact absurd hva hne
        | some v => rw [hin_v1.2 a v hva, hin_slv.2 a v hva]
    exact hsame.trans (hag0 a ha)
  -- Unpack the non-exhausted branch calls via `lemma32StepWhile_branch_calls`!
  have hhdr_len1 : (parBatchHdr hdr C.cfg.n C.cfg.m C.cfg.Δ uList.length mask C.α C.β kBaseA baseABL.length).length = 20 := rfl
  have hm0 : sc1.mem hdr = C.α := by
    have h := mem_list_at h_hdr1' hin_hdr1 (i := 0) (by rw [hhdr_len1]; omega)
    rw [Nat.add_zero] at h; exact h
  have hm1 : sc1.mem (hdr + 1) = C.β :=
    mem_list_at h_hdr1' hin_hdr1 (i := 1) (by rw [hhdr_len1]; omega)
  have hm14 : sc1.mem (hdr + 14) = ctrlBase :=
    mem_list_at h_hdr1' hin_hdr1 (i := 14) (by rw [hhdr_len1]; omega)
  have hm15 : sc1.mem (hdr + 15) = parCopyBase hdr C.cfg.n C.cfg.m C.cfg.Δ :=
    mem_list_at h_hdr1' hin_hdr1 (i := 15) (by rw [hhdr_len1]; omega)
  have hm16 : sc1.mem (hdr + 16) = copyBlockStride C.cfg.n C.cfg.m C.cfg.Δ :=
    mem_list_at h_hdr1' hin_hdr1 (i := 16) (by rw [hhdr_len1]; omega)
  have hm17 : sc1.mem (hdr + 17) = parBaseV hdr C.cfg.n C.cfg.m C.cfg.Δ :=
    mem_list_at h_hdr1' hin_hdr1 (i := 17) (by rw [hhdr_len1]; omega)
  have hm18 : sc1.mem (hdr + 18) = bipViewSpace C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) :=
    mem_list_at h_hdr1' hin_hdr1 (i := 18) (by rw [hhdr_len1]; omega)
  have hmCtrl6 : sc1.mem (ctrlBase + 8 * j.1 + 6) = (seqIdx ⟨d, hd_lt⟩).1 :=
    mem_list_at h_ctrl1_list hin_ctrl1 (i := 6) (by simp)
  have hmU : sc1.mem (uArr + (seqIdx ⟨d, hd_lt⟩).1) = eDraw.1 := by
    have hidx_lt : (seqIdx ⟨d, hd_lt⟩).1 < (edgeNatList uList).length := by
      rw [length_edgeNatList]; exact (seqIdx ⟨d, hd_lt⟩).2
    have hmu := mem_list_at huArr_h hin_u1.2 (i := (seqIdx ⟨d, hd_lt⟩).1) hidx_lt
    simpa [edgeNatList, eDraw] using hmu
  have hmRem : sc1.mem (parCopyBase hdr C.cfg.n C.cfg.m C.cfg.Δ + j.1 * copyBlockStride C.cfg.n C.cfg.m C.cfg.Δ + 9) = S.remCap := by
    have hcb' : parCopyBase hdr C.cfg.n C.cfg.m C.cfg.Δ + j.1 * copyBlockStride C.cfg.n C.cfg.m C.cfg.Δ = C.cb :=
      hcb_eq.symm
    rw [hcb', hsc1_ag_copyRO _ (Or.inr (Or.inl (by unfold copyBlockStride; dsimp only; omega))),
      hcopy_raw_snap.2.2.2, ← hrem_eq]
  rw [ho1_val] at r2
  obtain ⟨o2, sc2, k2, o3, sc3, k3, hb2, hb3, hst'_mem⟩ :=
    lemma32StepWhile_branch_calls C.P.hp_whileStep hpWF hm0 hm1 hm14 hm15 hm16 hm17 hm18 hmCtrl6 hmU hmRem r2
  have hcb_sym : parCopyBase hdr C.cfg.n C.cfg.m C.cfg.Δ + j.1 * copyBlockStride C.cfg.n C.cfg.m C.cfg.Δ = C.cb :=
    hcb_eq.symm
  have hvh_sym : parBaseV hdr C.cfg.n C.cfg.m C.cfg.Δ + j.1 * bipViewSpace C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) = C.vh :=
    hvh_eq.symm
  rw [hcb_sym, hvh_sym] at hb2
  rw [hcb_sym] at hb3
  -- Step 2: transfer `isoStep`'s `FootRuns` to `(ω, sc1.pos, sc1.mem)`!
  classical
  let resIso := isoStep C snap eDraw (hseqU ⟨d, hd_lt⟩) hrem1_snap
  have hfoot_tr := (resIso.hfoot.change_omega_pos (ω₂ := ω) sc1.pos).transfer
    (fun a ha => Or.inr ha) hsc1_ag_copyRO
  have hdet := Runs.det hb2 hfoot_tr.toRuns
  have ho2_eq : o2 = .returned 0 := hdet.1.trans ho_iso
  have hsc2_mem : sc2.mem = fun a =>
      if copyRW C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) a then
        resIso.st'.mem a
      else sc1.mem a := congrArg State.mem hdet.2.1
  have hsc2_ag_copyRO : ∀ a, copyRO C.h_base C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) a →
      sc2.mem a = snap'.mem a := fun a ha => by
    rw [hsc2_mem]; dsimp only
    split_ifs with hw
    · rfl
    · have hpres := resIso.hfoot.mem_preserves a hw
      dsimp only [startState] at hpres
      exact (hsc1_ag_copyRO a ha).trans hpres.symm
  have hdisj_hdr1_cw : ∀ a, h_hdr1 a ≠ none →
      ¬ copyRW C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) a := by
    intro a ha hw
    have ha_hdr : h_hdr a ≠ none := (list_dom hhdr a).mpr ((list_dom h_hdr1' a).mp ha)
    have hdisj_h_sv : h_hdr.Disjoint (((h_ctrl.union h_copy).union h_for).union h_view) :=
      (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp
        (Heap.disjoint_union_left.mp hd_sv).1).1).1).2
    rcases hw with hc | hv
    · have hslot_ne : ((h_ctrl.union h_copy).union h_for) a ≠ none := by
        rw [union_ne_none_iff, union_ne_none_iff]
        by_cases hlt_vn : a < copyBlockVNode C.cb C.cfg.n C.cfg.m C.cfg.Δ
        · exact Or.inl (Or.inr ((alg1CopyMem_dom (hcb_eq ▸ h_copy') a).mpr ⟨hc.1, hlt_vn⟩))
        · refine Or.inr ?_
          rw [hfl_none] at h_for'
          obtain ⟨hf1, hf2, _, _, _, rfl, _, hf1', hf2'⟩ := h_for'
          rw [union_ne_none_iff, free_dom hf1', free_dom hf2', ← hcb_eq]
          unfold copyBlockForScr copyBlockVNode copyBlockStride alg1ForScratchSize at *
          dsimp only at *
          omega
      exact (hdisj_h_sv a).elim ha_hdr ((union_ne_none_iff a).mpr (Or.inl hslot_ne))
    · have hv_ne : h_view a ≠ none := (bipView_dom hview_h a).mpr hv
      exact (hdisj_h_sv a).elim ha_hdr ((union_ne_none_iff a).mpr (Or.inr hv_ne))
  have hdisj_ctrl1_cw : ∀ a, h_ctrl1 a ≠ none →
      ¬ copyRW C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) a := by
    intro a ha hw
    have ha_ctrl : h_ctrl a ≠ none := (list_dom h_ctrl' a).mpr ((list_dom h_ctrl1_list a).mp ha)
    rcases hw with hc | hv
    · by_cases hlt_vn : a < copyBlockVNode C.cb C.cfg.n C.cfg.m C.cfg.Δ
      · exact (hd_cc a).elim ha_ctrl ((alg1CopyMem_dom (hcb_eq ▸ h_copy') a).mpr ⟨hc.1, hlt_vn⟩)
      · have hfor_ne : h_for a ≠ none := by
          rw [hfl_none] at h_for'
          obtain ⟨hf1, hf2, _, _, _, rfl, _, hf1', hf2'⟩ := h_for'
          rw [union_ne_none_iff, free_dom hf1', free_dom hf2', ← hcb_eq]
          unfold copyBlockForScr copyBlockVNode copyBlockStride alg1ForScratchSize at *
          dsimp only at *
          omega
        exact (hd_ctrl_for a).elim ha_ctrl hfor_ne
    · exact (hd_ctrl_v a).elim ha_ctrl ((bipView_dom hview_h a).mpr hv)
  have hsc2_hdr7 : sc2.mem (hdr + 7) = C.cfg.Δ := by
    have hne : h_hdr1 (hdr + 7) ≠ none := (list_dom h_hdr1' (hdr + 7)).mpr (by rw [hhdr_len1]; omega)
    rw [hsc2_mem]; dsimp only; rw [ite_eq_right (hdisj_hdr1_cw _ hne)]
    simpa [parBatchHdr] using mem_list_at h_hdr1' hin_hdr1 (i := 7) (by rw [hhdr_len1]; omega)
  have hsc2_hdr11 : sc2.mem (hdr + 11) = uList.length := by
    have hne : h_hdr1 (hdr + 11) ≠ none := (list_dom h_hdr1' (hdr + 11)).mpr (by rw [hhdr_len1]; omega)
    rw [hsc2_mem]; dsimp only; rw [ite_eq_right (hdisj_hdr1_cw _ hne)]
    simpa [parBatchHdr] using mem_list_at h_hdr1' hin_hdr1 (i := 11) (by rw [hhdr_len1]; omega)
  have hsc2_ctrl0 : sc2.mem ctrl = 0 := by
    have hne : h_ctrl1 ctrl ≠ none := (list_dom h_ctrl1_list ctrl).mpr (by simp [ctrl, ctrlBase])
    rw [hsc2_mem]; dsimp only; rw [ite_eq_right (hdisj_ctrl1_cw _ hne)]
    have hm0' := mem_list_at h_ctrl1_list hin_ctrl1 (i := 0) (by simp)
    rw [Nat.add_zero] at hm0'
    simpa [ctrl, ctrlBase, hph0, CopyPhase.code] using hm0'
  have hsc2_ctrl2 : sc2.mem (ctrl + 2) =
      tapePosAt xs hxs_len' hxs_lt j (tapeExtractSeq_card_ge hex) (d + 1) := by
    have hne : h_ctrl1 (ctrl + 2) ≠ none := (list_dom h_ctrl1_list (ctrl + 2)).mpr (by simp [ctrl, ctrlBase])
    rw [hsc2_mem]; dsimp only; rw [ite_eq_right (hdisj_ctrl1_cw _ hne)]
    have hm2 := mem_list_at h_ctrl1_list hin_ctrl1 (i := 2) (by simp)
    simpa [ctrl, ctrlBase] using hm2
  have hcopy_raw_snap' := CopyRawOk.of_alg1CopyMem snap'.hcopy_ok snap'.hcopy_in
  have hsc2_cb7 : sc2.mem (C.cb + 7) = snap'.phiL.length := by
    rw [hsc2_ag_copyRO _ (Or.inr (Or.inl (by unfold copyBlockStride; dsimp only; omega))), hcopy_raw_snap'.2.1]
  have hsc2_cb8 : sc2.mem (C.cb + 8) = snap'.cL.length := by
    rw [hsc2_ag_copyRO _ (Or.inr (Or.inl (by unfold copyBlockStride; dsimp only; omega))), hcopy_raw_snap'.2.2.1]
  have hsc2_cb9 : sc2.mem (C.cb + 9) = snap'.remCap := by
    rw [hsc2_ag_copyRO _ (Or.inr (Or.inl (by unfold copyBlockStride; dsimp only; omega))), hcopy_raw_snap'.2.2.2]
  -- Step 3: `fWhileFinish(hdr, ctrl, cb, tick, remBefore, 0)`!
  rw [ho2_eq] at hb3; dsimp only [Outcome.value] at hb3
  obtain ⟨hpres3, hctrl0_3⟩ := lemma32WhileFinish_exact hsc2_hdr7 hsc2_hdr11
    hsc2_cb7 hsc2_cb8 hsc2_cb9 hsc2_ctrl0 hb3
  rw [hst'_mem] at hslot'_in ⊢
  obtain ⟨hS'_ph, _, hS'_dp⟩ := copySlotMem_ctrl_vals hslot'_h hslot'_in
  have hnd_snap' : snap'.phiL.Nodup ∧ snap'.cL.Nodup :=
    WordFact.alg1CopyMem_nodup (w := w) snap'.h_copy 0 snap'.hcopy_ok snap'.hcopy_addr
      snap'.mem snap'.hcopy_in snap'.hmem_w
  have hlenU_eq : uList.length = C.U.card := by
    have hu := hCtx.u_finset; dsimp only at hu
    rw [← hu, List.toFinset_card_of_nodup hCtx.u_nodup]
  have hwc_iff : 10 * C.cfg.Δ * (snap'.phiL.length + snap'.cL.length) < uList.length ↔
      whileCond C.U C.cfg.Δ snap'.proj := by
    unfold whileCond; dsimp only [IsoCopySnap.proj]
    rw [hlenU_eq, List.toFinset_card_of_nodup hnd_snap'.1, List.toFinset_card_of_nodup hnd_snap'.2]
  have hctrl_not_copyRO : ∀ a, copyRO C.h_base C.cb C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ) a →
      a ≠ ctrl ∧ a ≠ ctrl + 1 := by
    intro a ha
    constructor
    · rintro rfl
      have hne0 : h_ctrl ctrl ≠ none := (list_dom h_ctrl' ctrl).mpr (by simp [ctrl, ctrlBase])
      rcases ha with hb | hw
      · exact (hd_b_ctrl ctrl).elim hb hne0
      · exact hdisj_ctrl1_cw ctrl ((list_dom h_ctrl1_list ctrl).mpr (by simp [ctrl, ctrlBase])) hw
    · rintro rfl
      have hne1 : h_ctrl (ctrl + 1) ≠ none := (list_dom h_ctrl' (ctrl + 1)).mpr (by simp [ctrl, ctrlBase])
      rcases ha with hb | hw
      · exact (hd_b_ctrl (ctrl + 1)).elim hb hne1
      · exact hdisj_ctrl1_cw (ctrl + 1) ((list_dom h_ctrl1_list (ctrl + 1)).mpr (by simp [ctrl, ctrlBase])) hw
  by_cases hwc' : whileCond C.U C.cfg.Δ snap'.proj
  · have hrem1' : 1 ≤ snap'.remCap := hrem1_next hwc'
    have hlt_u : 10 * C.cfg.Δ * (snap'.phiL.length + snap'.cL.length) < uList.length :=
      hwc_iff.mpr hwc'
    have hne0 : snap'.remCap ≠ 0 := by omega
    rw [ite_eq_left hlt_u, ite_eq_right hne0] at hctrl0_3
    have hph_S' : S'.phase = .whilePhase :=
      copyPhase_eq_of_code (by rw [← hS'_ph]; exact hctrl0_3)
    refine ⟨by rw [hph_S']; decide, fun _ => ?_⟩
    refine ⟨d + 1, by omega, snap', ?_, hrem_st', hrem_tm', fun a ha => ?_⟩
    · have hdp_eq : sc3.mem (ctrl + 2) = sc2.mem (ctrl + 2) :=
        hpres3 (ctrl + 2) (by omega) (by omega)
      rw [← hS'_dp, hdp_eq, hsc2_ctrl2]
    · obtain ⟨h1, h2⟩ := hctrl_not_copyRO a ha
      exact (hpres3 a h1 h2).trans (hsc2_ag_copyRO a ha)
  · have hnot_u : ¬ (10 * C.cfg.Δ * (snap'.phiL.length + snap'.cL.length) < uList.length) :=
      fun h => hwc' (hwc_iff.mp h)
    rw [ite_eq_right hnot_u] at hctrl0_3
    have hph_S' : S'.phase = .forSetupPhase :=
      copyPhase_eq_of_code (by rw [← hS'_ph]; exact hctrl0_3)
    exact ⟨by rw [hph_S']; decide, fun h => by rw [hph_S'] at h; cases h⟩

/-- **Preservation of `CopyTracksIso` across `lemma32AdvanceCopy`** for a good copy `j`. -/
theorem lemma32AdvanceCopy_tracks_iso {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {stepCred KSetup KStep : ℕ} (C : IsoCopyCtx w p stepCred)
    {fDrawEdge fWhileFinish fStepWhile fStepForSetup fStepFor : ℕ} {b : ℕ}
    {uList : List (Fin C.cfg.m)} {mask kBaseA : ℕ} {baseABL xs : List ℕ}
    {j : Fin (parCopies C.cfg.n)} {tick ns : ℕ}
    {S S' : CopySlotState C.G C.cfg.Δ C.α C.β} {χ : Fin C.cfg.m → Option ℕ}
    {hdr uArr : ℕ}
    {h_hdr h_baseAB h_xs h_uArr h_slot h_view h_slot' : Heap}
    {c_hdr c_baseAB c_xs c_uArr c_slot c_view c_slot' : ℤ}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hDE : Meets w p fDrawEdge ((lemma32DrawEdgeSpec w).withCost fun D _ =>
      45 * tapeDrawSteps ⟨parTapeBase 0 D.m, D.drawPos, (D.j + 1) * parMaxDraws D.m D.Δ,
        D.lenU, 0, D.xs, D.tmpDraw⟩ + 130))
    (hpWF : p.procs[fWhileFinish]? = some lemma32WhileFinish)
    (hpSW : p.procs[fStepWhile]? = some (lemma32StepWhile fDrawEdge C.P.fWhileStep fWhileFinish))
    (hFS : Meets w p fStepForSetup ((lemma32StepForSetupPinSpec w stepCred KSetup KStep C.h_base).withCost fun _ _ => 0))
    (hSF : Meets w p fStepFor ((lemma32StepForSpec w stepCred KSetup KStep).withCost fun _ _ => 0))
    (hcb_eq : C.cb = copyBlockAddr (parCopyBase hdr C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ j.1)
    (hvh_eq : C.vh = bipViewAddr (parBaseV hdr C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ
      (parViewCap C.cfg.m C.cfg.Δ) j.1)
    (hCtx : Lemma32BatchCtxValid w
      ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs, j.1, tick, S, χ, ns⟩ hdr)
    (hInv : CopySlotInv C.G C.U C.χ_base baseABL j.1 tick S χ ns)
    (hhdr : Assn.list hdr (parBatchHdr hdr C.cfg.n C.cfg.m C.cfg.Δ uList.length mask
      C.α C.β kBaseA baseABL.length) h_hdr c_hdr)
    (hbaseAB_h : Assn.list (parBaseAB hdr) baseABL h_baseAB c_baseAB)
    (hxs_h : Assn.list (parTapeBase hdr C.cfg.m) xs h_xs c_xs)
    (huArr_h : Assn.list uArr (edgeNatList uList) h_uArr c_uArr)
    (hslot_h : copySlotMem (parCtrlBase hdr C.cfg.n C.cfg.m C.cfg.Δ)
      (parCopyBase hdr C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ j.1 S h_slot c_slot)
    (hview_h : bipView C.vh
      (BipViewCfg.sequential C.vh C.cfg.n C.cfg.m C.cfg.Δ (parViewCap C.cfg.m C.cfg.Δ))
      C.G C.χ_base χ C.missL0 ns h_view c_view)
    (hdisj_all :
      let hPre := ((((C.h_base.union h_hdr).union h_baseAB).union h_xs).union h_uArr).union
        (h_slot.union h_view)
      C.h_base.Disjoint h_hdr ∧
      (C.h_base.union h_hdr).Disjoint h_baseAB ∧
      ((C.h_base.union h_hdr).union h_baseAB).Disjoint h_xs ∧
      (((C.h_base.union h_hdr).union h_baseAB).union h_xs).Disjoint h_uArr ∧
      ((((C.h_base.union h_hdr).union h_baseAB).union h_xs).union h_uArr).Disjoint (h_slot.union h_view) ∧
      h_slot.Disjoint h_view ∧
      hPre.In mem ∧ hPre.AddrOk w)
    (hwords : WordsOk w (startState [C.bh, hdr, uArr, j.1, tick] mem pos))
    (hxs_len' : xs.length = parCopies C.cfg.n * (8 * (parBudget C.cfg.m C.cfg.Δ + 1)))
    (hxs_lt : ∀ x ∈ xs, x < 2 ^ b)
    (seqIdx : Fin (parBudget C.cfg.m C.cfg.Δ + 1) → Fin uList.length)
    (hex : tapeExtractSeq uList.length (tapeSlice xs hxs_len' hxs_lt j)
      (parBudget C.cfg.m C.cfg.Δ + 1) = some seqIdx)
    (htr : CopyTracksIso C hxs_len' hxs_lt j seqIdx (tapeExtractSeq_card_ge hex) mem S)
    (hrun : Runs w p ω (lemma32AdvanceCopy fStepWhile fStepForSetup fStepFor)
      (startState [C.bh, hdr, uArr, j.1, tick] mem pos) o st' k)
    (hslot'_h : copySlotMem (parCtrlBase hdr C.cfg.n C.cfg.m C.cfg.Δ)
      (parCopyBase hdr C.cfg.n C.cfg.m C.cfg.Δ) C.cfg.n C.cfg.m C.cfg.Δ j.1 S' h_slot' c_slot')
    (hslot'_in : h_slot'.In st'.mem) :
    CopyTracksIso C hxs_len' hxs_lt j seqIdx (tapeExtractSeq_card_ge hex) st'.mem S' := by
  let D : Lemma32CopyStepData :=
    ⟨C.cfg, C.G, C.χ_base, C.missL0, C.U, uList, mask, C.α, C.β, kBaseA, baseABL, xs, j.1, tick, S, χ, ns⟩
  obtain ⟨hd_bh, hd_bhab, hd_xs, hd_u, hd_sv, hd_slv, hin_pre, hok_pre⟩ := hdisj_all
  have hin_l1 := (Heap.in_union hd_sv).mp hin_pre
  have hin_slv := (Heap.in_union hd_slv).mp hin_l1.2
  have hin_u := (Heap.in_union hd_u).mp hin_l1.1
  have hin_xs := (Heap.in_union hd_xs).mp hin_u.1
  have hin_ab := (Heap.in_union hd_bhab).mp hin_xs.1
  have hin_bh := (Heap.in_union hd_bh).mp hin_ab.1
  have hok_l1 := Heap.addrOk_union.mp hok_pre
  have hok_slv := Heap.addrOk_union.mp hok_l1.2
  have hok_u := Heap.addrOk_union.mp hok_l1.1
  have hok_xs := Heap.addrOk_union.mp hok_u.1
  have hok_ab := Heap.addrOk_union.mp hok_xs.1
  have hok_bh := Heap.addrOk_union.mp hok_ab.1
  obtain ⟨hS_ph, hS_clk, hS_dp⟩ := copySlotMem_ctrl_vals hslot_h hin_slv.1
  obtain ⟨hS'_ph, _, hS'_dp⟩ := copySlotMem_ctrl_vals hslot'_h hslot'_in
  let ctrlBase := parCtrlBase hdr C.cfg.n C.cfg.m C.cfg.Δ
  let ctrl := ctrlBase + 8 * j.1
  have hhdr_len : (parBatchHdr hdr C.cfg.n C.cfg.m C.cfg.Δ uList.length mask C.α C.β kBaseA baseABL.length).length = 20 := rfl
  -- Atomic disjointnesses for `.forSetupPhase` and `.forPhase`
  have ⟨hd_l1_sl, hd_l1_v⟩ := Heap.disjoint_union_right.mp hd_sv
  have ⟨hd_bhx_sl, _⟩ := Heap.disjoint_union_left.mp hd_l1_sl
  have ⟨hd_bh_ab_sl, _⟩ := Heap.disjoint_union_left.mp hd_bhx_sl
  have ⟨hd_bh_sl, hd_ab_sl⟩ := Heap.disjoint_union_left.mp hd_bh_ab_sl
  have ⟨_, hd_h_sl⟩ := Heap.disjoint_union_left.mp hd_bh_sl
  have ⟨hd_bhx_v, _⟩ := Heap.disjoint_union_left.mp hd_l1_v
  have ⟨hd_bh_ab_v, _⟩ := Heap.disjoint_union_left.mp hd_bhx_v
  unfold lemma32AdvanceCopy at hrun
  let st0 := startState [C.bh, hdr, uArr, j.1, tick] mem pos
  obtain ⟨v5, _, hev5, r1, rfl⟩ := runs_seq_assign hrun
  have hv5 : v5 = ctrlBase := by
    have := eval_load_reg_const hev5
    have hm14 := mem_list_at hhdr hin_bh.2 (i := 14) (by rw [hhdr_len]; omega)
    simpa [st0, startState, parBatchHdr, hm14] using this
  subst v5; let st1 := { st0 with regs := Function.update st0.regs 5 ctrlBase }
  obtain ⟨v6, _, hev6, r2, rfl⟩ := runs_seq_assign r1
  have hv6 : v6 = ctrl := by
    have := eval_add_mul_const_reg hev6
    simpa [st1, st0, startState, ctrl] using this
  subst v6; let st2 := { st1 with regs := Function.update st1.regs 6 ctrl }
  obtain ⟨v7, _, hev7, r3, rfl⟩ := runs_seq_assign r2
  have hv7 : v7 = S.clock := by
    have := eval_load_reg_const hev7
    simpa [st2, st1, st0, startState, ctrl, ctrlBase, hS_clk] using this
  subst v7; let st3 := { st2 with regs := Function.update st2.regs 7 S.clock }
  obtain ⟨vc1, _, hevc1, hbr1, rfl⟩ := runs_cond_iff.mp r3
  have hvc1_iff : vc1 ≠ 0 ↔ S.clock = tick := by
    simpa [st3, st2, st1, st0, startState] using eval_eq_reg_iff hevc1
  by_cases hclk : S.clock = tick
  · have hvc1_ne : vc1 ≠ 0 := hvc1_iff.mpr hclk
    simp only [hvc1_ne, ↓reduceIte] at hbr1
    obtain ⟨v8, _, hev8, r4, rfl⟩ := runs_seq_assign hbr1
    have hv8 : v8 = S.phase.code := by
      have := eval_load_reg_eq hev8
      simpa [st3, st2, st1, st0, startState, ctrl, ctrlBase, hS_ph] using this
    subst v8; let st4 := { st3 with regs := Function.update st3.regs 8 S.phase.code }
    obtain ⟨vc2, _, hevc2, hbr2, rfl⟩ := runs_cond_iff.mp r4
    have hvc2_iff : vc2 ≠ 0 ↔ S.phase.code = 0 := by
      simpa [st4, st3, st2, st1, st0, startState] using eval_eq_const_iff hevc2
    cases hph : S.phase
    · -- `.whilePhase` (`code = 0`)
      have hvc2_ne : vc2 ≠ 0 := hvc2_iff.mpr (by simp [hph, CopyPhase.code])
      simp only [hvc2_ne, ↓reduceIte] at hbr2
      obtain ⟨vs1, body1, o1, sc1, k1, _, ha1, hp1, hb1, r5, rfl⟩ := runs_seq_call hbr2
      rw [hpSW] at hp1; cases hp1
      have hvs1 : vs1 = [C.bh, hdr, uArr, j.1, tick] := by
        simp [evalArgs, Expr.eval, startState] at ha1; exact ha1.symm
      subst vs1
      obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp r5
      have hb1' : Runs w p ω (lemma32StepWhile fDrawEdge C.P.fWhileStep fWhileFinish)
          (startState [C.bh, hdr, uArr, j.1, tick] mem pos) o1 sc1 k1 := hb1
      exact lemma32StepWhile_tracks_iso (st' := sc1) C hDE hpWF hcb_eq hvh_eq
        hCtx hInv hph hhdr hxs_h huArr_h hslot_h hview_h
        ⟨hd_bh, hd_bhab, hd_xs, hd_u, hd_sv, hd_slv, hin_pre, hok_pre⟩
        hwords hxs_len' hxs_lt seqIdx hex htr hb1' hslot'_h hslot'_in
    · -- `.forSetupPhase` (`code = 1`)
      have hvc2_z : vc2 = 0 := by
        by_contra hne; have := hvc2_iff.mp hne; simp [hph, CopyPhase.code] at this
      simp only [hvc2_z, ↓reduceIte] at hbr2
      obtain ⟨vc3, _, hevc3, hbr3, rfl⟩ := runs_cond_iff.mp hbr2
      have hvc3_iff : vc3 ≠ 0 ↔ S.phase.code = 1 := by
        simpa [st4, st3, st2, st1, st0, startState] using eval_eq_const_iff hevc3
      have hvc3_ne : vc3 ≠ 0 := hvc3_iff.mpr (by simp [hph, CopyPhase.code])
      simp only [hvc3_ne, ↓reduceIte] at hbr3
      obtain ⟨vs1, body1, o1, sc1, k1, _, ha1, hp1, hb1, r5, rfl⟩ := runs_seq_call hbr3
      have hvs1 : vs1 = [C.bh, hdr, j.1, tick] := by
        simp [evalArgs, Expr.eval, startState] at ha1; exact ha1.symm
      subst vs1
      let h_fs_own : Heap := (((C.h_base.union h_hdr).union h_baseAB).union h_slot).union h_view
      have hd_fs_parts :
          C.h_base.Disjoint h_hdr ∧
          (C.h_base.union h_hdr).Disjoint h_baseAB ∧
          ((C.h_base.union h_hdr).union h_baseAB).Disjoint h_slot ∧
          (((C.h_base.union h_hdr).union h_baseAB).union h_slot).Disjoint h_view :=
        ⟨hd_bh, hd_bhab, hd_bh_ab_sl, Heap.disjoint_union_left.mpr ⟨hd_bh_ab_v, hd_slv⟩⟩
      have hin_fs_own : h_fs_own.In mem :=
        (Heap.in_union hd_fs_parts.2.2.2).mpr
          ⟨(Heap.in_union hd_fs_parts.2.2.1).mpr
            ⟨(Heap.in_union hd_fs_parts.2.1).mpr
              ⟨(Heap.in_union hd_fs_parts.1).mpr ⟨hin_bh.1, hin_bh.2⟩, hin_ab.2⟩,
             hin_slv.1⟩,
           hin_slv.2⟩
      have hok_fs_own : h_fs_own.AddrOk w :=
        Heap.addrOk_union.mpr
          ⟨Heap.addrOk_union.mpr
            ⟨Heap.addrOk_union.mpr ⟨Heap.addrOk_union.mpr ⟨hok_bh.1, hok_bh.2⟩, hok_ab.2⟩,
             hok_slv.1⟩,
           hok_slv.2⟩
      have hwords1 : WordsOk w (startState [C.bh, hdr, j.1, tick] mem pos) :=
        wordsOk_startState (fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · simpa [st0, startState] using hwords.1 0
          · simpa [st0, startState] using hwords.1 1
          · simpa [st0, startState] using hwords.1 3
          · simpa [st0, startState] using hwords.1 4) hwords.2
      have hpre_fs : ((lemma32StepForSetupPinSpec w stepCred KSetup KStep C.h_base).withCost fun _ _ => 0).pre
          D [C.bh, hdr, j.1, tick] h_fs_own
          ((copySlotPot stepCred KSetup KStep C.cfg.n C.cfg.m C.cfg.Δ j.1 S : ℤ) + 0 + 0 + 0 + c_slot + c_view + 0) := by
        refine ⟨h_fs_own, Heap.empty, _, 0, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, ⟨rfl, rfl⟩⟩
        simp only [lemma32StepForSetupPinSpec, Assn.iSup_apply]
        refine ⟨C.bh, hdr, (((C.h_base.union h_hdr).union h_baseAB).union h_slot), h_view, _, c_view,
          hd_fs_parts.2.2.2, rfl, rfl, ?_, hvh_eq ▸ hview_h⟩
        refine ⟨((C.h_base.union h_hdr).union h_baseAB), h_slot, _, c_slot,
          hd_fs_parts.2.2.1, rfl, rfl, ?_, hslot_h⟩
        refine ⟨C.h_base.union h_hdr, h_baseAB, _, 0, hd_fs_parts.2.1, rfl, rfl, ?_,
          by rw [← zeroCredit_list _ _ _ _ hbaseAB_h]; exact hbaseAB_h⟩
        refine ⟨C.h_base, h_hdr, _, 0, hd_fs_parts.1, rfl, rfl, ?_,
          by rw [← zeroCredit_list _ _ _ _ hhdr]; exact hhdr⟩
        refine ⟨Heap.empty, C.h_base, _, 0, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl,
          ?_, rfl, C.h_base_ok⟩
        rw [Assn.pure_mul_apply]
        exact ⟨⟨rfl, hCtx, hph, hclk, hInv⟩, rfl, rfl⟩
      obtain ⟨h_fs', _, hpost_fs, _, hin_fs', hok_fs', hw_fs', _⟩ :=
        Meets.run_step hFS hp1 hpre_fs (Heap.disjoint_empty_right _)
          (by rwa [Heap.union_empty]) hok_fs_own hwords1 hb1
      obtain ⟨h_fsm, _, _, _, hd_fsgc, rfl, _, h_fsm', _⟩ := hpost_fs
      have hin_fs_m : h_fsm.In sc1.mem := by
        rw [Heap.union_empty] at hin_fs'; exact ((Heap.in_union hd_fsgc).mp hin_fs').1
      have hok_fsm : h_fsm.AddrOk w := (Heap.addrOk_union.mp hok_fs').1
      simp only [lemma32StepForSetupPinSpec, Spec.withCost, Assn.iSup_apply] at h_fsm'
      obtain ⟨bh1, hdr1, S1, h_fs5⟩ := h_fsm'
      obtain ⟨h_fs4, h_view1, _, _, hd_fs4v, rfl, _, h_fs4', _⟩ := h_fs5
      obtain ⟨h_fs3, h_slot1, _, c_slot1, hd_fs3s, rfl, _, h_fs3', h_slot1'⟩ := h_fs4'
      obtain ⟨h_fs2, _, _, _, hd_fs2a, rfl, _, h_fs2', _⟩ := h_fs3'
      obtain ⟨h_fs1, h_hdr1, _, _, hd_fs1h, rfl, _, h_fs1', h_hdr1'⟩ := h_fs2'
      obtain ⟨h_fs0, _, _, _, _, rfl, _, h_fs0', _, _⟩ := h_fs1'
      obtain ⟨⟨hargs1, _, hph1, hInv1⟩, _⟩ := Assn.pure_mul_apply.mp h_fs0'
      injection hargs1 with hbh1_eq ha1'; injection ha1' with hhdr1_eq _; subst hbh1_eq hhdr1_eq
      have hin_fs4 := (Heap.in_union hd_fs4v).mp hin_fs_m
      have hin_fs3 := (Heap.in_union hd_fs3s).mp hin_fs4.1
      have hin_fs2 := (Heap.in_union hd_fs2a).mp hin_fs3.1
      have hin_fs1 := (Heap.in_union hd_fs1h).mp hin_fs2.1
      obtain ⟨hS1_ph, hS1_clk, _⟩ := copySlotMem_ctrl_vals h_slot1' hin_fs3.2
      let st5 := { sc1 with regs := Function.update st4.regs 9 o1.value }
      obtain ⟨v10, _, hev10, r6, rfl⟩ := runs_seq_assign r5
      have hv10 : v10 = S1.clock := by
        have := eval_load_reg_const hev10
        have hreg : st5.regs 6 = ctrl := by simp [st5, st4, st3, st2]
        rw [hreg] at this
        dsimp only [st5, ctrl, ctrlBase] at this
        rw [hS1_clk] at this
        exact this
      subst v10; let st6 := { st5 with regs := Function.update st5.regs 10 S1.clock }
      obtain ⟨vc4, _, hevc4, hbr4, rfl⟩ := runs_cond_iff.mp r6
      have hvc4_iff : vc4 ≠ 0 ↔ S1.clock = tick := by
        simpa [st6, st5, st4, st3, st2, st1, st0, startState] using eval_eq_reg_iff hevc4
      by_cases hclk2 : S1.clock = tick
      · have hvc4_ne : vc4 ≠ 0 := hvc4_iff.mpr hclk2
        simp only [hvc4_ne, ↓reduceIte] at hbr4
        obtain ⟨vs2, body2, o2, sc2, k2, _, ha2, hp2, hb2, r7, rfl⟩ := runs_seq_call hbr4
        have hvs2 : vs2 = [hdr, j.1, tick] := by
          simp [evalArgs, Expr.eval, startState] at ha2; exact ha2.symm
        subst vs2
        obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp r7
        let D1 : Lemma32CopyStepData := { D with S := S1 }
        have hCtx1 : Lemma32BatchCtxValid w D1 hdr :=
          ⟨hCtx.bip, hCtx.Δ_ge, hCtx.Δ_le_m, hCtx.u_match, hCtx.u_nodup, hCtx.u_finset,
           hCtx.u_pos, hCtx.u_le_m, hCtx.α_in, hCtx.β_in, hCtx.αβ, hCtx.baseAB,
           hCtx.baseAB_le_B, hCtx.xs_len, hCtx.j_lt, hCtx.tick_ge, hCtx.tick_lt,
           hCtx.wb, hCtx.scr_end⟩
        have hd_hdr1_sl1 : h_hdr1.Disjoint h_slot1 :=
          (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_fs3s).1).2
        have hin_sf_own : (h_hdr1.union h_slot1).In sc1.mem :=
          (Heap.in_union hd_hdr1_sl1).mpr ⟨hin_fs1.2, hin_fs3.2⟩
        have hok_fs4 := Heap.addrOk_union.mp hok_fsm
        have hok_fs3 := Heap.addrOk_union.mp hok_fs4.1
        have hok_fs2 := Heap.addrOk_union.mp hok_fs3.1
        have hok_fs1 := Heap.addrOk_union.mp hok_fs2.1
        have hok_sf_own : (h_hdr1.union h_slot1).AddrOk w :=
          Heap.addrOk_union.mpr ⟨hok_fs1.2, hok_fs3.2⟩
        have hwords2 : WordsOk w (startState [hdr, j.1, tick] sc1.mem sc1.pos) :=
          wordsOk_startState (fun v hv => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · simpa [st0, startState] using hwords.1 1
            · simpa [st0, startState] using hwords.1 3
            · simpa [st0, startState] using hwords.1 4) hw_fs'.2
        have hpre_sf : ((lemma32StepForSpec w stepCred KSetup KStep).withCost fun _ _ => 0).pre
            D1 [hdr, j.1, tick] (h_hdr1.union h_slot1)
            ((copySlotPot stepCred KSetup KStep C.cfg.n C.cfg.m C.cfg.Δ j.1 S1 : ℤ) + 0 + c_slot1 + 0) := by
          refine ⟨h_hdr1.union h_slot1, Heap.empty, _, 0, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, ⟨rfl, rfl⟩⟩
          simp only [lemma32StepForSpec, Assn.iSup_apply]
          refine ⟨hdr, h_hdr1, h_slot1, _, c_slot1, hd_hdr1_sl1, rfl, rfl, ?_, h_slot1'⟩
          refine ⟨Heap.empty, h_hdr1, _, 0, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl,
            ?_, by rw [← zeroCredit_list _ _ _ _ h_hdr1']; exact h_hdr1'⟩
          rw [Assn.pure_mul_apply]
          exact ⟨⟨rfl, hCtx1, hph1, hclk2, hInv1⟩, rfl, rfl⟩
        obtain ⟨h_sf', _, hpost_sf, _, hin_sf', _, _, _⟩ :=
          Meets.run_step hSF hp2 hpre_sf (Heap.disjoint_empty_right _)
            (by rwa [Heap.union_empty]) hok_sf_own hwords2 hb2
        obtain ⟨h_sfm, _, _, _, hd_sfgc, rfl, _, h_sfm', _⟩ := hpost_sf
        have hin_sfm : h_sfm.In sc2.mem := by
          rw [Heap.union_empty] at hin_sf'; exact ((Heap.in_union hd_sfgc).mp hin_sf').1
        simp only [lemma32StepForSpec, Spec.withCost, Assn.iSup_apply] at h_sfm'
        obtain ⟨hdr2, S2, h_sf2⟩ := h_sfm'
        obtain ⟨h_sf1, h_slot2, _, _, hd_sf2s, rfl, _, h_sf1', h_slot2'⟩ := h_sf2
        obtain ⟨h_sf0, _, _, _, _, rfl, _, h_sf0', _⟩ := h_sf1'
        obtain ⟨⟨hargs2, _, hph2, _, _⟩, _⟩ := Assn.pure_mul_apply.mp h_sf0'
        injection hargs2 with hhdr2_eq _; subst hhdr2_eq
        have hin_slot2 : h_slot2.In sc2.mem := ((Heap.in_union hd_sf2s).mp hin_sfm).2
        obtain ⟨hS2_ph, _, _⟩ := copySlotMem_ctrl_vals h_slot2' hin_slot2
        have hph_S' : S'.phase = .forPhase :=
          copyPhase_eq_of_code (by rw [← hS'_ph, hS2_ph, hph2])
        exact ⟨by rw [hph_S']; decide, fun h => by rw [hph_S'] at h; cases h⟩
      · have hvc4_z : vc4 = 0 := by by_contra hne; exact hclk2 (hvc4_iff.mp hne)
        simp only [hvc4_z, ↓reduceIte] at hbr4
        obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp hbr4
        have hph_S' : S'.phase = .forPhase :=
          copyPhase_eq_of_code (by rw [← hS'_ph, hS1_ph, hph1])
        exact ⟨by rw [hph_S']; decide, fun h => by rw [hph_S'] at h; cases h⟩
    · -- `.forPhase` (`code = 2`)
      have hvc2_z : vc2 = 0 := by
        by_contra hne; have := hvc2_iff.mp hne; simp [hph, CopyPhase.code] at this
      simp only [hvc2_z, ↓reduceIte] at hbr2
      obtain ⟨vc3, _, hevc3, hbr3, rfl⟩ := runs_cond_iff.mp hbr2
      have hvc3_iff : vc3 ≠ 0 ↔ S.phase.code = 1 := by
        simpa [st4, st3, st2, st1, st0, startState] using eval_eq_const_iff hevc3
      have hvc3_z : vc3 = 0 := by
        by_contra hne; have := hvc3_iff.mp hne; simp [hph, CopyPhase.code] at this
      simp only [hvc3_z, ↓reduceIte] at hbr3
      obtain ⟨vc4, _, hevc4, hbr4, rfl⟩ := runs_cond_iff.mp hbr3
      have hvc4_iff : vc4 ≠ 0 ↔ S.phase.code = 2 := by
        simpa [st4, st3, st2, st1, st0, startState] using eval_eq_const_iff hevc4
      have hvc4_ne : vc4 ≠ 0 := hvc4_iff.mpr (by simp [hph, CopyPhase.code])
      simp only [hvc4_ne, ↓reduceIte] at hbr4
      obtain ⟨vs1, body1, o1, sc1, k1, _, ha1, hp1, hb1, r5, rfl⟩ := runs_seq_call hbr4
      have hvs1 : vs1 = [hdr, j.1, tick] := by
        simp [evalArgs, Expr.eval, startState] at ha1; exact ha1.symm
      subst vs1
      obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp r5
      have hin_sf_own : (h_hdr.union h_slot).In mem :=
        (Heap.in_union hd_h_sl).mpr ⟨hin_bh.2, hin_slv.1⟩
      have hok_sf_own : (h_hdr.union h_slot).AddrOk w :=
        Heap.addrOk_union.mpr ⟨hok_bh.2, hok_slv.1⟩
      have hwords1 : WordsOk w (startState [hdr, j.1, tick] mem pos) :=
        wordsOk_startState (fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · simpa [st0, startState] using hwords.1 1
          · simpa [st0, startState] using hwords.1 3
          · simpa [st0, startState] using hwords.1 4) hwords.2
      have hpre_sf : ((lemma32StepForSpec w stepCred KSetup KStep).withCost fun _ _ => 0).pre
          D [hdr, j.1, tick] (h_hdr.union h_slot)
          ((copySlotPot stepCred KSetup KStep C.cfg.n C.cfg.m C.cfg.Δ j.1 S : ℤ) + 0 + c_slot + 0) := by
        refine ⟨h_hdr.union h_slot, Heap.empty, _, 0, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, ⟨rfl, rfl⟩⟩
        simp only [lemma32StepForSpec, Assn.iSup_apply]
        refine ⟨hdr, h_hdr, h_slot, _, c_slot, hd_h_sl, rfl, rfl, ?_, hslot_h⟩
        refine ⟨Heap.empty, h_hdr, _, 0, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl,
          ?_, by rw [← zeroCredit_list _ _ _ _ hhdr]; exact hhdr⟩
        rw [Assn.pure_mul_apply]
        exact ⟨⟨rfl, hCtx, hph, hclk, hInv⟩, rfl, rfl⟩
      obtain ⟨h_sf', _, hpost_sf, _, hin_sf', _, _, _⟩ :=
        Meets.run_step hSF hp1 hpre_sf (Heap.disjoint_empty_right _)
          (by rwa [Heap.union_empty]) hok_sf_own hwords1 hb1
      obtain ⟨h_sfm, _, _, _, hd_sfgc, rfl, _, h_sfm', _⟩ := hpost_sf
      have hin_sfm : h_sfm.In sc1.mem := by
        rw [Heap.union_empty] at hin_sf'; exact ((Heap.in_union hd_sfgc).mp hin_sf').1
      simp only [lemma32StepForSpec, Spec.withCost, Assn.iSup_apply] at h_sfm'
      obtain ⟨hdr2, S2, h_sf2⟩ := h_sfm'
      obtain ⟨h_sf1, h_slot2, _, _, hd_sf2s, rfl, _, h_sf1', h_slot2'⟩ := h_sf2
      obtain ⟨h_sf0, _, _, _, _, rfl, _, h_sf0', _⟩ := h_sf1'
      obtain ⟨⟨hargs2, _, hph2, _, _⟩, _⟩ := Assn.pure_mul_apply.mp h_sf0'
      injection hargs2 with hhdr2_eq _; subst hhdr2_eq
      have hin_slot2 : h_slot2.In sc1.mem := ((Heap.in_union hd_sf2s).mp hin_sfm).2
      obtain ⟨hS2_ph, _, _⟩ := copySlotMem_ctrl_vals h_slot2' hin_slot2
      have hph_S' : S'.phase = .forPhase :=
        copyPhase_eq_of_code (by rw [← hS'_ph, hS2_ph, hph2])
      exact ⟨by rw [hph_S']; decide, fun h => by rw [hph_S'] at h; cases h⟩
    · exact absurd hph htr.1
  · -- `S.clock ≠ tick`: returns `0` with `st'.mem = mem`
    have hvc1_z : vc1 = 0 := by by_contra hne; exact hclk (hvc1_iff.mp hne)
    simp only [hvc1_z, ↓reduceIte] at hbr1
    obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp hbr1
    have hmem_eq : st3.mem = mem := rfl
    have hph_eq : S'.phase = S.phase := copyPhase_eq_of_code (by rw [← hS'_ph, hmem_eq, hS_ph])
    have hdp_eq : S'.drawPos = S.drawPos := by rw [← hS'_dp, hmem_eq, hS_dp]
    refine ⟨by rw [hph_eq]; exact htr.1, fun hph => ?_⟩
    obtain ⟨d, hd, snap, hdp, hst, htm, hag⟩ := htr.2 (hph_eq ▸ hph)
    exact ⟨d, hd, snap, hdp_eq.trans hdp, hst, htm, hag⟩

end Sec3

end Vizing
