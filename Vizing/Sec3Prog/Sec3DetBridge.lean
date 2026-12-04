module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.ProbLoop
public import Vizing.Sec3Prog.Sec3Prob
public import Vizing.Sec3Prog.Sec3RandTape
public import Vizing.Sec3Prog.BipColorDef
public import Vizing.Sec3Prog.Alg1ModelBridge

/-!
# Determinism, memoryless random-word draws, matching choices, and copy-loop amplification

Provides the core deterministic and probabilistic bridges used by Lemma 3.2:

* `ClosedNoRand`, `exec_noRand_congr`, `Runs.noRand_congr`: any statement whose reachable
  procedures contain no `rand` produces the exact same `(o, st', k)` for all bit tapes `ω` and
  never changes `st.pos`.
* `drawRandWord`: memoryless WordRAM procedure `r := rand; r := r & mask; return r`, with exact
  operational semantics `runs_drawRandWord` (`st'.mem = st.mem`, `st'.pos = st.pos + w`, return
  value `readWord ω st.pos b`) and all-`ω` specification `drawRandWord_meets`.
* `mkMatchingChoices`: because `U` is a matching and `G` is loopless, all endpoints `{u_e, v_e}`
  of edges `e ∈ U` are pairwise distinct, so any per-edge missing-color oracle `missPair : Fin m → ℕ × ℕ`
  induces a valid `BipExtChoices G Δ` matching `orient` and `missPair` on every uncolored `e ∈ U`.
-/

@[expose] public section

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### 1. Bit-tape independence and `pos`-preservation for `NoRand` subprograms -/

/-- A subset `P : ℕ → Prop` of procedure indices in `p` is closed under calls and uses no `rand`. -/
def ClosedNoRand (p : Program) (P : ℕ → Prop) : Prop :=
  ∀ i, P i → ∀ body, p.procs[i]? = some body → body.NoRand ∧ ∀ j, body.Calls j → P j

theorem exec_noRand_congr {w : ℕ} {p : Program} {P : ℕ → Prop} (hcl : ClosedNoRand p P) :
    ∀ (fuel : ℕ) (ω₁ ω₂ : ℕ → Bool) (s : Stmt) (st : State) (o : Outcome) (st' : State) (k : ℕ),
      s.NoRand → (∀ j, s.Calls j → P j) →
      exec w p ω₁ fuel s st = some (o, st', k) →
      exec w p ω₂ fuel s st = some (o, st', k) ∧ st'.pos = st.pos
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [exec] at h
  | fuel + 1, ω₁, ω₂, s, st, o, st', k, hnr, hcalls, h => by
    cases s with
    | nop =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | assign r e =>
      simp only [exec] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | store a e =>
      simp only [exec] at h ⊢
      cases ha : a.eval w st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.eval w st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he, Option.some.injEq, Prod.mk.injEq] at h ⊢
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | rand r =>
      simp [Stmt.NoRand] at hnr
    | ret e =>
      simp only [exec] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | seq s₁ s₂ =>
      simp only [Stmt.NoRand] at hnr
      have hc1 : ∀ j, s₁.Calls j → P j := fun j hj => hcalls j (Or.inl hj)
      have hc2 : ∀ j, s₂.Calls j → P j := fun j hj => hcalls j (Or.inr hj)
      simp only [exec] at h ⊢
      cases h1 : exec w p ω₁ fuel s₁ st with
      | none => simp [h1] at h
      | some r1 =>
        rcases r1 with ⟨o₁, st₁, c₁⟩
        obtain ⟨h1', hpos1⟩ := exec_noRand_congr hcl fuel ω₁ ω₂ s₁ st o₁ st₁ c₁ hnr.1 hc1 h1
        simp only [h1] at h
        simp only [h1']
        cases o₁ with
        | returned v =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨⟨rfl, rfl, rfl⟩, hpos1⟩
        | normal =>
          cases h2 : exec w p ω₁ fuel s₂ st₁ with
          | none => simp [h2] at h
          | some r2 =>
            rcases r2 with ⟨o₂, st₂, c₂⟩
            obtain ⟨h2', hpos2⟩ := exec_noRand_congr hcl fuel ω₁ ω₂ s₂ st₁ o₂ st₂ c₂ hnr.2 hc2 h2
            simp only [h2] at h
            simp only [h2']
            simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl, rfl⟩
            exact ⟨⟨rfl, rfl, rfl⟩, hpos2.trans hpos1⟩
    | cond e s₁ s₂ =>
      simp only [Stmt.NoRand] at hnr
      have hc1 : ∀ j, s₁.Calls j → P j := fun j hj => hcalls j (Or.inl hj)
      have hc2 : ∀ j, s₂.Calls j → P j := fun j hj => hcalls j (Or.inr hj)
      simp only [exec] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        rw [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte] at h ⊢
          cases h2 : exec w p ω₁ fuel s₂ st with
          | none => simp [h2] at h
          | some r2 =>
            rcases r2 with ⟨o₂, st₂, c₂⟩
            obtain ⟨h2', hpos2⟩ := exec_noRand_congr hcl fuel ω₁ ω₂ s₂ st o₂ st₂ c₂ hnr.2 hc2 h2
            rw [h2] at h
            rw [h2']
            simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl, rfl⟩
            exact ⟨⟨rfl, rfl, rfl⟩, hpos2⟩
        · simp only [hv, ↓reduceIte] at h ⊢
          cases h1 : exec w p ω₁ fuel s₁ st with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨o₁, st₁, c₁⟩
            obtain ⟨h1', hpos1⟩ := exec_noRand_congr hcl fuel ω₁ ω₂ s₁ st o₁ st₁ c₁ hnr.1 hc1 h1
            rw [h1] at h
            rw [h1']
            simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl, rfl⟩
            exact ⟨⟨rfl, rfl, rfl⟩, hpos1⟩
    | loop e body =>
      simp only [Stmt.NoRand] at hnr
      have hcb : ∀ j, body.Calls j → P j := fun j hj => hcalls j hj
      simp only [exec] at h ⊢
      cases he : e.eval w st with
      | none => simp [he] at h
      | some v =>
        rw [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        · simp only [hv, ↓reduceIte] at h ⊢
          cases hb : exec w p ω₁ fuel body st with
          | none => simp [hb] at h
          | some rb =>
            rcases rb with ⟨ob, stb, cb⟩
            obtain ⟨hb', hposb⟩ := exec_noRand_congr hcl fuel ω₁ ω₂ body st ob stb cb hnr hcb hb
            simp only [hb] at h
            simp only [hb']
            cases ob with
            | returned rv =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
              rcases h with ⟨rfl, rfl, rfl⟩
              exact ⟨⟨rfl, rfl, rfl⟩, hposb⟩
            | normal =>
              cases hl : exec w p ω₁ fuel (.loop e body) stb with
              | none => simp [hl] at h
              | some rl =>
                rcases rl with ⟨ol, stl, cl⟩
                obtain ⟨hl', hposl⟩ :=
                  exec_noRand_congr hcl fuel ω₁ ω₂ (.loop e body) stb ol stl cl hnr hcalls hl
                simp only [hl] at h
                simp only [hl']
                simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
                rcases h with ⟨rfl, rfl, rfl⟩
                exact ⟨⟨rfl, rfl, rfl⟩, hposl.trans hposb⟩
    | call r g args =>
      have hPg : P g := hcalls g rfl
      simp only [exec] at h ⊢
      cases ha : evalArgs w st args with
      | none => simp [ha] at h
      | some vs =>
        cases hp : p.procs[g]? with
        | none => simp [ha, hp] at h
        | some body =>
          obtain ⟨hbnr, hbc⟩ := hcl g hPg body hp
          simp only [ha, hp] at h ⊢
          let stCall : State := { mem := st.mem, regs := fun i => vs.getD i 0, pos := st.pos }
          cases hb : exec w p ω₁ fuel body stCall with
          | none =>
            have hb' : exec w p ω₁ fuel body { mem := st.mem, regs := fun i => vs[i]?.getD 0, pos := st.pos } = none := hb
            simp [hb'] at h
          | some rb =>
            rcases rb with ⟨ob, stb, cb⟩
            obtain ⟨hb', hposb⟩ :=
              exec_noRand_congr hcl fuel ω₁ ω₂ body stCall ob stb cb hbnr hbc hb
            have hb1 : exec w p ω₁ fuel body { mem := st.mem, regs := fun i => vs.getD i 0, pos := st.pos } = some (ob, stb, cb) := hb
            rw [hb1] at h
            have hb2 : exec w p ω₂ fuel body { mem := st.mem, regs := fun i => vs.getD i 0, pos := st.pos } = some (ob, stb, cb) := hb'
            rw [hb2]
            simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl, rfl⟩
            exact ⟨⟨rfl, rfl, rfl⟩, hposb⟩

theorem Runs.noRand_congr {w : ℕ} {p : Program} {P : ℕ → Prop} (hcl : ClosedNoRand p P)
    {ω₁ ω₂ : ℕ → Bool} {s : Stmt} {st : State} {o : Outcome} {st' : State} {k : ℕ}
    (hnr : s.NoRand) (hcalls : ∀ j, s.Calls j → P j)
    (h : Runs w p ω₁ s st o st' k) :
    Runs w p ω₂ s st o st' k ∧ st'.pos = st.pos := by
  rcases h with ⟨fuel, hfuel⟩
  obtain ⟨h2, hpos⟩ := exec_noRand_congr hcl fuel ω₁ ω₂ s st o st' k hnr hcalls hfuel
  exact ⟨⟨fuel, h2⟩, hpos⟩

/-! ### 2. Memoryless random-word draw (`drawRandWord`) -/

/-- Draw one uniform random word masked with `mask` (`r := rand(); r := r &&& mask; return r`).
Uses zero memory (`st'.mem = st.mem`) and advances `st.pos` by `w`. -/
wram_def drawRandWord (mask) {
  r := rand()
  r := r &&& mask
  return r
}

/-- Exact operational semantics of `drawRandWord` with `mask = 2 ^ b - 1` (`b ≤ w`):
halts in `9` steps with return value `readWord ω pos b`, unchanged memory `mem`, and `pos + w`. -/
theorem runs_drawRandWord {w b : ℕ} {p : Program} {ω : ℕ → Bool}
    (hb : b ≤ w) (mem : ℕ → ℕ) (pos : ℕ) :
    Runs w p ω drawRandWord (startState [2 ^ b - 1] mem pos)
      (.returned (readWord ω pos b))
      { regs := Function.update (Function.update (argRegs [2 ^ b - 1]) 1 (readWord ω pos w)) 1
          (readWord ω pos b),
        mem := mem, pos := pos + w } 9 := by
  have hval_lt : readWord ω pos b < 2 ^ w :=
    lt_of_lt_of_le (readWord_lt ω pos b) (Nat.pow_le_pow_right (by norm_num) hb)
  have h1 : Runs w p ω (.rand 1) (startState [2 ^ b - 1] mem pos) .normal
      { regs := Function.update (argRegs [2 ^ b - 1]) 1 (readWord ω pos w),
        mem := mem, pos := pos + w } 1 :=
    runs_rand_iff.mpr ⟨rfl, rfl, rfl⟩
  have h2 : Runs w p ω (.assign 1 (.bin .and (.reg 1) (.reg 0)))
      { regs := Function.update (argRegs [2 ^ b - 1]) 1 (readWord ω pos w),
        mem := mem, pos := pos + w } .normal
      { regs := Function.update (Function.update (argRegs [2 ^ b - 1]) 1 (readWord ω pos w)) 1
          (readWord ω pos b),
        mem := mem, pos := pos + w } 4 := by
    refine runs_assign_iff.mpr ⟨readWord ω pos b, ?_, rfl, rfl, by simp [Expr.size]⟩
    simp [Expr.eval, Function.update, argRegs, BinOp.eval, readWord_and_mask ω pos hb, hval_lt]
  have h3 : Runs w p ω (.ret (.reg 1))
      { regs := Function.update (Function.update (argRegs [2 ^ b - 1]) 1 (readWord ω pos w)) 1
          (readWord ω pos b),
        mem := mem, pos := pos + w }
      (.returned (readWord ω pos b))
      { regs := Function.update (Function.update (argRegs [2 ^ b - 1]) 1 (readWord ω pos w)) 1
          (readWord ω pos b),
        mem := mem, pos := pos + w } 2 := by
    refine runs_ret_iff.mpr ⟨readWord ω pos b, ?_, rfl, rfl, by simp [Expr.size]⟩
    simp [Expr.eval, Function.update]
  have h23 : Runs w p ω (.seq (.assign 1 (.bin .and (.reg 1) (.reg 0))) (.ret (.reg 1)))
      { regs := Function.update (argRegs [2 ^ b - 1]) 1 (readWord ω pos w),
        mem := mem, pos := pos + w }
      (.returned (readWord ω pos b))
      { regs := Function.update (Function.update (argRegs [2 ^ b - 1]) 1 (readWord ω pos w)) 1
          (readWord ω pos b),
        mem := mem, pos := pos + w } 7 :=
    runs_seq_iff.mpr (Or.inr ⟨_, 4, 2, h2, h3, rfl⟩)
  exact runs_seq_iff.mpr (Or.inr ⟨_, 1, 7, h1, h23, rfl⟩)

def drawRandWordSpec (w : ℕ) : Spec ℕ where
  pre b args := ⌜args = [2 ^ b - 1] ∧ b ≤ w⌝
  post b args v := ⌜args = [2 ^ b - 1] ∧ v < 2 ^ b⌝

theorem drawRandWord_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some drawRandWord) :
    Meets w p f ((drawRandWordSpec w).withCost fun _ _ => 15) := by
  refine ⟨drawRandWord, hp, fun b args st ω h hf c hpre hd hin hok hw => ?_⟩
  obtain ⟨hρ, hRest⟩ := Assn.pure_mul_apply.mp hpre
  simp only [Spec.withCost, drawRandWordSpec] at hRest
  obtain ⟨⟨rfl, hb⟩, hCred⟩ := Assn.pure_mul_apply.mp hRest
  obtain ⟨hEmpty, hc⟩ := hCred
  have hrun := runs_drawRandWord (w := w) (p := p) (ω := ω) hb st.mem st.pos
  have hst_eq : startState [2 ^ b - 1] st.mem st.pos = st := by
    cases st; simp [startState] at hρ ⊢; exact hρ.symm
  rw [hst_eq] at hrun
  refine ⟨.returned (readWord ω st.pos b), _, 9, Heap.empty, c - 9, hrun, ?_,
    Heap.disjoint_empty_left hf, ?_, Heap.addrOk_empty w, by omega⟩
  · refine ⟨Heap.empty, Heap.empty, 0, c - 9, Heap.disjoint_empty_left _, (Heap.empty_union _).symm,
      (zero_add _).symm, ?_, ?_⟩
    · exact Assn.pure_apply.mpr ⟨⟨rfl, readWord_lt ω st.pos b⟩, rfl, rfl⟩
    · show 0 ≤ c - 9
      omega
  · rw [Heap.empty_union]
    exact ((Heap.in_union hd).mp hin).2

/-! ### 3. Constructing `BipExtChoices` from a per-edge missing-color oracle on a matching `U` -/

/-- Given a loopless graph `G` with endpoint representation `BipGraphRep G uArr vArr`, a matching
`U`, a partial coloring `χ`, and a per-edge missing-color pair `missPair : Fin m → ℕ × ℕ` that
returns valid missing colors at the endpoints of every uncolored edge `e ∈ U`, there exists
`ch : BipExtChoices G Δ` whose `orient` is `(uArr[e], vArr[e])` and whose `pickMiss χ` returns
`missPair e` on the endpoints of every uncolored `e ∈ U`. -/
theorem exists_matchingChoices {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {uArr vArr : List ℕ} (hrep : BipGraphRep G uArr vArr)
    {U : Finset (Fin m)} (hU : G.IsMatching U)
    {χ : Fin m → Option ℕ}
    (missPair : Fin m → ℕ × ℕ)
    (hmiss : ∀ e ∈ U, χ e = none →
      ∀ (hu : uArr.getD e.1 0 < n) (hv : vArr.getD e.1 0 < n),
        (missPair e).1 ∈ G.miss Δ χ ⟨uArr.getD e.1 0, hu⟩ ∧
        (missPair e).2 ∈ G.miss Δ χ ⟨vArr.getD e.1 0, hv⟩) :
    ∃ ch : BipExtChoices G Δ,
      (∀ e : Fin m, ∃ hu : uArr.getD e.1 0 < n, ∃ hv : vArr.getD e.1 0 < n,
        ch.orient e = (⟨uArr.getD e.1 0, hu⟩, ⟨vArr.getD e.1 0, hv⟩)) ∧
      (∀ e ∈ U, χ e = none →
        ch.pickMiss χ (ch.orient e).1 = (missPair e).1 ∧
        ch.pickMiss χ (ch.orient e).2 = (missPair e).2) := by
  classical
  obtain ⟨ch₀⟩ := exists_bipExtChoices G Δ
  let orientFn : Fin m → Fin n × Fin n := fun e =>
    let h := hrep.ends_eq e
    (⟨uArr.getD e.1 0, h.choose⟩, ⟨vArr.getD e.1 0, h.choose_spec.choose⟩)
  have horient_spec : ∀ e ∈ G.edges, G.ends e = s((orientFn e).1, (orientFn e).2) := fun e _ =>
    (hrep.ends_eq e).choose_spec.choose_spec
  let pickMissFn : (Fin m → Option ℕ) → Fin n → ℕ := fun χ' w =>
    if h1 : ∃ e ∈ U, χ e = none ∧ (orientFn e).1 = w ∧ χ' = χ then
      (missPair h1.choose).1
    else if h2 : ∃ e ∈ U, χ e = none ∧ (orientFn e).2 = w ∧ χ' = χ then
      (missPair h2.choose).2
    else
      ch₀.pickMiss χ' w
  have hpickMiss_mem : ∀ χ' w, (G.miss Δ χ' w).Nonempty → pickMissFn χ' w ∈ G.miss Δ χ' w := by
    intro χ' w hne
    dsimp only [pickMissFn]
    split_ifs with h1 h2
    · set e₀ := h1.choose
      obtain ⟨heU, hun, hwu, hχ'⟩ := h1.choose_spec
      rw [hχ', ← hwu]
      exact (hmiss e₀ heU hun (hrep.ends_eq e₀).choose (hrep.ends_eq e₀).choose_spec.choose).1
    · set e₀ := h2.choose
      obtain ⟨heU, hun, hwv, hχ'⟩ := h2.choose_spec
      rw [hχ', ← hwv]
      exact (hmiss e₀ heU hun (hrep.ends_eq e₀).choose (hrep.ends_eq e₀).choose_spec.choose).2
    · exact ch₀.pickMiss_mem χ' w hne
  refine ⟨⟨orientFn, horient_spec, pickMissFn, hpickMiss_mem, ch₀.pickPhi, ch₀.pickPhi_mem⟩,
    fun e => ⟨(hrep.ends_eq e).choose, (hrep.ends_eq e).choose_spec.choose, rfl⟩, ?_⟩
  intro e heU hun
  have heE : e ∈ G.edges := hU.1 heU
  have hu_ne_v : (orientFn e).1 ≠ (orientFn e).2 := by
    have hdiag := G.loopless e heE
    rw [horient_spec e heE, Sym2.mk_isDiag_iff] at hdiag
    exact hdiag
  constructor
  · dsimp only [pickMissFn]
    have h1 : ∃ e' ∈ U, χ e' = none ∧ (orientFn e').1 = (orientFn e).1 ∧ χ = χ :=
      ⟨e, heU, hun, rfl, rfl⟩
    rw [dite_eq_left h1]
    set e₀ := h1.choose
    have heq : e₀ = e := by
      obtain ⟨he'U, _, he'u, _⟩ := h1.choose_spec
      have hm1 : (orientFn e).1 ∈ G.ends e₀ := by
        rw [horient_spec e₀ (hU.1 he'U), ← he'u]
        exact Sym2.mem_mk_left _ _
      have hm2 : (orientFn e).1 ∈ G.ends e := by
        rw [horient_spec e heE]; exact Sym2.mem_mk_left _ _
      exact hU.eq_of_mem_ends he'U heU hm1 hm2
    rw [heq]
  · dsimp only [pickMissFn]
    have hnot1 : ¬ ∃ e' ∈ U, χ e' = none ∧ (orientFn e').1 = (orientFn e).2 ∧ χ = χ := by
      rintro ⟨e', he'U, _, he'u, _⟩
      have hm1 : (orientFn e).2 ∈ G.ends e' := by
        rw [horient_spec e' (hU.1 he'U), ← he'u]
        exact Sym2.mem_mk_left _ _
      have hm2 : (orientFn e).2 ∈ G.ends e := by
        rw [horient_spec e heE]; exact Sym2.mem_mk_right _ _
      have heq : e' = e := hU.eq_of_mem_ends he'U heU hm1 hm2
      subst heq
      exact hu_ne_v he'u
    have h2 : ∃ e' ∈ U, χ e' = none ∧ (orientFn e').2 = (orientFn e).2 ∧ χ = χ :=
      ⟨e, heU, hun, rfl, rfl⟩
    rw [dite_eq_right hnot1, dite_eq_left h2]
    set e₀ := h2.choose
    have heq : e₀ = e := by
      obtain ⟨he'U, _, he'v, _⟩ := h2.choose_spec
      have hm1 : (orientFn e).2 ∈ G.ends e₀ := by
        rw [horient_spec e₀ (hU.1 he'U), ← he'v]
        exact Sym2.mem_mk_right _ _
      have hm2 : (orientFn e).2 ∈ G.ends e := by
        rw [horient_spec e heE]; exact Sym2.mem_mk_right _ _
      exact hU.eq_of_mem_ends he'U heU hm1 hm2
    rw [heq]

end Sec3

end Vizing
