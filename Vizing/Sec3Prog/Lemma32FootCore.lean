module

public import WordRAM.Sep.Tactic
public import Vizing.Sec3Prog.BipColorBaseOps
public import Vizing.Sec3Prog.BipColorViewDef
public import Vizing.Sec3Prog.Lemma32Layout

/-!
# Core read/write memory footprint (`FootRuns`) and frozen-base operations

Defines `WordRAM.Expr.ReadsIn` and `FootRuns w p ω R W s st o st' k` (runs whose loads all
satisfy `R` and whose stores all satisfy `W`), proves:
* `FootRuns.toRuns`, `FootRuns.mono`, `FootRuns.mem_preserves`, `FootRuns.transfer` (memory
  transfer across memories agreeing on `R` when `W ⊆ R`),
* `Tri.preserves_disjoint_heap` (any `Tri`-verified procedure preserves every disjoint heap),
* `BaseRawOk`, `ViewRawOk`, `CopyRawOk` extracted from `bipBaseFrozen`, `bipView`, `alg1CopyMem`,
* `FootRuns` for all five frozen-base operations in `BipColorBaseOps` (`bipBaseGetColor`,
  `bipBaseEdgeOfColor`, `bipBaseGetEnds`, `bipBaseFrozenMissLen`, `bipBaseFrozenMissAt`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph

/-! ### 1. `Expr.ReadsIn`, `FootRuns`, preservation, and memory transfer -/

/-- Every `Expr.load` evaluated during `e.eval w st` reads an address satisfying `R`. -/
def _root_.WordRAM.Expr.ReadsIn (w : ℕ) (st : State) (R : ℕ → Prop) : Expr → Prop
  | .const _ => True
  | .reg _ => True
  | .load a => a.ReadsIn w st R ∧ ∀ x, a.eval w st = some x → R x
  | .bin _ a b => a.ReadsIn w st R ∧ b.ReadsIn w st R

theorem _root_.WordRAM.Expr.ReadsIn.mono {w : ℕ} {st : State} {R R' : ℕ → Prop}
    (hsub : ∀ a, R a → R' a) :
    ∀ {e : Expr}, e.ReadsIn w st R → e.ReadsIn w st R'
  | .const _, _ => trivial
  | .reg _, _ => trivial
  | .load _, ⟨ha, hx⟩ => ⟨ha.mono hsub, fun x h => hsub x (hx x h)⟩
  | .bin _ _ _, ⟨ha, hb⟩ => ⟨ha.mono hsub, hb.mono hsub⟩

theorem _root_.WordRAM.Expr.ReadsIn.eval_congr {w : ℕ} {st : State} {R : ℕ → Prop} {mem₂ : ℕ → ℕ}
    (hagree : ∀ a, R a → mem₂ a = st.mem a) :
    ∀ {e : Expr}, e.ReadsIn w st R → e.eval w { st with mem := mem₂ } = e.eval w st
  | .const _, _ => rfl
  | .reg _, _ => rfl
  | .load a, ⟨ha, hx⟩ => by
    simp only [Expr.eval, ha.eval_congr hagree]
    cases h : a.eval w st with
    | none => rfl
    | some x => simp [hagree x (hx x h)]
  | .bin _ _ _, ⟨ha, hb⟩ => by
    simp only [Expr.eval, ha.eval_congr hagree, hb.eval_congr hagree]

theorem _root_.WordRAM.Expr.ReadsIn.congr {w : ℕ} {st : State} {R : ℕ → Prop} {mem₂ : ℕ → ℕ}
    (hagree : ∀ a, R a → mem₂ a = st.mem a) :
    ∀ {e : Expr}, e.ReadsIn w st R → e.ReadsIn w { st with mem := mem₂ } R
  | .const _, _ => trivial
  | .reg _, _ => trivial
  | .load _, ⟨ha, hx⟩ => ⟨ha.congr hagree, fun x h => hx x (by rwa [ha.eval_congr hagree] at h)⟩
  | .bin _ _ _, ⟨ha, hb⟩ => ⟨ha.congr hagree, hb.congr hagree⟩

theorem evalArgs_congr_of_readsIn {w : ℕ} {st : State} {R : ℕ → Prop} {mem₂ : ℕ → ℕ}
    (hagree : ∀ a, R a → mem₂ a = st.mem a) :
    ∀ {args : List Expr}, (∀ e ∈ args, e.ReadsIn w st R) →
      evalArgs w { st with mem := mem₂ } args = evalArgs w st args
  | [], _ => rfl
  | e :: es, hall => by
    have he : e.ReadsIn w st R := hall e (List.mem_cons_self ..)
    have hes : ∀ x ∈ es, x.ReadsIn w st R := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [evalArgs, he.eval_congr hagree, evalArgs_congr_of_readsIn hagree hes]

/-- Execution of `s` from `st` to `(o, st', k)` in `p` whose loads all satisfy `R` and whose
stores all satisfy `W`. -/
inductive FootRuns (w : ℕ) (p : Program) (ω : ℕ → Bool) (R W : ℕ → Prop) :
    Stmt → State → Outcome → State → ℕ → Prop where
  | nop (st : State) :
      FootRuns w p ω R W .nop st .normal st 1
  | assign (r : ℕ) (e : Expr) (st : State) (v : ℕ) :
      e.ReadsIn w st R → e.eval w st = some v →
      FootRuns w p ω R W (.assign r e) st .normal
        { st with regs := Function.update st.regs r v } (e.size + 1)
  | store (a e : Expr) (st : State) (x v : ℕ) :
      a.ReadsIn w st R → e.ReadsIn w st R →
      a.eval w st = some x → e.eval w st = some v → W x →
      FootRuns w p ω R W (.store a e) st .normal
        { st with mem := Function.update st.mem x v } (a.size + e.size + 1)
  | ret (e : Expr) (st : State) (v : ℕ) :
      e.ReadsIn w st R → e.eval w st = some v →
      FootRuns w p ω R W (.ret e) st (.returned v) st (e.size + 1)
  | seq_ret (s t : Stmt) (st st₁ : State) (v c₁ : ℕ) :
      FootRuns w p ω R W s st (.returned v) st₁ c₁ →
      FootRuns w p ω R W (.seq s t) st (.returned v) st₁ (c₁ + 1)
  | seq_norm (s t : Stmt) (st st₁ st₂ : State) (o : Outcome) (c₁ c₂ : ℕ) :
      FootRuns w p ω R W s st .normal st₁ c₁ →
      FootRuns w p ω R W t st₁ o st₂ c₂ →
      FootRuns w p ω R W (.seq s t) st o st₂ (c₁ + c₂ + 1)
  | cond_true (e : Expr) (s t : Stmt) (st st' : State) (v : ℕ) (o : Outcome) (c : ℕ) :
      e.ReadsIn w st R → e.eval w st = some v → v ≠ 0 →
      FootRuns w p ω R W s st o st' c →
      FootRuns w p ω R W (.cond e s t) st o st' (e.size + c + 1)
  | cond_false (e : Expr) (s t : Stmt) (st st' : State) (o : Outcome) (c : ℕ) :
      e.ReadsIn w st R → e.eval w st = some 0 →
      FootRuns w p ω R W t st o st' c →
      FootRuns w p ω R W (.cond e s t) st o st' (e.size + c + 1)
  | loop_false (e : Expr) (body : Stmt) (st : State) :
      e.ReadsIn w st R → e.eval w st = some 0 →
      FootRuns w p ω R W (.loop e body) st .normal st (e.size + 1)
  | loop_ret (e : Expr) (body : Stmt) (st st₁ : State) (v u c₁ : ℕ) :
      e.ReadsIn w st R → e.eval w st = some v → v ≠ 0 →
      FootRuns w p ω R W body st (.returned u) st₁ c₁ →
      FootRuns w p ω R W (.loop e body) st (.returned u) st₁ (e.size + c₁ + 1)
  | loop_next (e : Expr) (body : Stmt) (st st₁ st₂ : State) (v : ℕ) (o : Outcome) (c₁ c₂ : ℕ) :
      e.ReadsIn w st R → e.eval w st = some v → v ≠ 0 →
      FootRuns w p ω R W body st .normal st₁ c₁ →
      FootRuns w p ω R W (.loop e body) st₁ o st₂ c₂ →
      FootRuns w p ω R W (.loop e body) st o st₂ (e.size + c₁ + c₂ + 1)
  | call (r f : ℕ) (args : List Expr) (st st₁ : State) (vs : List ℕ) (body : Stmt)
      (o₁ : Outcome) (c₁ : ℕ) :
      (∀ e ∈ args, e.ReadsIn w st R) → evalArgs w st args = some vs →
      p.procs[f]? = some body →
      FootRuns w p ω R W body (startState vs st.mem st.pos) o₁ st₁ c₁ →
      FootRuns w p ω R W (.call r f args) st .normal
        { st₁ with regs := Function.update st.regs r o₁.value } (argsSize args + c₁ + 1)

theorem FootRuns.toRuns {w : ℕ} {p : Program} {ω : ℕ → Bool} {R W : ℕ → Prop}
    {s : Stmt} {st : State} {o : Outcome} {st' : State} {k : ℕ}
    (hf : FootRuns w p ω R W s st o st' k) : Runs w p ω s st o st' k := by
  induction hf with
  | nop => exact runs_nop_iff.mpr ⟨rfl, rfl, rfl⟩
  | assign _ _ _ v _ he => exact runs_assign_iff.mpr ⟨v, he, rfl, rfl, rfl⟩
  | store _ _ _ x v _ _ ha he _ => exact runs_store_iff.mpr ⟨x, v, ha, he, rfl, rfl, rfl⟩
  | ret _ _ v _ he => exact runs_ret_iff.mpr ⟨v, he, rfl, rfl, rfl⟩
  | seq_ret _ _ _ _ v c₁ _ ih => exact runs_seq_iff.mpr (Or.inl ⟨v, c₁, ih, rfl, rfl⟩)
  | seq_norm _ _ _ st₁ _ _ c₁ c₂ _ _ ih1 ih2 =>
    exact runs_seq_iff.mpr (Or.inr ⟨st₁, c₁, c₂, ih1, ih2, rfl⟩)
  | cond_true _ _ _ _ _ v _ c _ he hv _ ih =>
    exact runs_cond_iff.mpr ⟨v, c, he, by simpa [hv] using ih, rfl⟩
  | cond_false _ _ _ _ _ _ c _ he _ ih =>
    exact runs_cond_iff.mpr ⟨0, c, he, by simpa using ih, rfl⟩
  | loop_false _ _ _ _ he => exact runs_loop_iff.mpr (Or.inl ⟨he, rfl, rfl, rfl⟩)
  | loop_ret _ _ _ _ v u c₁ _ he hv _ ih =>
    exact runs_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, c₁, he, hv, ih, rfl, rfl⟩))
  | loop_next _ _ _ st₁ _ v _ c₁ c₂ _ he hv _ _ ih1 ih2 =>
    exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, c₁, c₂, he, hv, ih1, ih2, rfl⟩))
  | call _ _ _ _ st₁ vs body o₁ c₁ _ hargs hp _ ih =>
    exact runs_call_iff.mpr ⟨vs, body, o₁, st₁, c₁, hargs, hp, ih, rfl, rfl, rfl⟩

theorem FootRuns.mono {w : ℕ} {p : Program} {ω : ℕ → Bool} {R R' W W' : ℕ → Prop}
    (hR : ∀ a, R a → R' a) (hW : ∀ a, W a → W' a)
    {s : Stmt} {st : State} {o : Outcome} {st' : State} {k : ℕ}
    (hf : FootRuns w p ω R W s st o st' k) : FootRuns w p ω R' W' s st o st' k := by
  induction hf with
  | nop => exact .nop _
  | assign r e st v hre he => exact .assign r e st v (hre.mono hR) he
  | store a e st x v hra hre ha he hwx =>
    exact .store a e st x v (hra.mono hR) (hre.mono hR) ha he (hW x hwx)
  | ret e st v hre he => exact .ret e st v (hre.mono hR) he
  | seq_ret s t st st₁ v c₁ _ ih => exact .seq_ret s t st st₁ v c₁ ih
  | seq_norm s t st st₁ st₂ o c₁ c₂ _ _ ih1 ih2 => exact .seq_norm s t st st₁ st₂ o c₁ c₂ ih1 ih2
  | cond_true e s t st st' v o c hre he hv _ ih =>
    exact .cond_true e s t st st' v o c (hre.mono hR) he hv ih
  | cond_false e s t st st' o c hre he _ ih =>
    exact .cond_false e s t st st' o c (hre.mono hR) he ih
  | loop_false e body st hre he => exact .loop_false e body st (hre.mono hR) he
  | loop_ret e body st st₁ v u c₁ hre he hv _ ih =>
    exact .loop_ret e body st st₁ v u c₁ (hre.mono hR) he hv ih
  | loop_next e body st st₁ st₂ v o c₁ c₂ hre he hv _ _ ih1 ih2 =>
    exact .loop_next e body st st₁ st₂ v o c₁ c₂ (hre.mono hR) he hv ih1 ih2
  | call r f args st st₁ vs body o₁ c₁ hargs heval hp _ ih =>
    exact .call r f args st st₁ vs body o₁ c₁ (fun e he => (hargs e he).mono hR) heval hp ih

theorem FootRuns.mem_preserves {w : ℕ} {p : Program} {ω : ℕ → Bool} {R W : ℕ → Prop}
    {s : Stmt} {st : State} {o : Outcome} {st' : State} {k : ℕ}
    (hf : FootRuns w p ω R W s st o st' k) : ∀ a, ¬ W a → st'.mem a = st.mem a := by
  induction hf with
  | nop | assign | ret | loop_false => intro _ _; rfl
  | store _ _ _ x _ _ _ _ _ hwx =>
    intro a ha
    have hne : a ≠ x := fun h => ha (h ▸ hwx)
    simp [Function.update_of_ne hne]
  | seq_ret _ _ _ _ _ _ _ ih => exact ih
  | seq_norm _ _ _ _ _ _ _ _ _ _ ih1 ih2 => intro a ha; rw [ih2 a ha, ih1 a ha]
  | cond_true _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | cond_false _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | loop_ret _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | loop_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 => intro a ha; rw [ih2 a ha, ih1 a ha]
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem FootRuns.mem_eq_of_noStore {w : ℕ} {p : Program} {ω : ℕ → Bool} {R : ℕ → Prop}
    {s : Stmt} {st : State} {o : Outcome} {st' : State} {k : ℕ}
    (hf : FootRuns w p ω R (fun _ => False) s st o st' k) : st'.mem = st.mem :=
  funext fun a => hf.mem_preserves a id

/-- Transfer theorem: if `FootRuns w p ω R W s st₁ o st₁' k`, `W ⊆ R`, and `mem₂` agrees with
`st₁.mem` on `R`, then `s` executes identically from `{ st₁ with mem := mem₂ }`. -/
theorem FootRuns.transfer {w : ℕ} {p : Program} {ω : ℕ → Bool} {R W : ℕ → Prop} [DecidablePred W]
    (hWR : ∀ a, W a → R a)
    {s : Stmt} {st₁ : State} {o : Outcome} {st₁' : State} {k : ℕ}
    (hf : FootRuns w p ω R W s st₁ o st₁' k) :
    ∀ {mem₂ : ℕ → ℕ}, (∀ a, R a → mem₂ a = st₁.mem a) →
      FootRuns w p ω R W s { st₁ with mem := mem₂ } o
        { st₁' with mem := fun a => if W a then st₁'.mem a else mem₂ a } k := by
  induction hf with
  | nop st =>
    intro mem₂ hag
    have hmem : (fun a => if W a then st.mem a else mem₂ a) = mem₂ := by
      funext a; split_ifs with h
      · exact (hag a (hWR a h)).symm
      · rfl
    simpa [hmem] using FootRuns.nop { st with mem := mem₂ }
  | assign r e st v hre he =>
    intro mem₂ hag
    have hmem : (fun a => if W a then st.mem a else mem₂ a) = mem₂ := by
      funext a; split_ifs with h
      · exact (hag a (hWR a h)).symm
      · rfl
    simpa [hmem] using FootRuns.assign r e { st with mem := mem₂ } v (hre.congr hag)
      (by rwa [hre.eval_congr hag])
  | store a e st x v hra hre ha he hwx =>
    intro mem₂ hag
    have hmem : (fun y => if W y then Function.update st.mem x v y else mem₂ y) =
        Function.update mem₂ x v := by
      funext y
      by_cases hyx : y = x
      · subst hyx; simp [hwx]
      · simp only [Function.update_of_ne hyx]
        split_ifs with h
        · exact (hag y (hWR y h)).symm
        · rfl
    simpa [hmem] using FootRuns.store a e { st with mem := mem₂ } x v
      (hra.congr hag) (hre.congr hag) (by rwa [hra.eval_congr hag]) (by rwa [hre.eval_congr hag]) hwx
  | ret e st v hre he =>
    intro mem₂ hag
    have hmem : (fun a => if W a then st.mem a else mem₂ a) = mem₂ := by
      funext a; split_ifs with h
      · exact (hag a (hWR a h)).symm
      · rfl
    simpa [hmem] using FootRuns.ret e { st with mem := mem₂ } v (hre.congr hag)
      (by rwa [hre.eval_congr hag])
  | seq_ret s t st st₁ v c₁ _ ih =>
    intro mem₂ hag; exact .seq_ret s t _ _ v c₁ (ih hag)
  | seq_norm s t st st₁ st₂ o c₁ c₂ h1 h2 ih1 ih2 =>
    intro mem₂ hag
    have hm1 := ih1 hag
    have hag1 : ∀ a, R a → (if W a then st₁.mem a else mem₂ a) = st₁.mem a := by
      intro a ha; split_ifs with hw
      · rfl
      · rw [hag a ha, h1.mem_preserves a hw]
    have hm2 := ih2 hag1
    have hmem : (fun a => if W a then st₂.mem a else if W a then st₁.mem a else mem₂ a) =
        (fun a => if W a then st₂.mem a else mem₂ a) := by
      funext a; split_ifs <;> rfl
    rw [hmem] at hm2
    exact .seq_norm s t _ _ _ o c₁ c₂ hm1 hm2
  | cond_true e s t st st' v o c hre he hv _ ih =>
    intro mem₂ hag
    exact .cond_true e s t _ _ v o c (hre.congr hag) (by rwa [hre.eval_congr hag]) hv (ih hag)
  | cond_false e s t st st' o c hre he _ ih =>
    intro mem₂ hag
    exact .cond_false e s t _ _ o c (hre.congr hag) (by rwa [hre.eval_congr hag]) (ih hag)
  | loop_false e body st hre he =>
    intro mem₂ hag
    have hmem : (fun a => if W a then st.mem a else mem₂ a) = mem₂ := by
      funext a; split_ifs with h
      · exact (hag a (hWR a h)).symm
      · rfl
    simpa [hmem] using FootRuns.loop_false e body { st with mem := mem₂ } (hre.congr hag)
      (by rwa [hre.eval_congr hag])
  | loop_ret e body st st₁ v u c₁ hre he hv _ ih =>
    intro mem₂ hag
    exact .loop_ret e body _ _ v u c₁ (hre.congr hag) (by rwa [hre.eval_congr hag]) hv (ih hag)
  | loop_next e body st st₁ st₂ v o c₁ c₂ hre he hv h1 h2 ih1 ih2 =>
    intro mem₂ hag
    have hm1 := ih1 hag
    have hag1 : ∀ a, R a → (if W a then st₁.mem a else mem₂ a) = st₁.mem a := by
      intro a ha; split_ifs with hw
      · rfl
      · rw [hag a ha, h1.mem_preserves a hw]
    have hm2 := ih2 hag1
    have hmem : (fun a => if W a then st₂.mem a else if W a then st₁.mem a else mem₂ a) =
        (fun a => if W a then st₂.mem a else mem₂ a) := by
      funext a; split_ifs <;> rfl
    rw [hmem] at hm2
    exact .loop_next e body _ _ _ v o c₁ c₂ (hre.congr hag) (by rwa [hre.eval_congr hag]) hv hm1 hm2
  | call r f args st st₁ vs body o₁ c₁ hargs heval hp _ ih =>
    intro mem₂ hag
    have hargs' : ∀ e ∈ args, e.ReadsIn w { st with mem := mem₂ } R :=
      fun e he => (hargs e he).congr hag
    have heval' : evalArgs w { st with mem := mem₂ } args = some vs := by
      rwa [evalArgs_congr_of_readsIn hag hargs]
    exact .call r f args { st with mem := mem₂ } _ vs body o₁ c₁ hargs' heval' hp (ih hag)

/-- Any `Tri`-verified statement preserves every heap `h_ro` disjoint from its owned heap `h`
on every run `Runs w p ω s st o st' k`. -/
theorem Tri.preserves_disjoint_heap {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {P : Regs → Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (ht : Tri w p P s Q) {st : State} {h h_ro : Heap} {c : ℤ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hP : P st.regs h c) (hd : h.Disjoint h_ro) (hin : (h.union h_ro).In st.mem)
    (hok : h.AddrOk w) (hw : WordsOk w st)
    (hrun : Runs w p ω s st o st' k) : h_ro.In st'.mem := by
  obtain ⟨o', st'', k', h', _, hrun', _, hd', hin', _, _⟩ := ht st ω h h_ro c hP hd hin hok hw
  obtain ⟨_, rfl, _⟩ := Runs.det hrun hrun'
  exact ((Heap.in_union hd').mp hin').2

/-! ### 2. Expression-evaluation and `Runs` inversion helpers -/

theorem runs_seq_assign {w : ℕ} {p : Program} {ω : ℕ → Bool} {r : ℕ} {e : Expr} {t : Stmt}
    {st : State} {o : Outcome} {st' : State} {k : ℕ}
    (h : Runs w p ω (.seq (.assign r e) t) st o st' k) :
    ∃ v c2, e.eval w st = some v ∧
      Runs w p ω t { st with regs := Function.update st.regs r v } o st' c2 ∧
      k = (e.size + 1) + c2 + 1 := by
  rcases runs_seq_iff.mp h with ⟨_, _, h1, _, _⟩ | ⟨st1, c1, c2, h1, h2, rfl⟩
  · obtain ⟨_, _, hno, _, _⟩ := runs_assign_iff.mp h1; cases hno
  · obtain ⟨v, he, _, rfl, rfl⟩ := runs_assign_iff.mp h1
    exact ⟨v, c2, he, h2, rfl⟩

theorem runs_seq_store {w : ℕ} {p : Program} {ω : ℕ → Bool} {a e : Expr} {t : Stmt}
    {st : State} {o : Outcome} {st' : State} {k : ℕ}
    (h : Runs w p ω (.seq (.store a e) t) st o st' k) :
    ∃ x v c2, a.eval w st = some x ∧ e.eval w st = some v ∧
      Runs w p ω t { st with mem := Function.update st.mem x v } o st' c2 ∧
      k = (a.size + e.size + 1) + c2 + 1 := by
  rcases runs_seq_iff.mp h with ⟨_, _, h1, _, _⟩ | ⟨st1, c1, c2, h1, h2, rfl⟩
  · obtain ⟨_, _, _, _, hno, _, _⟩ := runs_store_iff.mp h1; cases hno
  · obtain ⟨x, v, ha, he, _, rfl, rfl⟩ := runs_store_iff.mp h1
    exact ⟨x, v, c2, ha, he, h2, rfl⟩

theorem runs_seq_call {w : ℕ} {p : Program} {ω : ℕ → Bool} {r f : ℕ} {args : List Expr} {t : Stmt}
    {st : State} {o : Outcome} {st' : State} {k : ℕ}
    (h : Runs w p ω (.seq (.call r f args) t) st o st' k) :
    ∃ vs body o1 st1 c1 c2,
      evalArgs w st args = some vs ∧ p.procs[f]? = some body ∧
      Runs w p ω body (startState vs st.mem st.pos) o1 st1 c1 ∧
      Runs w p ω t { st1 with regs := Function.update st.regs r o1.value } o st' c2 ∧
      k = (argsSize args + c1 + 1) + c2 + 1 := by
  rcases runs_seq_iff.mp h with ⟨_, _, h1, _, _⟩ | ⟨st1', c1', c2, h1, h2, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hno, _, _⟩ := runs_call_iff.mp h1; cases hno
  · obtain ⟨vs, body, o1, st1, c1, hargs, hp, hbody, _, rfl, rfl⟩ := runs_call_iff.mp h1
    exact ⟨vs, body, o1, st1, c1, c2, hargs, hp, hbody, h2, rfl⟩

theorem eval_const_eq {w : ℕ} {st : State} {k v : ℕ}
    (h : Expr.eval w st (.const k) = some v) : v = k := by
  simp only [Expr.eval] at h; split_ifs at h; exact (Option.some.inj h).symm

theorem eval_bin_eq {w : ℕ} {st : State} {op : BinOp} {a b : Expr} {v : ℕ}
    (h : Expr.eval w st (.bin op a b) = some v) :
    ∃ x y, a.eval w st = some x ∧ b.eval w st = some y ∧ v = op.eval x y := by
  simp only [Expr.eval] at h
  cases ha : a.eval w st with
  | none => simp [ha] at h
  | some x =>
    cases hb : b.eval w st with
    | none => simp [ha, hb] at h
    | some y =>
      simp only [ha, hb] at h
      split_ifs at h; exact ⟨x, y, rfl, rfl, (Option.some.inj h).symm⟩

theorem eval_load_eq {w : ℕ} {st : State} {a : Expr} {v : ℕ}
    (h : Expr.eval w st (.load a) = some v) :
    ∃ x, a.eval w st = some x ∧ v = st.mem x := by
  simp only [Expr.eval] at h
  cases ha : a.eval w st with
  | none => simp [ha] at h
  | some x => simp only [ha, Option.map_some, Option.some.injEq] at h; exact ⟨x, rfl, h.symm⟩

theorem eval_add_reg_const {w : ℕ} {st : State} {r k v : ℕ}
    (h : Expr.eval w st (.bin .add (.reg r) (.const k)) = some v) :
    v = st.regs r + k := by
  obtain ⟨x, y, hx, hy, hv⟩ := eval_bin_eq h
  simp only [Expr.eval, Option.some.injEq] at hx
  have hy' := eval_const_eq hy
  rw [hv, ← hx, hy']; rfl

theorem eval_add_reg_reg {w : ℕ} {st : State} {r1 r2 v : ℕ}
    (h : Expr.eval w st (.bin .add (.reg r1) (.reg r2)) = some v) :
    v = st.regs r1 + st.regs r2 := by
  obtain ⟨x, y, hx, hy, hv⟩ := eval_bin_eq h
  simp only [Expr.eval, Option.some.injEq] at hx hy
  rw [hv, ← hx, ← hy]; rfl

theorem eval_sub_reg_const {w : ℕ} {st : State} {r k v : ℕ}
    (h : Expr.eval w st (.bin .sub (.reg r) (.const k)) = some v) :
    v = st.regs r - k := by
  obtain ⟨x, y, hx, hy, hv⟩ := eval_bin_eq h
  simp only [Expr.eval, Option.some.injEq] at hx
  have hy' := eval_const_eq hy
  rw [hv, ← hx, hy']; rfl

theorem eval_load_reg_const {w : ℕ} {st : State} {r k v : ℕ}
    (h : Expr.eval w st (.load (.bin .add (.reg r) (.const k))) = some v) :
    v = st.mem (st.regs r + k) := by
  obtain ⟨x, hx, hv⟩ := eval_load_eq h
  rw [hv, eval_add_reg_const hx]

theorem eval_load_reg_reg {w : ℕ} {st : State} {r1 r2 v : ℕ}
    (h : Expr.eval w st (.load (.bin .add (.reg r1) (.reg r2))) = some v) :
    v = st.mem (st.regs r1 + st.regs r2) := by
  obtain ⟨x, hx, hv⟩ := eval_load_eq h
  rw [hv, eval_add_reg_reg hx]

theorem readsIn_load_reg {w : ℕ} {st : State} {R : ℕ → Prop} {r : ℕ}
    (h : R (st.regs r)) : Expr.ReadsIn w st R (.load (.reg r)) :=
  ⟨trivial, fun x hx => by simp only [Expr.eval, Option.some.injEq] at hx; rwa [← hx]⟩

theorem readsIn_load_reg_const {w : ℕ} {st : State} {R : ℕ → Prop} {r k : ℕ}
    (h : R (st.regs r + k)) : Expr.ReadsIn w st R (.load (.bin .add (.reg r) (.const k))) :=
  ⟨⟨trivial, trivial⟩, fun x hx => by rw [eval_add_reg_const hx]; exact h⟩

theorem readsIn_load_reg_reg {w : ℕ} {st : State} {R : ℕ → Prop} {r1 r2 : ℕ}
    (h : R (st.regs r1 + st.regs r2)) : Expr.ReadsIn w st R (.load (.bin .add (.reg r1) (.reg r2))) :=
  ⟨⟨trivial, trivial⟩, fun x hx => by rw [eval_add_reg_reg hx]; exact h⟩

theorem eval_eq_zero_iff {w : ℕ} {st : State} {r v : ℕ}
    (h : Expr.eval w st (.bin .eq (.reg r) (.const 0)) = some v) :
    (v ≠ 0 ↔ st.regs r = 0) := by
  obtain ⟨x, y, hx, hy, hv⟩ := eval_bin_eq h
  simp only [Expr.eval, Option.some.injEq] at hx
  have hy' := eval_const_eq hy
  rw [hv, ← hx, hy']; simp only [BinOp.eval]; split_ifs <;> omega

theorem eval_lt_zero_iff {w : ℕ} {st : State} {r v : ℕ}
    (h : Expr.eval w st (.bin .lt (.const 0) (.reg r)) = some v) :
    (v ≠ 0 ↔ 0 < st.regs r) := by
  obtain ⟨x, y, hx, hy, hv⟩ := eval_bin_eq h
  have hx' := eval_const_eq hx
  simp only [Expr.eval, Option.some.injEq] at hy
  rw [hv, hx', ← hy]; simp only [BinOp.eval]; split_ifs <;> omega

theorem eval_lt_reg_reg_iff {w : ℕ} {st : State} {r1 r2 v : ℕ}
    (h : Expr.eval w st (.bin .lt (.reg r1) (.reg r2)) = some v) :
    (v ≠ 0 ↔ st.regs r1 < st.regs r2) := by
  obtain ⟨x, y, hx, hy, hv⟩ := eval_bin_eq h
  simp only [Expr.eval, Option.some.injEq] at hx hy
  rw [hv, ← hx, ← hy]; simp only [BinOp.eval]; split_ifs <;> simp_all

/-! ### 3. Static footprint intervals and raw-memory invariants -/

/-- Writable address footprint of a `bipView` block `[vh, vh + bipViewSpace)`. -/
def viewRW (vh n m Δ cap : ℕ) (a : ℕ) : Prop :=
  vh ≤ a ∧ a < vh + bipViewSpace n m Δ cap

/-- Writable address footprint of a single parallel copy `(cb, vh)`: the union of its contiguous
copy block `[cb, cb + copyBlockStride)` and its contiguous `bipView` block `[vh, vh + bipViewSpace)`. -/
def copyRW (cb vh n m Δ cap : ℕ) (a : ℕ) : Prop :=
  (cb ≤ a ∧ a < cb + copyBlockStride n m Δ) ∨ viewRW vh n m Δ cap a

/-- Readable address footprint of a single parallel copy `(h_base, cb, vh)`: the frozen base
heap `dom(h_base)` together with `copyRW cb vh n m Δ cap`. -/
def copyRO (h_base : Heap) (cb vh n m Δ cap : ℕ) (a : ℕ) : Prop :=
  h_base a ≠ none ∨ copyRW cb vh n m Δ cap a

theorem copyRW_sub_copyRO (h_base : Heap) (cb vh n m Δ cap : ℕ) :
    ∀ a, copyRW cb vh n m Δ cap a → copyRO h_base cb vh n m Δ cap a :=
  fun _ h => Or.inr h

theorem viewRW_sub_copyRW (cb vh n m Δ cap : ℕ) :
    ∀ a, viewRW vh n m Δ cap a → copyRW cb vh n m Δ cap a :=
  fun _ h => Or.inr h

theorem viewRW_sub_copyRO (h_base : Heap) (cb vh n m Δ cap : ℕ) :
    ∀ a, viewRW vh n m Δ cap a → copyRO h_base cb vh n m Δ cap a :=
  fun _ h => Or.inr (Or.inr h)

theorem view_slot_lt {n Δ u c : ℕ} (hu : u < n) (hc1 : 1 ≤ c) (hc2 : c ≤ Δ) :
    u * Δ + (c - 1) < n * Δ := by
  have h1 : (u + 1) * Δ ≤ n * Δ := Nat.mul_le_mul_right Δ hu
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

/-- Raw memory invariant of a frozen `BipBase` heap `h_base` at header `bh`. -/
structure BaseRawOk (h_base : Heap) (bh : ℕ) (cfg : BipBaseCfg) (mem : ℕ → ℕ) : Prop where
  h_in : h_base.In mem
  hdr_in : ∀ i < 12, h_base (bh + i) ≠ none
  hdr_vals :
    mem (bh + 1) = cfg.m ∧ mem (bh + 2) = cfg.Δ ∧
    mem (bh + 3) = cfg.uBase ∧ mem (bh + 4) = cfg.vBase ∧
    mem (bh + 5) = cfg.phiBase ∧ mem (bh + 6) = cfg.incBase ∧
    mem (bh + 11) = cfg.vsH
  u_in : ∀ e < cfg.m, h_base (cfg.uBase + e) ≠ none ∧ mem (cfg.uBase + e) < cfg.n
  v_in : ∀ e < cfg.m, h_base (cfg.vBase + e) ≠ none ∧ mem (cfg.vBase + e) < cfg.n
  phi_in : ∀ e < cfg.m, h_base (cfg.phiBase + e) ≠ none ∧ mem (cfg.phiBase + e) ≤ cfg.Δ
  inc_in : ∀ u < cfg.n, ∀ c, 1 ≤ c → c ≤ cfg.Δ →
    h_base (cfg.incBase + (u * cfg.Δ + (c - 1))) ≠ none ∧
    mem (cfg.incBase + (u * cfg.Δ + (c - 1))) ≤ cfg.m
  vs_hdr : h_base (cfg.vsH + 2) ≠ none ∧ mem (cfg.vsH + 2) = cfg.vsCfg.addrBase
  vs_u : ∀ u < cfg.n, h_base (cfg.vsCfg.addrBase + u) ≠ none ∧
    (mem (cfg.vsCfg.addrBase + u) ≠ 0 →
      h_base (mem (cfg.vsCfg.addrBase + u)) ≠ none ∧
      ∀ idx < mem (mem (cfg.vsCfg.addrBase + u)),
        h_base (mem (cfg.vsCfg.addrBase + u) + 2 + idx) ≠ none ∧
        mem (mem (cfg.vsCfg.addrBase + u) + 2 + idx) < cfg.Δ)

/-- `BaseRawOk` transfers automatically to any `mem'` satisfying `h_base.In mem'`. -/
theorem BaseRawOk.of_in {h_base : Heap} {bh : ℕ} {cfg : BipBaseCfg} {mem mem' : ℕ → ℕ}
    (hb : BaseRawOk h_base bh cfg mem) (hin' : h_base.In mem') :
    BaseRawOk h_base bh cfg mem' := by
  have heq : ∀ a, h_base a ≠ none → mem' a = mem a := by
    intro a ha
    cases hv : h_base a with
    | none => exact absurd hv ha
    | some v => rw [hin' a v hv, hb.h_in a v hv]
  refine ⟨hin', hb.hdr_in, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hb.hdr_vals with ⟨h1, h2, h3, h4, h5, h6, h11⟩
    exact ⟨by rw [heq _ (hb.hdr_in 1 (by omega))]; exact h1,
      by rw [heq _ (hb.hdr_in 2 (by omega))]; exact h2,
      by rw [heq _ (hb.hdr_in 3 (by omega))]; exact h3,
      by rw [heq _ (hb.hdr_in 4 (by omega))]; exact h4,
      by rw [heq _ (hb.hdr_in 5 (by omega))]; exact h5,
      by rw [heq _ (hb.hdr_in 6 (by omega))]; exact h6,
      by rw [heq _ (hb.hdr_in 11 (by omega))]; exact h11⟩
  · intro e he; obtain ⟨hi, hv⟩ := hb.u_in e he; exact ⟨hi, by rwa [heq _ hi]⟩
  · intro e he; obtain ⟨hi, hv⟩ := hb.v_in e he; exact ⟨hi, by rwa [heq _ hi]⟩
  · intro e he; obtain ⟨hi, hv⟩ := hb.phi_in e he; exact ⟨hi, by rwa [heq _ hi]⟩
  · intro u hu c hc1 hc2; obtain ⟨hi, hv⟩ := hb.inc_in u hu c hc1 hc2; exact ⟨hi, by rwa [heq _ hi]⟩
  · exact ⟨hb.vs_hdr.1, by rw [heq _ hb.vs_hdr.1]; exact hb.vs_hdr.2⟩
  · intro u hu
    obtain ⟨hi, hnz⟩ := hb.vs_u u hu
    refine ⟨hi, fun hne => ?_⟩
    rw [heq _ hi] at hne ⊢
    obtain ⟨hb0, hidx⟩ := hnz hne
    refine ⟨hb0, fun idx hlt => ?_⟩
    rw [heq _ hb0] at hlt
    obtain ⟨hi2, hv2⟩ := hidx idx hlt
    exact ⟨hi2, by rwa [heq _ hi2]⟩

private theorem list_cell_in {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hl : Assn.list a l h c) (hin : h.In mem) {i : ℕ} (hi : i < l.length) :
    h (a + i) ≠ none ∧ mem (a + i) = l[i]'hi := by
  induction l generalizing a h c i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, ⟨rfl, -⟩, h₂'⟩ := hl
    obtain ⟨hin₁, hin₂⟩ := (Heap.in_union hd).mp hin
    cases i with
    | zero =>
      have h1 : Heap.single a x a = some x := by simp [Heap.single]
      exact ⟨by simp [Heap.union_apply], by simpa using hin₁ a x h1⟩
    | succ j =>
      obtain ⟨hne, hval⟩ := ih h₂' hin₂ (i := j) (by simpa using hi)
      have hadd : a + (j + 1) = a + 1 + j := by omega
      rw [hadd]
      refine ⟨?_, hval⟩
      rw [Heap.union_apply]
      cases h1 : Heap.single a x (a + 1 + j) with
      | none => simpa [h1] using hne
      | some _ => simp

private theorem pointsTo_cell_in {a v : ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hp : (a ↦ v) h c) (hin : h.In mem) : h a ≠ none ∧ mem a = v := by
  rcases hp with ⟨rfl, _⟩
  have h1 : Heap.single a v a = some v := by simp [Heap.single]
  exact ⟨by simp, hin a v h1⟩

private theorem heap_ne_none_of_union_left {h₁ h₂ : Heap} {a : ℕ} (h : h₁ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]; cases h1 : h₁ a with
  | none => exact absurd h1 h
  | some _ => simp

private theorem heap_ne_none_of_union_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {a : ℕ}
    (h : h₂ a ≠ none) : (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]
  have h1 : h₁ a = none := (hd a).resolve_right h
  simpa [h1] using h

private theorem vsetsBlocksList_elem_in {poolBase : ℕ} {cap : ℕ → ℕ} {L : ℕ → List ℕ}
    {ts : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hb : vsetsBlocksList poolBase cap L ts h c) (hin : h.In mem)
    {ts₁ ts₂ : List ℕ} {u : ℕ} (hts : ts = ts₁ ++ u :: ts₂) :
    let b := poolBase + blockSpan cap ts₁
    h b ≠ none ∧ mem b = (L u).length ∧
    ∀ idx < (L u).length, h (b + 2 + idx) ≠ none ∧ mem (b + 2 + idx) = (L u).getD idx 0 := by
  rw [hts, vsetsBlocksList_split] at hb
  obtain ⟨h12, h3, _, _, hd123, rfl, _, h12', _⟩ := hb
  obtain ⟨h1, h2, _, _, hd12, rfl, _, _, h2'⟩ := h12'
  have hin12 : (h1.union h2).In mem := ((Heap.in_union hd123).mp hin).1
  have hin2 : h2.In mem := ((Heap.in_union hd12).mp hin12).2
  rw [idxSetList_eq] at h2'
  simp only [Assn.iSup_apply] at h2'
  obtain ⟨elems, pos, hidx⟩ := h2'
  obtain ⟨hA, hPos, _, _, hdAP, rfl, _, hA', _⟩ := hidx
  obtain ⟨hB, hEl, _, _, hdBE, rfl, _, hB', hEl'⟩ := hA'
  obtain ⟨hC, hN, _, _, hdCN, rfl, _, hC', _⟩ := hB'
  obtain ⟨hI, hLen⟩ := Assn.pure_mul_apply.mp hC'
  have hinA : ((hC.union hN).union hEl).In mem := ((Heap.in_union hdAP).mp hin2).1
  have hinB : (hC.union hN).In mem := ((Heap.in_union hdBE).mp hinA).1
  have hinC : hC.In mem := ((Heap.in_union hdCN).mp hinB).1
  have hinEl : hEl.In mem := ((Heap.in_union hdBE).mp hinA).2
  obtain ⟨hlen_ne, hlen_val⟩ := pointsTo_cell_in hLen hinC
  refine ⟨heap_ne_none_of_union_left (heap_ne_none_of_union_right hd12
      (heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left hlen_ne)))),
    hlen_val, fun idx hidx_lt => ?_⟩
  have hel_len : elems.length = cap u := hI.elems_len
  have hlu_le : (L u).length ≤ cap u := hI.length_le
  obtain ⟨hel_ne, hel_val⟩ := list_cell_in hEl' hinEl (i := idx) (by omega)
  refine ⟨heap_ne_none_of_union_left (heap_ne_none_of_union_right hd12
      (heap_ne_none_of_union_left (heap_ne_none_of_union_right hdBE hel_ne))), ?_⟩
  rw [hel_val, ← List.getD_eq_getElem elems 0 (by omega), hI.elems_active idx hidx_lt,
      ← List.getD_eq_getElem (L u) 0 hidx_lt]

/-- Extract `BaseRawOk` from any concrete heap `h_base` satisfying `bipBaseFrozen`. -/
theorem BaseRawOk.of_bipBaseFrozen {bh : ℕ} {cfg : BipBaseCfg}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ : Fin cfg.m → Option ℕ} {missL0 : ℕ → List ℕ}
    {h_base : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hf : bipBaseFrozen bh cfg G χ missL0 h_base c) (hin : h_base.In mem) :
    BaseRawOk h_base bh cfg mem := by
  simp only [bipBaseFrozen, Assn.iSup_apply] at hf
  obtain ⟨uArr, vArr, basePhi, baseInc, ccHead, ccPrev, ccNext, ccL, h1⟩ := hf
  obtain ⟨h9, hvs, _, _, hd9, rfl, _, h9', hvs'⟩ := h1
  obtain ⟨h8, hccN, _, _, hd8, rfl, _, h8', _⟩ := h9'
  obtain ⟨h7, hccP, _, _, hd7, rfl, _, h7', _⟩ := h8'
  obtain ⟨h6, hccH, _, _, hd6, rfl, _, h6', _⟩ := h7'
  obtain ⟨h5, hcc, _, _, hd5, rfl, _, h5', _⟩ := h6'
  obtain ⟨h4, hinc, _, _, hd4, rfl, _, h4', hinc'⟩ := h5'
  obtain ⟨h3, hphi, _, _, hd3, rfl, _, h3', hphi'⟩ := h4'
  obtain ⟨h2, hvA, _, _, hd2, rfl, _, h2', hvA'⟩ := h3'
  obtain ⟨h1h, huA, _, _, hd1, rfl, _, h1h', huA'⟩ := h2'
  obtain ⟨hI, hhdr'⟩ := Assn.pure_mul_apply.mp h1h'
  have hin9 := ((Heap.in_union hd9).mp hin).1
  have hinvs := ((Heap.in_union hd9).mp hin).2
  have hin8 := ((Heap.in_union hd8).mp hin9).1
  have hin7 := ((Heap.in_union hd7).mp hin8).1
  have hin6 := ((Heap.in_union hd6).mp hin7).1
  have hin5 := ((Heap.in_union hd5).mp hin6).1
  have hin4 := ((Heap.in_union hd4).mp hin5).1
  have hinInc := ((Heap.in_union hd4).mp hin5).2
  have hin3 := ((Heap.in_union hd3).mp hin4).1
  have hinPhi := ((Heap.in_union hd3).mp hin4).2
  have hin2 := ((Heap.in_union hd2).mp hin3).1
  have hinV := ((Heap.in_union hd2).mp hin3).2
  have hinHdr := ((Heap.in_union hd1).mp hin2).1
  have hinU := ((Heap.in_union hd1).mp hin2).2
  have hlift_hdr : ∀ a, h1h a ≠ none → (((((((((h1h.union huA).union hvA).union hphi).union hinc).union hcc).union hccH).union hccP).union hccN).union hvs) a ≠ none :=
    fun a ha => heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left ha))))))))
  have hlift_u : ∀ a, huA a ≠ none → (((((((((h1h.union huA).union hvA).union hphi).union hinc).union hcc).union hccH).union hccP).union hccN).union hvs) a ≠ none :=
    fun a ha => heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_right hd1 ha))))))))
  have hlift_v : ∀ a, hvA a ≠ none → (((((((((h1h.union huA).union hvA).union hphi).union hinc).union hcc).union hccH).union hccP).union hccN).union hvs) a ≠ none :=
    fun a ha => heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_right hd2 ha)))))))
  have hlift_phi : ∀ a, hphi a ≠ none → (((((((((h1h.union huA).union hvA).union hphi).union hinc).union hcc).union hccH).union hccP).union hccN).union hvs) a ≠ none :=
    fun a ha => heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_right hd3 ha))))))
  have hlift_inc : ∀ a, hinc a ≠ none → (((((((((h1h.union huA).union hvA).union hphi).union hinc).union hcc).union hccH).union hccP).union hccN).union hvs) a ≠ none :=
    fun a ha => heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_right hd4 ha)))))
  have hlift_vs : ∀ a, hvs a ≠ none → (((((((((h1h.union huA).union hvA).union hphi).union hinc).union hcc).union hccH).union hccP).union hccN).union hvs) a ≠ none :=
    fun a ha => heap_ne_none_of_union_right hd9 ha
  have hhdr_eq : bipBaseHeader bh cfg = Assn.list bh [cfg.n, cfg.m, cfg.Δ, cfg.uBase, cfg.vBase,
      cfg.phiBase, cfg.incBase, cfg.ccBase, cfg.ccHeadBase, cfg.ccPrevBase, cfg.ccNextBase,
      cfg.vsH] := by
    unfold bipBaseHeader
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
  rw [hhdr_eq] at hhdr'
  have hhdr_cell : ∀ i (hi : i < 12), h1h (bh + i) ≠ none ∧
      mem (bh + i) = [cfg.n, cfg.m, cfg.Δ, cfg.uBase, cfg.vBase, cfg.phiBase,
        cfg.incBase, cfg.ccBase, cfg.ccHeadBase, cfg.ccPrevBase, cfg.ccNextBase, cfg.vsH][i]'(by simpa using hi) :=
    fun i hi => list_cell_in hhdr' hinHdr (i := i) (by simpa using hi)
  simp only [vsetsFrozen, Assn.iSup_apply] at hvs'
  obtain ⟨ts, addr, touched, hv1⟩ := hvs'
  obtain ⟨hv_rest, _, _, _, hdvf, rfl, _, hv_rest', _⟩ := hv1
  obtain ⟨hv_hdr, hv_blks, _, _, hdvb, rfl, _, hv_hdr', hv_blks'⟩ := hv_rest'
  obtain ⟨hv_a, _, _, _, hdvt, rfl, _, hv_a', _⟩ := hv_hdr'
  obtain ⟨hv_p, hv_addr, _, _, hdva, rfl, _, hv_p', hv_addr'⟩ := hv_a'
  obtain ⟨hv_4, _, _, _, hdv4, rfl, _, hv_4', _⟩ := hv_p'
  obtain ⟨hv_3, _, _, _, hdv3, rfl, _, hv_3', _⟩ := hv_4'
  obtain ⟨hv_2, hv_ab, _, _, hdv2, rfl, _, hv_2', hv_ab'⟩ := hv_3'
  obtain ⟨hv_1, _, _, _, hdv1, rfl, _, hv_1', _⟩ := hv_2'
  obtain ⟨⟨hvI, hvL⟩, _⟩ := Assn.pure_mul_apply.mp hv_1'
  have hin_vr := ((Heap.in_union hdvf).mp hinvs).1
  have hin_vh := ((Heap.in_union hdvb).mp hin_vr).1
  have hin_vb := ((Heap.in_union hdvb).mp hin_vr).2
  have hin_va := ((Heap.in_union hdvt).mp hin_vh).1
  have hin_vp := ((Heap.in_union hdva).mp hin_va).1
  have hin_vaddr := ((Heap.in_union hdva).mp hin_va).2
  have hin_v4 := ((Heap.in_union hdv4).mp hin_vp).1
  have hin_v3 := ((Heap.in_union hdv3).mp hin_v4).1
  have hin_vab := ((Heap.in_union hdv2).mp hin_v3).2
  obtain ⟨hvab_ne, hvab_val⟩ := pointsTo_cell_in hv_ab' hin_vab
  refine ⟨hin, fun i hi => hlift_hdr _ (hhdr_cell i hi).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(hhdr_cell 1 (by omega)).2, (hhdr_cell 2 (by omega)).2, (hhdr_cell 3 (by omega)).2,
      (hhdr_cell 4 (by omega)).2, (hhdr_cell 5 (by omega)).2, (hhdr_cell 6 (by omega)).2,
      (hhdr_cell 11 (by omega)).2⟩
  · intro e he
    have huL : uArr.length = cfg.m := hI.graphRep.uArr_len
    obtain ⟨hne, hval⟩ := list_cell_in huA' hinU (i := e) (by omega)
    refine ⟨hlift_u _ hne, ?_⟩
    rw [hval, ← List.getD_eq_getElem uArr 0 (by omega)]
    exact (hI.graphRep.ends_eq ⟨e, he⟩).1
  · intro e he
    have hvL : vArr.length = cfg.m := hI.graphRep.vArr_len
    obtain ⟨hne, hval⟩ := list_cell_in hvA' hinV (i := e) (by omega)
    refine ⟨hlift_v _ hne, ?_⟩
    rw [hval, ← List.getD_eq_getElem vArr 0 (by omega)]
    exact (hI.graphRep.ends_eq ⟨e, he⟩).2.1
  · intro e he
    have hpL : basePhi.length = cfg.m := hI.phi_len
    obtain ⟨hne, hval⟩ := list_cell_in hphi' hinPhi (i := e) (by omega)
    refine ⟨hlift_phi _ hne, ?_⟩
    rw [hval, ← List.getD_eq_getElem basePhi 0 (by omega), hI.phi_eq ⟨e, he⟩]
    cases hχ : χ ⟨e, he⟩ with
    | none => simp [optColorWord]
    | some c =>
      have hc := hI.isPartial.1 ⟨e, he⟩ (by rw [hI.graphRep.edges_univ]; exact Finset.mem_univ _) c hχ
      simp [optColorWord]; exact hc.2
  · intro u hu c hc1 hc2
    have hslot := view_slot_lt hu hc1 hc2
    have hiL : baseInc.length = cfg.n * cfg.Δ := hI.inc_len
    obtain ⟨hne, hval⟩ := list_cell_in hinc' hinInc (i := u * cfg.Δ + (c - 1)) (by omega)
    refine ⟨hlift_inc _ hne, ?_⟩
    rw [hval, ← List.getD_eq_getElem baseInc 0 (by omega)]
    have hspec := hI.inc_spec ⟨u, hu⟩ c (Finset.mem_Icc.mpr ⟨hc1, hc2⟩)
    cases hv : baseInc.getD (u * cfg.Δ + (c - 1)) 0 with
    | zero => omega
    | succ e =>
      have ⟨he, _, _⟩ := hspec.2 e hv; omega
  · refine ⟨hlift_vs _ (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_right hdv2 hvab_ne))))))), hvab_val⟩
  · intro u hu
    have haL : addr.length = cfg.n := hvI.addr_len
    obtain ⟨hne, hval⟩ := list_cell_in hv_addr' hin_vaddr (i := u) (by omega)
    refine ⟨hlift_vs _ (heap_ne_none_of_union_left (heap_ne_none_of_union_left
      (heap_ne_none_of_union_left (heap_ne_none_of_union_right hdva hne)))), fun hnz => ?_⟩
    have hane : addr.getD u 0 ≠ 0 := by
      rw [List.getD_eq_getElem addr 0 (by omega), ← hval]; exact hnz
    have hmT : u ∈ (bipBaseVSetState G cfg.Δ χ).T := hvI.mem_ts_iff.mp (by
      by_contra hnot; exact hane ((hvI.addr_eq_zero_iff hu).mpr hnot))
    obtain ⟨ts₁, ts₂, hts, _, _, hbu⟩ := hvI.split_of_mem hmT
    have hbu' : mem (cfg.vsCfg.addrBase + u) =
        cfg.vsCfg.poolBase + blockSpan (bipBaseVSetState G cfg.Δ χ).cap ts₁ := by
      rw [hval, ← List.getD_eq_getElem addr 0 (by omega)]; exact hbu
    obtain ⟨hb_ne, hb_len, hb_idx⟩ := vsetsBlocksList_elem_in hv_blks' hin_vb hts
    rw [hbu']
    refine ⟨hlift_vs _ (heap_ne_none_of_union_left (heap_ne_none_of_union_right hdvb hb_ne)),
      fun idx hlt => ?_⟩
    rw [hb_len] at hlt
    obtain ⟨hi_ne, hi_val⟩ := hb_idx idx hlt
    refine ⟨hlift_vs _ (heap_ne_none_of_union_left (heap_ne_none_of_union_right hdvb hi_ne)), ?_⟩
    rw [hi_val]
    have hmemL : (missL0 u).getD idx 0 ∈ (missL0 u).toFinset := by
      rw [List.getD_eq_getElem _ _ hlt, List.mem_toFinset]; exact List.getElem_mem hlt
    rw [(hvL u hmT).2] at hmemL
    obtain ⟨c0, hc0, hc0_eq⟩ := Finset.mem_image.mp hmemL
    have hc0_miss : c0 ∈ G.miss cfg.Δ χ ⟨u, hu⟩ := by
      simp only [bipBaseVSetState, hu, dite_true] at hc0
      exact (Finset.mem_inter.mp hc0).1
    have hc0_le := (mem_miss.mp hc0_miss).1
    omega

/-- Lightweight raw-memory invariant of a `bipView` block at `vh` with sequential layout
`BipViewCfg.sequential vh n m Δ cap` and current counters `(nE, nI, nC, nF)`. -/
structure ViewRawOk (vh n m Δ cap nE nI nC nF : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr :
    let vcfg := BipViewCfg.sequential vh n m Δ cap
    mem (vh + 2) = Δ ∧ mem (vh + 4) = nE ∧ mem (vh + 5) = nI ∧
    mem (vh + 6) = nC ∧ mem (vh + 7) = nF ∧
    mem (vh + 8) = vcfg.ovPhiBase ∧ mem (vh + 9) = vcfg.modEdgesBase ∧
    mem (vh + 10) = vcfg.ovIncBase ∧ mem (vh + 11) = vcfg.modIncBase ∧
    mem (vh + 12) = vcfg.cursorBase ∧ mem (vh + 13) = vcfg.modCurBase ∧
    mem (vh + 14) = vcfg.freedHeadBase ∧ mem (vh + 15) = vcfg.freedColBase ∧
    mem (vh + 16) = vcfg.freedNextBase ∧ mem (vh + 17) = vcfg.freedVertBase
  nE_le : nE ≤ cap
  nI_le : nI ≤ 4 * cap
  nC_le : nC ≤ 2 * cap
  nF_le : nF ≤ 2 * cap
  ovPhi_le : ∀ e < m, mem ((BipViewCfg.sequential vh n m Δ cap).ovPhiBase + e) ≤ Δ + 1
  ovInc_le : ∀ u < n, ∀ c, 1 ≤ c → c ≤ Δ →
    mem ((BipViewCfg.sequential vh n m Δ cap).ovIncBase + (u * Δ + (c - 1))) ≤ m + 1
  fh_le : ∀ u < n, mem ((BipViewCfg.sequential vh n m Δ cap).freedHeadBase + u) ≤ nF
  fn_le : ∀ i < nF,
    mem ((BipViewCfg.sequential vh n m Δ cap).freedNextBase + i) ≤ nF ∧
    1 ≤ mem ((BipViewCfg.sequential vh n m Δ cap).freedColBase + i) ∧
    mem ((BipViewCfg.sequential vh n m Δ cap).freedColBase + i) ≤ Δ

/-- Extract `ViewRawOk` from any concrete heap `h_view` satisfying `bipView`. -/
theorem ViewRawOk.of_bipView {vh n m Δ cap ns : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {χ_base χ_view : Fin m → Option ℕ} {missL0 : ℕ → List ℕ}
    {h_view : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hG : G.edges = Finset.univ)
    (hv : bipView vh (BipViewCfg.sequential vh n m Δ cap) G χ_base χ_view missL0 ns h_view c)
    (hin : h_view.In mem) :
    ∃ nE nI nC nF, nE ≤ ns ∧ nI ≤ 4 * ns ∧ nC ≤ 2 * ns ∧ nF ≤ 2 * ns ∧
      ViewRawOk vh n m Δ cap nE nI nC nF mem := by
  set vcfg := BipViewCfg.sequential vh n m Δ cap
  simp only [bipView, bipViewHeader] at hv
  simp only [Assn.iSup_apply] at hv
  obtain ⟨A, hA⟩ := hv
  obtain ⟨h9, hFV, _, _, hd9, rfl, _, h9', _⟩ := hA
  obtain ⟨h8, hFN, _, _, hd8, rfl, _, h8', hFN'⟩ := h9'
  obtain ⟨h7, hFC, _, _, hd7, rfl, _, h7', hFC'⟩ := h8'
  obtain ⟨h6, hFH, _, _, hd6, rfl, _, h6', hFH'⟩ := h7'
  obtain ⟨h5, hMC, _, _, hd5, rfl, _, h5', _⟩ := h6'
  obtain ⟨h4, hCur, _, _, hd4, rfl, _, h4', _⟩ := h5'
  obtain ⟨h3, hMI, _, _, hd3, rfl, _, h3', _⟩ := h4'
  obtain ⟨h2, hOI, _, _, hd2, rfl, _, h2', hOI'⟩ := h3'
  obtain ⟨h1, hME, _, _, hd1, rfl, _, h1', _⟩ := h2'
  obtain ⟨h0, hOP, _, _, hd0, rfl, _, h0', hOP'⟩ := h1'
  have hin9 := ((Heap.in_union hd9).mp hin).1
  have hin8 := ((Heap.in_union hd8).mp hin9).1
  have hinFN := ((Heap.in_union hd8).mp hin9).2
  have hin7 := ((Heap.in_union hd7).mp hin8).1
  have hinFC := ((Heap.in_union hd7).mp hin8).2
  have hin6 := ((Heap.in_union hd6).mp hin7).1
  have hinFH := ((Heap.in_union hd6).mp hin7).2
  have hin5 := ((Heap.in_union hd5).mp hin6).1
  have hin4 := ((Heap.in_union hd4).mp hin5).1
  have hin3 := ((Heap.in_union hd3).mp hin4).1
  have hin2 := ((Heap.in_union hd2).mp hin3).1
  have hinOI := ((Heap.in_union hd2).mp hin3).2
  have hin1 := ((Heap.in_union hd1).mp hin2).1
  have hin0 := ((Heap.in_union hd0).mp hin1).1
  have hinOP := ((Heap.in_union hd0).mp hin1).2
  have h0_eq :
      ⌜BipViewInv vcfg G χ_base χ_view missL0 ns A⌝ *
      $ (bipViewPot vcfg G χ_view missL0 A : ℤ) *
      ((vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
      (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
      (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
      (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
      (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
      (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
      (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
      (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase)) =
      ⌜BipViewInv vcfg G χ_base χ_view missL0 ns A⌝ *
      ($ (bipViewPot vcfg G χ_view missL0 A : ℤ) *
       Assn.list vh [vcfg.n, vcfg.m, vcfg.Δ, vcfg.cap, A.numModEdges, A.numModInc,
         A.numModCur, A.freedUsed, vcfg.ovPhiBase, vcfg.modEdgesBase, vcfg.ovIncBase,
         vcfg.modIncBase, vcfg.cursorBase, vcfg.modCurBase, vcfg.freedHeadBase,
         vcfg.freedColBase, vcfg.freedNextBase, vcfg.freedVertBase]) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
  change (⌜BipViewInv vcfg G χ_base χ_view missL0 ns A⌝ * _ * _) _ _ at h0'
  rw [h0_eq] at h0'
  obtain ⟨hI, hcred⟩ := Assn.pure_mul_apply.mp h0'
  have hhdr_list := Assn.credits_mul_apply.mp hcred
  have hhc : ∀ i (hi : i < 18), mem (vh + i) =
      [vcfg.n, vcfg.m, vcfg.Δ, vcfg.cap, A.numModEdges, A.numModInc,
       A.numModCur, A.freedUsed, vcfg.ovPhiBase, vcfg.modEdgesBase, vcfg.ovIncBase,
       vcfg.modIncBase, vcfg.cursorBase, vcfg.modCurBase, vcfg.freedHeadBase,
       vcfg.freedColBase, vcfg.freedNextBase, vcfg.freedVertBase][i]'(by simpa using hi) :=
    fun i hi => (list_cell_in hhdr_list hin0 (i := i) (by simpa using hi)).2
  have hns_le : ns ≤ cap := hI.numSets_le
  have hvΔ : vcfg.Δ = Δ := rfl
  have hvm : vcfg.m = m := rfl
  refine ⟨A.numModEdges, A.numModInc, A.numModCur, A.freedUsed,
    hI.numModEdges_le, hI.numModInc_le, by have := hI.numModCur_pot_le; omega, hI.freedUsed_le, ?_⟩
  refine ⟨?_, by have := hI.numModEdges_le; omega, by have := hI.numModInc_le; omega,
    by have := hI.numModCur_pot_le; omega, by have := hI.freedUsed_le; omega, ?_, ?_, ?_, ?_⟩
  · exact ⟨hhc 2 (by omega), hhc 4 (by omega), hhc 5 (by omega), hhc 6 (by omega),
      hhc 7 (by omega), hhc 8 (by omega), hhc 9 (by omega), hhc 10 (by omega),
      hhc 11 (by omega), hhc 12 (by omega), hhc 13 (by omega), hhc 14 (by omega),
      hhc 15 (by omega), hhc 16 (by omega), hhc 17 (by omega)⟩
  · intro e he
    have hL : A.ovPhi.length = m := hI.ovPhi_len
    rw [(list_cell_in hOP' hinOP (i := e) (by omega)).2, ← List.getD_eq_getElem A.ovPhi 0 (by omega)]
    have heq := hI.ovPhi_eq ⟨e, he⟩
    dsimp only at heq
    by_cases h0 : A.ovPhi.getD e 0 = 0
    · omega
    · have hsub := heq.2 (by omega)
      have hsub' : A.ovPhi.getD e 0 - 1 = optColorWord (χ_view ⟨e, he⟩) := hsub
      cases hχ : χ_view ⟨e, he⟩ with
      | none => rw [hχ] at hsub'; simp only [optColorWord] at hsub'; omega
      | some c =>
        have hc := hI.isPartial_view.1 ⟨e, he⟩ (by rw [hG]; exact Finset.mem_univ _) c hχ
        rw [hχ] at hsub'; simp only [optColorWord] at hsub'; omega
  · intro u hu c hc1 hc2
    have hslot := view_slot_lt hu hc1 hc2
    have hL : A.ovInc.length = n * Δ := hI.ovInc_len
    rw [(list_cell_in hOI' hinOI (i := u * Δ + (c - 1)) (by omega)).2,
        ← List.getD_eq_getElem A.ovInc 0 (by omega)]
    have hsp := hI.ovInc_spec ⟨u, hu⟩ c (Finset.mem_Icc.mpr ⟨hc1, hc2⟩)
    dsimp only [vcfg, BipViewCfg.sequential] at hsp
    by_cases h0 : A.ovInc.getD (u * Δ + (c - 1)) 0 = 0
    · omega
    · have hsp2 := hsp.2 (by omega)
      cases hv : A.ovInc.getD (u * Δ + (c - 1)) 0 - 1 with
      | zero => omega
      | succ e => have ⟨he, _, _⟩ := hsp2.2 e hv; omega
  · intro u hu
    have hL : A.freedHead.length = n := hI.freedHead_len
    rw [(list_cell_in hFH' hinFH (i := u) (by omega)).2, ← List.getD_eq_getElem A.freedHead 0 (by omega)]
    exact hI.freedHead_le u hu
  · intro i hi
    have hLN : A.freedNext.length = 2 * cap := hI.freedNext_len
    have hLC : A.freedCol.length = 2 * cap := hI.freedCol_len
    have hi_cap : i < 2 * cap := by have := hI.freedUsed_le; omega
    rw [(list_cell_in hFN' hinFN (i := i) (by omega)).2, ← List.getD_eq_getElem A.freedNext 0 (by omega),
        (list_cell_in hFC' hinFC (i := i) (by omega)).2, ← List.getD_eq_getElem A.freedCol 0 (by omega)]
    obtain ⟨h1, h2, _⟩ := hI.freedNode_spec i hi
    exact ⟨by omega, (Finset.mem_Icc.mp h2).1, (Finset.mem_Icc.mp h2).2⟩

/-- `ViewRawOk` is unaffected by modifying cells outside `[vh, vh + bipViewSpace)`. -/
theorem ViewRawOk.of_agree {vh n m Δ cap nE nI nC nF : ℕ} {mem mem' : ℕ → ℕ}
    (hv : ViewRawOk vh n m Δ cap nE nI nC nF mem)
    (hag : ∀ a, vh ≤ a → a < vh + bipViewSpace n m Δ cap → mem' a = mem a) :
    ViewRawOk vh n m Δ cap nE nI nC nF mem' := by
  have hH := hv.hdr
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hv.nE_le, hv.nI_le, hv.nC_le, hv.nF_le, ?_, ?_, ?_, ?_⟩
  all_goals try (rw [hag _ (by omega) (by dsimp only [bipViewSpace]; omega)])
  · exact hH.1
  · exact hH.2.1
  · exact hH.2.2.1
  · exact hH.2.2.2.1
  · exact hH.2.2.2.2.1
  · exact hH.2.2.2.2.2.1
  · exact hH.2.2.2.2.2.2.1
  · exact hH.2.2.2.2.2.2.2.1
  · exact hH.2.2.2.2.2.2.2.2.1
  · exact hH.2.2.2.2.2.2.2.2.2.1
  · exact hH.2.2.2.2.2.2.2.2.2.2.1
  · exact hH.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hH.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro e he
    rw [hag _ (by dsimp only [BipViewCfg.sequential]; omega)
      (by dsimp only [BipViewCfg.sequential, bipViewSpace]; omega)]
    exact hv.ovPhi_le e he
  · intro u hu c hc1 hc2
    have hslot := view_slot_lt hu hc1 hc2
    rw [hag _ (by dsimp only [BipViewCfg.sequential]; omega)
      (by dsimp only [BipViewCfg.sequential, bipViewSpace]; omega)]
    exact hv.ovInc_le u hu c hc1 hc2
  · intro u hu
    rw [hag _ (by dsimp only [BipViewCfg.sequential]; omega)
      (by dsimp only [BipViewCfg.sequential, bipViewSpace]; omega)]
    exact hv.fh_le u hu
  · intro i hi
    have hi2 : i < 2 * cap := by have := hv.nF_le; omega
    rw [hag ((BipViewCfg.sequential vh n m Δ cap).freedNextBase + i)
        (by dsimp only [BipViewCfg.sequential]; omega)
        (by dsimp only [BipViewCfg.sequential, bipViewSpace]; omega),
        hag ((BipViewCfg.sequential vh n m Δ cap).freedColBase + i)
        (by dsimp only [BipViewCfg.sequential]; omega)
        (by dsimp only [BipViewCfg.sequential, bipViewSpace]; omega)]
    exact hv.fn_le i hi

/-- Lightweight raw-memory invariant of an `alg1CopyMem` block at `cb` (`copyBlockCfg cb n m Δ`). -/
structure CopyRawOk (cb n m Δ : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr :
    let ccfg := copyBlockCfg cb n m Δ
    mem cb = ccfg.vInPhi ∧ mem (cb + 1) = ccfg.inPhiC ∧
    mem (cb + 2) = ccfg.phiArr ∧ mem (cb + 3) = ccfg.cArr ∧
    mem (cb + 4) = ccfg.bufU ∧ mem (cb + 5) = ccfg.bufV ∧
    mem (cb + 6) = ccfg.tmp4 ∧
    mem (cb + 7) + mem (cb + 8) + mem (cb + 9) ≤ ccfg.capPC ∧
    mem (cb + 9) ≤ ccfg.bufCap

/-- Extract `CopyRawOk` from any concrete heap `h_copy` satisfying `alg1CopyMem`. -/
theorem CopyRawOk.of_alg1CopyMem {cb n m Δ remCap trunc : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {phiL cL : List (Fin m)}
    {h_copy : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hc : alg1CopyMem cb (copyBlockCfg cb n m Δ) G phiL cL remCap trunc h_copy c)
    (hin : h_copy.In mem) :
    CopyRawOk cb n m Δ mem ∧
    mem (cb + 7) = phiL.length ∧ mem (cb + 8) = cL.length ∧ mem (cb + 9) = remCap := by
  set ccfg := copyBlockCfg cb n m Δ
  rw [alg1CopyMem_unfold] at hc
  obtain ⟨h7, _, _, _, hd7, rfl, _, h7', _⟩ := hc
  obtain ⟨h6, _, _, _, hd6, rfl, _, h6', _⟩ := h7'
  obtain ⟨h5, _, _, _, hd5, rfl, _, h5', _⟩ := h6'
  obtain ⟨h4, _, _, _, hd4, rfl, _, h4', _⟩ := h5'
  obtain ⟨h3, _, _, _, hd3, rfl, _, h3', _⟩ := h4'
  obtain ⟨h2, _, _, _, hd2, rfl, _, h2', _⟩ := h3'
  obtain ⟨h1, _, _, _, hd1, rfl, _, h1', _⟩ := h2'
  obtain ⟨⟨_, _, _, _, _, hsum, hrem, _⟩, hhdr'⟩ := Assn.pure_mul_apply.mp h1'
  have hin7 := ((Heap.in_union hd7).mp hin).1
  have hin6 := ((Heap.in_union hd6).mp hin7).1
  have hin5 := ((Heap.in_union hd5).mp hin6).1
  have hin4 := ((Heap.in_union hd4).mp hin5).1
  have hin3 := ((Heap.in_union hd3).mp hin4).1
  have hin2 := ((Heap.in_union hd2).mp hin3).1
  have hin1 := ((Heap.in_union hd1).mp hin2).1
  unfold alg1CopyHdr at hhdr'
  have hhc : ∀ i (hi : i < 12), mem (cb + i) =
      [ccfg.vInPhi, ccfg.inPhiC, ccfg.phiArr, ccfg.cArr, ccfg.bufU, ccfg.bufV,
       ccfg.tmp4, phiL.length, cL.length, remCap, trunc, 0][i]'(by simpa using hi) :=
    fun i hi => (list_cell_in hhdr' hin1 (i := i) (by simpa using hi)).2
  have h0 := hhc 0 (by omega); simp only [Nat.add_zero] at h0
  refine ⟨⟨⟨h0, hhc 1 (by omega), hhc 2 (by omega), hhc 3 (by omega), hhc 4 (by omega),
    hhc 5 (by omega), hhc 6 (by omega), ?_, ?_⟩⟩, hhc 7 (by omega), hhc 8 (by omega), hhc 9 (by omega)⟩
  · rw [hhc 7 (by omega), hhc 8 (by omega), hhc 9 (by omega)]; exact hsum
  · rw [hhc 9 (by omega)]; exact hrem

/-! ### 4. `FootRuns` for all five frozen-base operations (`BipColorBaseOps`) -/

theorem footRuns_bipBaseGetColor {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {h_base : Heap} {bh : ℕ} {cfg : BipBaseCfg} {e : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem) (he : e < cfg.m)
    (hrun : Runs w p ω bipBaseGetColor (startState [bh, e] mem pos) o st' k) :
    FootRuns w p ω (fun a => h_base a ≠ none) (fun _ => False)
      bipBaseGetColor (startState [bh, e] mem pos) o st' k ∧
    o.value ≤ cfg.Δ ∧ st'.mem = mem := by
  unfold bipBaseGetColor at hrun ⊢
  obtain ⟨v1, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  obtain ⟨v2, hev2, rfl, rfl, rfl⟩ := runs_ret_iff.mp h2
  have hv1 : v1 = cfg.phiBase := by
    have := eval_load_reg_const hev1; simpa [startState, argRegs, hb.hdr_vals.2.2.2.2.1] using this
  subst hv1
  have hv2 : v2 ≤ cfg.Δ := by
    have := eval_load_reg_reg hev2; simp [startState] at this; rw [this]; exact (hb.phi_in e he).2
  exact ⟨.seq_norm _ _ _ _ _ _ _ _
    (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [startState, argRegs] using hb.hdr_in 5 (by omega))) hev1)
    (.ret _ _ _ (readsIn_load_reg_reg (by simpa [startState, argRegs] using (hb.phi_in e he).1)) hev2),
    hv2, rfl⟩

theorem footRuns_bipBaseEdgeOfColor {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {h_base : Heap} {bh : ℕ} {cfg : BipBaseCfg} {u c : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem) (hu : u < cfg.n) (hΔ : 1 ≤ cfg.Δ) (hc2 : c ≤ cfg.Δ)
    (hrun : Runs w p ω bipBaseEdgeOfColor (startState [bh, u, c] mem pos) o st' k) :
    FootRuns w p ω (fun a => h_base a ≠ none) (fun _ => False)
      bipBaseEdgeOfColor (startState [bh, u, c] mem pos) o st' k ∧
    o.value ≤ cfg.m ∧ st'.mem = mem := by
  unfold bipBaseEdgeOfColor at hrun ⊢
  set st0 := startState [bh, u, c] mem pos
  obtain ⟨v1, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have hv1 : v1 = cfg.Δ := by
    have := eval_load_reg_const hev1; simpa [st0, startState, argRegs, hb.hdr_vals.2.1] using this
  subst hv1
  set st1 := { st0 with regs := Function.update st0.regs 3 cfg.Δ }
  obtain ⟨v2, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have hv2 : v2 = cfg.incBase := by
    have := eval_load_reg_const hev2; simpa [st1, st0, startState, argRegs, hb.hdr_vals.2.2.2.2.2.1] using this
  subst hv2
  set st2 := { st1 with regs := Function.update st1.regs 4 cfg.incBase }
  obtain ⟨v3, hev3, rfl, rfl, rfl⟩ := runs_ret_iff.mp h3
  have hslot_eval : ∀ x, Expr.eval w st2
      (.bin .add (.reg 4) (.bin .add (.bin .mul (.reg 1) (.reg 3)) (.bin .sub (.reg 2) (.const 1)))) = some x →
      x = cfg.incBase + (u * cfg.Δ + (c - 1)) := fun x hx => by
    obtain ⟨a, b, ha, hb', hxv⟩ := eval_bin_eq hx
    obtain ⟨p1, p2, hp1, hp2, hbv⟩ := eval_bin_eq hb'
    obtain ⟨q1, q2, hq1, hq2, hp1v⟩ := eval_bin_eq hp1
    have hp2v := eval_sub_reg_const hp2
    simp [Expr.eval, st2, st1, st0, startState] at ha hq1 hq2 hp2v
    rw [hxv, ← ha, hbv, hp1v, ← hq1, ← hq2, hp2v]; rfl
  have hcm : c - 1 = max c 1 - 1 := by omega
  have hr3 : Expr.ReadsIn w st2 (fun a => h_base a ≠ none)
      (.load (.bin .add (.reg 4) (.bin .add (.bin .mul (.reg 1) (.reg 3)) (.bin .sub (.reg 2) (.const 1))))) :=
    ⟨⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩, fun x hx => by
      rw [hslot_eval x hx, hcm]; exact (hb.inc_in u hu (max c 1) (by omega) (by omega)).1⟩
  have hv3 : v3 ≤ cfg.m := by
    obtain ⟨x, hx, hvx⟩ := eval_load_eq hev3
    rw [hvx, hslot_eval x hx, hcm]; exact (hb.inc_in u hu (max c 1) (by omega) (by omega)).2
  exact ⟨.seq_norm _ _ _ _ _ _ _ _
    (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st0, startState, argRegs] using hb.hdr_in 2 (by omega))) hev1)
    (.seq_norm _ _ _ _ _ _ _ _
      (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st1, st0, startState, argRegs] using hb.hdr_in 6 (by omega))) hev2)
      (.ret _ _ _ hr3 hev3)), hv3, rfl⟩

theorem footRuns_bipBaseGetEnds {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {h_base : Heap} {bh : ℕ} {cfg : BipBaseCfg} {e out2 : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {W : ℕ → Prop} {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem) (he : e < cfg.m)
    (hw0 : W out2) (hw1 : W (out2 + 1)) (hdisj : ∀ a, W a → h_base a = none)
    (hrun : Runs w p ω bipBaseGetEnds (startState [bh, e, out2] mem pos) o st' k) :
    FootRuns w p ω (fun a => h_base a ≠ none) W
      bipBaseGetEnds (startState [bh, e, out2] mem pos) o st' k ∧
    st'.mem out2 < cfg.n ∧ st'.mem (out2 + 1) < cfg.n := by
  unfold bipBaseGetEnds at hrun ⊢
  obtain ⟨v1, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  obtain ⟨v2, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  obtain ⟨x3, v3, _, ha3, he3, h4, rfl⟩ := runs_seq_store h3
  obtain ⟨x4, v4, _, ha4, he4, h5, rfl⟩ := runs_seq_store h4
  obtain ⟨v5, hev5, rfl, rfl, rfl⟩ := runs_ret_iff.mp h5
  have hv1 : v1 = cfg.uBase := by
    have := eval_load_reg_const hev1; simpa [startState, argRegs, hb.hdr_vals.2.2.1] using this
  subst hv1
  have hv2 : v2 = cfg.vBase := by
    have := eval_load_reg_const hev2; simpa [startState, argRegs, hb.hdr_vals.2.2.2.1] using this
  subst hv2
  have hx3 : x3 = out2 := by simp [Expr.eval, startState] at ha3; exact ha3.symm
  subst x3
  have hx4 : x4 = out2 + 1 := by
    have := eval_add_reg_const ha4; simpa [startState] using this
  subst x4
  have hne_v : cfg.vBase + e ≠ out2 := fun h => by
    have := (hb.v_in e he).1; rw [h] at this; exact this (hdisj out2 hw0)
  have hv3_lt : v3 < cfg.n := by
    have := eval_load_reg_reg he3; simp [startState] at this; rw [this]; exact (hb.u_in e he).2
  have hv4_lt : v4 < cfg.n := by
    have := eval_load_reg_reg he4; simp [startState, Function.update_of_ne hne_v] at this
    rw [this]; exact (hb.v_in e he).2
  refine ⟨.seq_norm _ _ _ _ _ _ _ _
    (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [startState, argRegs] using hb.hdr_in 3 (by omega))) hev1)
    (.seq_norm _ _ _ _ _ _ _ _
      (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [startState, argRegs] using hb.hdr_in 4 (by omega))) hev2)
    (.seq_norm _ _ _ _ _ _ _ _
      (.store _ _ _ _ _ trivial (readsIn_load_reg_reg (by simpa [startState, argRegs] using (hb.u_in e he).1)) ha3 he3 hw0)
    (.seq_norm _ _ _ _ _ _ _ _
      (.store _ _ _ _ _ ⟨trivial, trivial⟩ (readsIn_load_reg_reg (by simpa [startState, argRegs] using (hb.v_in e he).1)) ha4 he4 hw1)
    (.ret _ _ _ trivial hev5)))), ?_, ?_⟩
  · simp [hv3_lt]
  · simpa using hv4_lt

theorem footRuns_bipBaseFrozenMissLen {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {h_base : Heap} {bh : ℕ} {cfg : BipBaseCfg} {u : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem) (hu : u < cfg.n)
    (hrun : Runs w p ω bipBaseFrozenMissLen (startState [bh, u] mem pos) o st' k) :
    FootRuns w p ω (fun a => h_base a ≠ none) (fun _ => False)
      bipBaseFrozenMissLen (startState [bh, u] mem pos) o st' k ∧
    o.value = (if mem (cfg.vsCfg.addrBase + u) = 0 then 0 else mem (mem (cfg.vsCfg.addrBase + u))) ∧
    st'.mem = mem := by
  unfold bipBaseFrozenMissLen at hrun ⊢
  set st0 := startState [bh, u] mem pos
  obtain ⟨v1, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have hv1 : v1 = cfg.vsH := by
    have := eval_load_reg_const hev1; simpa [st0, startState, argRegs, hb.hdr_vals.2.2.2.2.2.2] using this
  subst hv1
  set st1 := { st0 with regs := Function.update st0.regs 2 cfg.vsH }
  obtain ⟨v2, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have hv2 : v2 = cfg.vsCfg.addrBase := by
    have := eval_load_reg_const hev2; simpa [st1, st0, startState, argRegs, hb.vs_hdr.2] using this
  subst hv2
  set st2 := { st1 with regs := Function.update st1.regs 3 cfg.vsCfg.addrBase }
  obtain ⟨v3, _, hev3, h4, rfl⟩ := runs_seq_assign h3
  have hv3 : v3 = mem (cfg.vsCfg.addrBase + u) := by
    have := eval_load_reg_reg hev3; simpa [st2, st1, st0, startState] using this
  set st3 := { st2 with regs := Function.update st2.regs 4 v3 }
  have hr1 : Expr.ReadsIn w st0 (fun a => h_base a ≠ none) (.load (.bin .add (.reg 0) (.const 11))) :=
    readsIn_load_reg_const (by simpa [st0, startState, argRegs] using hb.hdr_in 11 (by omega))
  have hr2 : Expr.ReadsIn w st1 (fun a => h_base a ≠ none) (.load (.bin .add (.reg 2) (.const 2))) :=
    readsIn_load_reg_const (by simpa [st1, st0, startState, argRegs] using hb.vs_hdr.1)
  have hr3 : Expr.ReadsIn w st2 (fun a => h_base a ≠ none) (.load (.bin .add (.reg 3) (.reg 1))) :=
    readsIn_load_reg_reg (by simpa [st2, st1, st0, startState] using (hb.vs_u u hu).1)
  rcases runs_seq_iff.mp h4 with ⟨v4, _, h4a, rfl, rfl⟩ | ⟨st4, _, _, h4a, h4b, rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h4a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    · simp [hvc] at hbr
      have hb0 : v3 = 0 := by have := (eval_eq_zero_iff hevc).mp hvc; simpa [st3] using this
      obtain ⟨vr, hevr, hret, rfl, rfl⟩ := runs_ret_iff.mp hbr; cases hret
      have hvr : v4 = 0 := eval_const_eq hevr
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr1 hev1)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr2 hev2)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr3 hev3)
        (.seq_ret _ _ _ _ _ _ (.cond_true _ _ _ _ _ vc _ _ ⟨trivial, trivial⟩ hevc hvc
          (.ret _ _ _ trivial hevr))))), by simp [Outcome.value, ← hv3, hb0, hvr], rfl⟩
  · obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp h4a
    by_cases hvc : vc = 0
    · simp [hvc] at hbr
      obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr
      have hbnz : v3 ≠ 0 := fun h0 => ((eval_eq_zero_iff hevc).mpr (by simpa [st3] using h0)) hvc
      obtain ⟨vr, hevr, rfl, rfl, rfl⟩ := runs_ret_iff.mp h4b
      have hvr : vr = mem v3 := by
        obtain ⟨x, hx, hvx⟩ := eval_load_eq hevr
        simp [Expr.eval, st3] at hx
        rw [hvx, ← hx]; rfl
      have hr4 : Expr.ReadsIn w st3 (fun a => h_base a ≠ none) (.load (.reg 4)) :=
        readsIn_load_reg (by simp only [st3, Function.update_self]; rw [hv3]; exact ((hb.vs_u u hu).2 (by rwa [← hv3])).1)
      exact ⟨.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr1 hev1)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr2 hev2)
        (.seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hr3 hev3)
        (.seq_norm _ _ _ _ _ _ _ _ (.cond_false _ _ _ _ _ _ _ ⟨trivial, trivial⟩ (hvc ▸ hevc) (.nop _))
          (.ret _ _ _ hr4 hevr)))), by simp [Outcome.value, ← hv3, hbnz, hvr], rfl⟩
    · simp [hvc] at hbr; obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hbr; cases hno

theorem footRuns_bipBaseFrozenMissAt {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {h_base : Heap} {bh : ℕ} {cfg : BipBaseCfg} {u idx : ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {o : Outcome} {st' : State} {k : ℕ}
    (hb : BaseRawOk h_base bh cfg mem) (hu : u < cfg.n)
    (hbnz : mem (cfg.vsCfg.addrBase + u) ≠ 0) (hidx : idx < mem (mem (cfg.vsCfg.addrBase + u)))
    (hrun : Runs w p ω bipBaseFrozenMissAt (startState [bh, u, idx] mem pos) o st' k) :
    FootRuns w p ω (fun a => h_base a ≠ none) (fun _ => False)
      bipBaseFrozenMissAt (startState [bh, u, idx] mem pos) o st' k ∧
    1 ≤ o.value ∧ o.value ≤ cfg.Δ ∧ st'.mem = mem := by
  unfold bipBaseFrozenMissAt at hrun ⊢
  set st0 := startState [bh, u, idx] mem pos
  obtain ⟨v1, _, hev1, h2, rfl⟩ := runs_seq_assign hrun
  have hv1 : v1 = cfg.vsH := by
    have := eval_load_reg_const hev1; simpa [st0, startState, argRegs, hb.hdr_vals.2.2.2.2.2.2] using this
  subst hv1
  set st1 := { st0 with regs := Function.update st0.regs 3 cfg.vsH }
  obtain ⟨v2, _, hev2, h3, rfl⟩ := runs_seq_assign h2
  have hv2 : v2 = cfg.vsCfg.addrBase := by
    have := eval_load_reg_const hev2; simpa [st1, st0, startState, argRegs, hb.vs_hdr.2] using this
  subst hv2
  set st2 := { st1 with regs := Function.update st1.regs 4 cfg.vsCfg.addrBase }
  obtain ⟨v3, _, hev3, h4, rfl⟩ := runs_seq_assign h3
  have hv3 : v3 = mem (cfg.vsCfg.addrBase + u) := by
    have := eval_load_reg_reg hev3; simpa [st2, st1, st0, startState] using this
  subst hv3
  set st3 := { st2 with regs := Function.update st2.regs 5 (mem (cfg.vsCfg.addrBase + u)) }
  obtain ⟨v4, hev4, rfl, rfl, rfl⟩ := runs_ret_iff.mp h4
  have haddr_eval : ∀ x, Expr.eval w st3 (.bin .add (.bin .add (.reg 5) (.const 2)) (.reg 2)) = some x →
      x = mem (cfg.vsCfg.addrBase + u) + 2 + idx := fun x hx => by
    obtain ⟨a, b, ha, hb', hxv⟩ := eval_bin_eq hx
    have ha' := eval_add_reg_const ha
    simp [Expr.eval, st3, st2, st1, st0, startState] at hb' ha'
    rw [hxv, ha', ← hb']; rfl
  have hr4 : Expr.ReadsIn w st3 (fun a => h_base a ≠ none)
      (.bin .add (.load (.bin .add (.bin .add (.reg 5) (.const 2)) (.reg 2))) (.const 1)) :=
    ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, fun x hx => by
      rw [haddr_eval x hx]; exact (((hb.vs_u u hu).2 hbnz).2 idx hidx).1⟩, trivial⟩
  have hv4 : 1 ≤ v4 ∧ v4 ≤ cfg.Δ := by
    obtain ⟨a, b, ha, hb', hv4eq⟩ := eval_bin_eq hev4
    obtain ⟨x, hx, hax⟩ := eval_load_eq ha
    have hb1 := eval_const_eq hb'
    rw [hv4eq, hax, haddr_eval x hx, hb1]
    have hlt := (((hb.vs_u u hu).2 hbnz).2 idx hidx).2
    have hst3m : st3.mem = mem := rfl
    rw [hst3m] at *; simp only [BinOp.eval]; omega
  exact ⟨.seq_norm _ _ _ _ _ _ _ _
    (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st0, startState, argRegs] using hb.hdr_in 11 (by omega))) hev1)
    (.seq_norm _ _ _ _ _ _ _ _
      (.assign _ _ _ _ (readsIn_load_reg_const (by simpa [st1, st0, startState, argRegs] using hb.vs_hdr.1)) hev2)
    (.seq_norm _ _ _ _ _ _ _ _
      (.assign _ _ _ _ (readsIn_load_reg_reg (by simpa [st2, st1, st0, startState] using (hb.vs_u u hu).1)) hev3)
    (.ret _ _ _ hr4 hev4))), hv4.1, hv4.2, rfl⟩

end Sec3

end Vizing
