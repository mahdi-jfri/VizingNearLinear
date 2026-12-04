module

public import Vizing.Dict.DictTape
public import WordRAM.Oracle
import Vizing.Prob.DictFrame

/-!
# Program-independent execution transfer for `dictModules` (`DictTransfer`)

Proves that every procedure of `dictModules` behaves identically when placed inside any enclosing
WordRAM program `p` at any index map `idx` (`∀ m ∈ dictModules, m.Placed p idx`) as it does in
the standalone linked program `dictProgram := link dictModules` at `dictIdx := linkIndex dictModules`.

1. **General call-target renaming** (`stmtMapCalls`, `exec_mapCalls_eq`, `execO_priv_mapCalls_eq`):
   if a closed set of procedure indices `S` in `p₁` is mapped by `σ : ℕ → ℕ` into `p₂` so that
   every body in `S` reappears in `p₂` at `σ f` with its call targets renamed by `σ`, then
   `exec` and `execO (Oracle.priv forbid)` produce the exact same `Option` result (outcome, final
   state, tape position, and cost) for every fuel, word size, random tape, and initial state.
2. **Instantiation to `dictModules`** (`dictMap`, `dictModules_sim`):
   every body in `dictModules` is structurally parametric in its callee indices and calls only
   procedures of `dictModules`, so `dictProgram` simulates any placing `(p, idx)` under
   `dictMap idx`.
3. **Transfer corollaries** (`dictModules_runs_iff`, `dictModules_runsO_priv_iff`,
   `dictModules_runsO_priv_to_dictProgram_runs`, `dictModules_det_pos_eq`,
   `dictModules_det_pos_eq_of_runsO_priv`):
   transfer both plain `Runs` and private-memory `RunsO (Oracle.priv forbid)` runs between `(p, idx)`
   and `(dictProgram, dictIdx)`, and bridge `RunsO (Oracle.priv forbid)` on `(p, idx)` directly
   to plain `Runs` on `dictProgram` via `Vizing.execO_priv_to_exec`.
-/

@[expose] public section

open WordRAM WordRAM.Std Vizing

namespace Vizing.Dict

/-! ### 1. General call-target renaming for `exec` and `execO (Oracle.priv forbid)` -/

/-- Rename every procedure index occurring in a `.call` inside `s` by `σ`. -/
def stmtMapCalls (σ : ℕ → ℕ) : Stmt → Stmt
  | .nop => .nop
  | .assign r e => .assign r e
  | .store a e => .store a e
  | .rand r => .rand r
  | .seq s t => .seq (stmtMapCalls σ s) (stmtMapCalls σ t)
  | .cond e s t => .cond e (stmtMapCalls σ s) (stmtMapCalls σ t)
  | .loop e body => .loop e (stmtMapCalls σ body)
  | .call r f args => .call r (σ f) args
  | .ret e => .ret e

/-- Decidable check that every `.call` target in `s` appears in `allowed`. -/
def stmtCallsIn (allowed : List ℕ) : Stmt → Bool
  | .call _ f _ => allowed.contains f
  | .seq s t => stmtCallsIn allowed s && stmtCallsIn allowed t
  | .cond _ s t => stmtCallsIn allowed s && stmtCallsIn allowed t
  | .loop _ body => stmtCallsIn allowed body
  | _ => true

theorem stmt_calls_mapCalls_iff {σ : ℕ → ℕ} {s : Stmt} {g : ℕ} :
    (stmtMapCalls σ s).Calls g ↔ ∃ g', s.Calls g' ∧ σ g' = g := by
  induction s with
  | call r f args =>
    simp only [stmtMapCalls, Stmt.Calls, exists_eq_left']
  | seq s t ihs iht =>
    simp only [stmtMapCalls, Stmt.Calls, ihs, iht]
    constructor
    · rintro (⟨g', h1, h2⟩ | ⟨g', h1, h2⟩)
      · exact ⟨g', Or.inl h1, h2⟩
      · exact ⟨g', Or.inr h1, h2⟩
    · rintro ⟨g', h1 | h1, h2⟩
      · exact Or.inl ⟨g', h1, h2⟩
      · exact Or.inr ⟨g', h1, h2⟩
  | cond e s t ihs iht =>
    simp only [stmtMapCalls, Stmt.Calls, ihs, iht]
    constructor
    · rintro (⟨g', h1, h2⟩ | ⟨g', h1, h2⟩)
      · exact ⟨g', Or.inl h1, h2⟩
      · exact ⟨g', Or.inr h1, h2⟩
    · rintro ⟨g', h1 | h1, h2⟩
      · exact Or.inl ⟨g', h1, h2⟩
      · exact Or.inr ⟨g', h1, h2⟩
  | loop e body ih =>
    simpa only [stmtMapCalls, Stmt.Calls] using ih
  | _ =>
    simp [stmtMapCalls, Stmt.Calls]

theorem stmtCallsIn_sound {allowed : List ℕ} {s : Stmt} (h : stmtCallsIn allowed s = true) :
    ∀ g, s.Calls g → g ∈ allowed := by
  induction s with
  | call r f args =>
    intro g hg
    dsimp only [Stmt.Calls] at hg
    subst hg
    simpa [stmtCallsIn] using h
  | seq s t ihs iht =>
    simp only [stmtCallsIn, Bool.and_eq_true] at h
    intro g hg
    rcases hg with hs | ht
    · exact ihs h.1 g hs
    · exact iht h.2 g ht
  | cond e s t ihs iht =>
    simp only [stmtCallsIn, Bool.and_eq_true] at h
    intro g hg
    rcases hg with hs | ht
    · exact ihs h.1 g hs
    · exact iht h.2 g ht
  | loop e body ih =>
    intro g hg
    exact ih h g hg
  | _ =>
    intro g hg
    cases hg

theorem mapCalls_eq_self_of_callsIn_nil {s : Stmt} (h : stmtCallsIn [] s = true) (σ : ℕ → ℕ) :
    stmtMapCalls σ s = s := by
  induction s with
  | call r f args => simp [stmtCallsIn] at h
  | seq s t ihs iht =>
    simp only [stmtCallsIn, Bool.and_eq_true] at h
    simp only [stmtMapCalls, ihs h.1, iht h.2]
  | cond e s t ihs iht =>
    simp only [stmtCallsIn, Bool.and_eq_true] at h
    simp only [stmtMapCalls, ihs h.1, iht h.2]
  | loop e body ih =>
    simp only [stmtMapCalls, ih h]
  | _ => rfl

/-- Exact simulation of `exec` under call-target renaming `σ` on a closed procedure set `S`. -/
theorem exec_mapCalls_eq {w : ℕ} {p₁ p₂ : Program} {ω : ℕ → Bool} {σ : ℕ → ℕ} {S : ℕ → Prop}
    (hsim : ∀ f, S f → ∃ body,
      p₁.procs[f]? = some body ∧
      p₂.procs[σ f]? = some (stmtMapCalls σ body) ∧
      ∀ g, body.Calls g → S g) :
    ∀ (fuel : ℕ) {s : Stmt}, (∀ g, s.Calls g → S g) → ∀ (st : State),
      exec w p₂ ω fuel (stmtMapCalls σ s) st = exec w p₁ ω fuel s st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro s hs st
    cases s with
    | nop => rfl
    | assign r e => rfl
    | store a e => rfl
    | rand r => rfl
    | ret e => rfl
    | seq s t =>
      have hs1 : ∀ g, s.Calls g → S g := fun g hg => hs g (Or.inl hg)
      have hs2 : ∀ g, t.Calls g → S g := fun g hg => hs g (Or.inr hg)
      simp only [stmtMapCalls, exec, ih hs1 st]
      cases exec w p₁ ω fuel s st with
      | none => rfl
      | some res =>
        rcases res with ⟨o, st', c⟩
        cases o with
        | returned v => rfl
        | normal => simp only [ih hs2 st']
    | cond e s t =>
      have hs1 : ∀ g, s.Calls g → S g := fun g hg => hs g (Or.inl hg)
      have hs2 : ∀ g, t.Calls g → S g := fun g hg => hs g (Or.inr hg)
      simp only [stmtMapCalls, exec]
      cases e.eval w st with
      | none => rfl
      | some v =>
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, ih hs2 st]
        · simp only [hv, ↓reduceIte, ih hs1 st]
    | loop e body =>
      have hbody : ∀ g, body.Calls g → S g := fun g hg => hs g hg
      have hloop : ∀ g, (Stmt.loop e body).Calls g → S g := hs
      simp only [stmtMapCalls, exec]
      cases e.eval w st with
      | none => rfl
      | some v =>
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte]
        · simp only [hv, ↓reduceIte, ih hbody st]
          cases exec w p₁ ω fuel body st with
          | none => rfl
          | some res =>
            rcases res with ⟨o, st', c⟩
            cases o with
            | returned u => rfl
            | normal =>
              have hrec := ih hloop st'
              simp only [stmtMapCalls] at hrec
              dsimp only
              rw [hrec]
    | call r f args =>
      have hf : S f := hs f rfl
      obtain ⟨body, hp1, hp2, hbody⟩ := hsim f hf
      simp only [stmtMapCalls, exec, hp1, hp2]
      cases evalArgs w st args with
      | none => rfl
      | some vs => simp only [ih hbody { st with regs := fun i => vs.getD i 0 }]

/-- Exact simulation of `execO (Oracle.priv forbid)` under call-target renaming `σ` on a closed
procedure set `S`. -/
theorem execO_priv_mapCalls_eq {forbid : ℕ → Bool} {w : ℕ} {p₁ p₂ : Program} {ω : ℕ → Bool}
    {σ : ℕ → ℕ} {S : ℕ → Prop}
    (hsim : ∀ f, S f → ∃ body,
      p₁.procs[f]? = some body ∧
      p₂.procs[σ f]? = some (stmtMapCalls σ body) ∧
      ∀ g, body.Calls g → S g) :
    ∀ (fuel : ℕ) {s : Stmt}, (∀ g, s.Calls g → S g) → ∀ (st : State),
      execO (Oracle.priv forbid) w p₂ ω fuel (stmtMapCalls σ s) st () =
        execO (Oracle.priv forbid) w p₁ ω fuel s st () := by
  have hOc : ∀ f, (Oracle.priv forbid).call f = none := fun _ => rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro s hs st
    cases s with
    | nop => rfl
    | assign r e => rfl
    | store a e => rfl
    | rand r => rfl
    | ret e => rfl
    | seq s t =>
      have hs1 : ∀ g, s.Calls g → S g := fun g hg => hs g (Or.inl hg)
      have hs2 : ∀ g, t.Calls g → S g := fun g hg => hs g (Or.inr hg)
      simp only [stmtMapCalls, execO, ih hs1 st]
      cases execO (Oracle.priv forbid) w p₁ ω fuel s st () with
      | none => rfl
      | some res =>
        rcases res with ⟨o, st', u, c⟩
        cases u
        cases o with
        | returned v => rfl
        | normal => simp only [ih hs2 st']
    | cond e s t =>
      have hs1 : ∀ g, s.Calls g → S g := fun g hg => hs g (Or.inl hg)
      have hs2 : ∀ g, t.Calls g → S g := fun g hg => hs g (Or.inr hg)
      simp only [stmtMapCalls, execO]
      cases e.evalOut w (Oracle.priv forbid).isPriv st with
      | none => rfl
      | some v =>
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, ih hs2 st]
        · simp only [hv, ↓reduceIte, ih hs1 st]
    | loop e body =>
      have hbody : ∀ g, body.Calls g → S g := fun g hg => hs g hg
      have hloop : ∀ g, (Stmt.loop e body).Calls g → S g := hs
      simp only [stmtMapCalls, execO]
      cases e.evalOut w (Oracle.priv forbid).isPriv st with
      | none => rfl
      | some v =>
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte]
        · simp only [hv, ↓reduceIte, ih hbody st]
          cases execO (Oracle.priv forbid) w p₁ ω fuel body st () with
          | none => rfl
          | some res =>
            rcases res with ⟨o, st', u, c⟩
            cases u
            cases o with
            | returned u' => rfl
            | normal =>
              have hrec := ih hloop st'
              simp only [stmtMapCalls] at hrec
              dsimp only
              rw [hrec]
    | call r f args =>
      have hf : S f := hs f rfl
      obtain ⟨body, hp1, hp2, hbody⟩ := hsim f hf
      simp only [stmtMapCalls, execO]
      cases WordRAM.evalArgsOut w (Oracle.priv forbid).isPriv st args with
      | none => rfl
      | some vs => simp only [hOc, hp1, hp2, ih hbody { st with regs := fun i => vs.getD i 0 }]

/-- Transfer `Runs` across call-target renaming `σ`. -/
theorem runs_mapCalls_iff {w : ℕ} {p₁ p₂ : Program} {ω : ℕ → Bool} {σ : ℕ → ℕ} {S : ℕ → Prop}
    (hsim : ∀ f, S f → ∃ body,
      p₁.procs[f]? = some body ∧
      p₂.procs[σ f]? = some (stmtMapCalls σ body) ∧
      ∀ g, body.Calls g → S g)
    {s : Stmt} (hs : ∀ g, s.Calls g → S g) {st st' : State} {o : Outcome} {c : ℕ} :
    Runs w p₂ ω (stmtMapCalls σ s) st o st' c ↔ Runs w p₁ ω s st o st' c := by
  simp only [Runs, exec_mapCalls_eq hsim _ hs st]

/-- Transfer `RunsO (Oracle.priv forbid)` across call-target renaming `σ`. -/
theorem runsO_priv_mapCalls_iff {forbid : ℕ → Bool} {w : ℕ} {p₁ p₂ : Program} {ω : ℕ → Bool}
    {σ : ℕ → ℕ} {S : ℕ → Prop}
    (hsim : ∀ f, S f → ∃ body,
      p₁.procs[f]? = some body ∧
      p₂.procs[σ f]? = some (stmtMapCalls σ body) ∧
      ∀ g, body.Calls g → S g)
    {s : Stmt} (hs : ∀ g, s.Calls g → S g) {st st' : State} {o : Outcome} {c : ℕ} :
    RunsO (Oracle.priv forbid) w p₂ ω (stmtMapCalls σ s) st () o st' () c ↔
      RunsO (Oracle.priv forbid) w p₁ ω s st () o st' () c := by
  simp only [RunsO, execO_priv_mapCalls_eq hsim _ hs st]

/-- Bridge any terminating `RunsO (Oracle.priv forbid)` run to a plain `Runs` run with the exact
same outcome, final state, and cost (via `Vizing.execO_priv_to_exec`). -/
theorem runsO_priv_to_runs {forbid : ℕ → Bool} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} {st st' : State} {o : Outcome} {c : ℕ}
    (h : RunsO (Oracle.priv forbid) w p ω s st () o st' () c) :
    Runs w p ω s st o st' c := by
  obtain ⟨fuel, hf⟩ := h
  exact ⟨fuel, Vizing.execO_priv_to_exec hf⟩

/-- Combined bridge: a `RunsO (Oracle.priv forbid)` run in `p₂` on `stmtMapCalls σ s` yields a
plain `Runs` run in `p₁` on `s` with the exact same outcome, final state, and cost. -/
theorem runsO_priv_mapCalls_to_runs {forbid : ℕ → Bool} {w : ℕ} {p₁ p₂ : Program} {ω : ℕ → Bool}
    {σ : ℕ → ℕ} {S : ℕ → Prop}
    (hsim : ∀ f, S f → ∃ body,
      p₁.procs[f]? = some body ∧
      p₂.procs[σ f]? = some (stmtMapCalls σ body) ∧
      ∀ g, body.Calls g → S g)
    {s : Stmt} (hs : ∀ g, s.Calls g → S g) {st st' : State} {o : Outcome} {c : ℕ}
    (h : RunsO (Oracle.priv forbid) w p₂ ω (stmtMapCalls σ s) st () o st' () c) :
    Runs w p₁ ω s st o st' c :=
  (runs_mapCalls_iff hsim hs).mp (runsO_priv_to_runs h)

/-! ### 2. Index map and call-renaming simulation for `dictModules` -/

/-- Translate procedure indices of `dictProgram` (`link dictModules`) into the indices given by
an arbitrary linker index map `idx : String → ℕ`. -/
def dictMap (idx : String → ℕ) (i : ℕ) : ℕ :=
  match (linkNames dictModules)[i]? with
  | some name => idx name
  | none => i

theorem dictIdx_lt_length {name : String} (h : name ∈ linkNames dictModules) :
    dictIdx name < dictProgram.procs.length := by
  have hlen : dictProgram.procs.length = (linkNames dictModules).length := by
    simp [dictProgram, link, linkNames]
  rw [hlen]
  exact List.idxOf_lt_length_of_mem h

theorem dictMap_dictIdx (idx : String → ℕ) {name : String} (h : name ∈ linkNames dictModules) :
    dictMap idx (dictIdx name) = idx name := by
  unfold dictMap dictIdx linkIndex
  have hlt : (linkNames dictModules).idxOf name < (linkNames dictModules).length :=
    List.idxOf_lt_length_of_mem h
  rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

/-- A procedure body `b : Body String` is closed and call-parametric in `dictModules`:
renaming `b dictIdx` by `dictMap idx` yields `b idx`, and every call target of `b dictIdx`
is a valid procedure index `< dictProgram.procs.length`. -/
private def BodyDictClosed (b : Body String) : Prop :=
  (∀ idx : String → ℕ, stmtMapCalls (dictMap idx) (b dictIdx) = b idx) ∧
  (∀ g, (b dictIdx).Calls g → g < dictProgram.procs.length)

private theorem body_ok_0 {s : Stmt} (hchk : stmtCallsIn [] s = true) :
    BodyDictClosed (fun _ => s) :=
  ⟨fun idx => mapCalls_eq_self_of_callsIn_nil hchk (dictMap idx),
   fun g hg => False.elim (by simpa using stmtCallsIn_sound hchk g hg)⟩

private theorem body_ok_1 {f : ℕ → Stmt} {n₁ : String}
    (hmap : ∀ σ a, stmtMapCalls σ (f a) = f (σ a))
    (_hchk : stmtCallsIn [0] (f 0) = true)
    (h₁ : n₁ ∈ linkNames dictModules) :
    BodyDictClosed (fun idx => f (idx n₁)) := by
  refine ⟨fun idx => by rw [hmap, dictMap_dictIdx idx h₁], fun g hg => ?_⟩
  let σ : ℕ → ℕ := fun _ => dictIdx n₁
  have heq : f (dictIdx n₁) = stmtMapCalls σ (f 0) := (hmap σ 0).symm
  dsimp only at hg
  rw [heq, stmt_calls_mapCalls_iff] at hg
  obtain ⟨g', _, rfl⟩ := hg
  exact dictIdx_lt_length h₁

/-- If `f 0 1 …` calls only the procedures `0, 1, …`, then every call target of `f a b …` is
one of `a, b, …`, so it is below any bound `L` of these values. Stating this for variables, and
not for the indices of `dictModules`, keeps the kernel from unfolding `dictIdx` when it reduces
the `if` that picks among them. -/
private theorem calls_lt_2 {f : ℕ → ℕ → Stmt}
    (hmap : ∀ σ a b, stmtMapCalls σ (f a b) = f (σ a) (σ b))
    (hchk : stmtCallsIn [0, 1] (f 0 1) = true) {L a b : ℕ}
    (ha : a < L) (hb : b < L)
    (g : ℕ) (hg : (f a b).Calls g) : g < L := by
  let σ : ℕ → ℕ := fun i => if i = 0 then a else b
  have heq : f a b = stmtMapCalls σ (f 0 1) := (hmap σ 0 1).symm
  rw [heq, stmt_calls_mapCalls_iff] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  have hmem := stmtCallsIn_sound hchk g' hg'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ha
  · exact hb

private theorem body_ok_2 {f : ℕ → ℕ → Stmt} {n₁ n₂ : String}
    (hmap : ∀ σ a b, stmtMapCalls σ (f a b) = f (σ a) (σ b))
    (hchk : stmtCallsIn [0, 1] (f 0 1) = true)
    (h₁ : n₁ ∈ linkNames dictModules) (h₂ : n₂ ∈ linkNames dictModules) :
    BodyDictClosed (fun idx => f (idx n₁) (idx n₂)) :=
  ⟨fun idx => by
    rw [hmap, dictMap_dictIdx idx h₁, dictMap_dictIdx idx h₂],
   calls_lt_2 hmap hchk (dictIdx_lt_length h₁) (dictIdx_lt_length h₂)⟩

/-- `calls_lt_2` for 3 call targets. -/
private theorem calls_lt_3 {f : ℕ → ℕ → ℕ → Stmt}
    (hmap : ∀ σ a b c, stmtMapCalls σ (f a b c) = f (σ a) (σ b) (σ c))
    (hchk : stmtCallsIn [0, 1, 2] (f 0 1 2) = true) {L a b c : ℕ}
    (ha : a < L) (hb : b < L) (hc : c < L)
    (g : ℕ) (hg : (f a b c).Calls g) : g < L := by
  let σ : ℕ → ℕ := fun i => if i = 0 then a else if i = 1 then b else c
  have heq : f a b c = stmtMapCalls σ (f 0 1 2) := (hmap σ 0 1 2).symm
  rw [heq, stmt_calls_mapCalls_iff] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  have hmem := stmtCallsIn_sound hchk g' hg'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

private theorem body_ok_3 {f : ℕ → ℕ → ℕ → Stmt} {n₁ n₂ n₃ : String}
    (hmap : ∀ σ a b c, stmtMapCalls σ (f a b c) = f (σ a) (σ b) (σ c))
    (hchk : stmtCallsIn [0, 1, 2] (f 0 1 2) = true)
    (h₁ : n₁ ∈ linkNames dictModules) (h₂ : n₂ ∈ linkNames dictModules)
    (h₃ : n₃ ∈ linkNames dictModules) :
    BodyDictClosed (fun idx => f (idx n₁) (idx n₂) (idx n₃)) :=
  ⟨fun idx => by
    rw [hmap, dictMap_dictIdx idx h₁, dictMap_dictIdx idx h₂, dictMap_dictIdx idx h₃],
   calls_lt_3 hmap hchk (dictIdx_lt_length h₁) (dictIdx_lt_length h₂) (dictIdx_lt_length h₃)⟩

/-- `calls_lt_2` for 4 call targets. -/
private theorem calls_lt_4 {f : ℕ → ℕ → ℕ → ℕ → Stmt}
    (hmap : ∀ σ a b c d, stmtMapCalls σ (f a b c d) = f (σ a) (σ b) (σ c) (σ d))
    (hchk : stmtCallsIn [0, 1, 2, 3] (f 0 1 2 3) = true) {L a b c d : ℕ}
    (ha : a < L) (hb : b < L) (hc : c < L) (hd : d < L)
    (g : ℕ) (hg : (f a b c d).Calls g) : g < L := by
  let σ : ℕ → ℕ := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have heq : f a b c d = stmtMapCalls σ (f 0 1 2 3) := (hmap σ 0 1 2 3).symm
  rw [heq, stmt_calls_mapCalls_iff] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  have hmem := stmtCallsIn_sound hchk g' hg'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem body_ok_4 {f : ℕ → ℕ → ℕ → ℕ → Stmt} {n₁ n₂ n₃ n₄ : String}
    (hmap : ∀ σ a b c d, stmtMapCalls σ (f a b c d) = f (σ a) (σ b) (σ c) (σ d))
    (hchk : stmtCallsIn [0, 1, 2, 3] (f 0 1 2 3) = true)
    (h₁ : n₁ ∈ linkNames dictModules) (h₂ : n₂ ∈ linkNames dictModules)
    (h₃ : n₃ ∈ linkNames dictModules) (h₄ : n₄ ∈ linkNames dictModules) :
    BodyDictClosed (fun idx => f (idx n₁) (idx n₂) (idx n₃) (idx n₄)) :=
  ⟨fun idx => by
    rw [hmap, dictMap_dictIdx idx h₁, dictMap_dictIdx idx h₂, dictMap_dictIdx idx h₃,
      dictMap_dictIdx idx h₄],
   calls_lt_4 hmap hchk (dictIdx_lt_length h₁) (dictIdx_lt_length h₂) (dictIdx_lt_length h₃)
     (dictIdx_lt_length h₄)⟩

/-- `calls_lt_2` for 5 call targets. -/
private theorem calls_lt_5 {f : ℕ → ℕ → ℕ → ℕ → ℕ → Stmt}
    (hmap : ∀ σ a b c d e, stmtMapCalls σ (f a b c d e) = f (σ a) (σ b) (σ c) (σ d) (σ e))
    (hchk : stmtCallsIn [0, 1, 2, 3, 4] (f 0 1 2 3 4) = true) {L a b c d e : ℕ}
    (ha : a < L) (hb : b < L) (hc : c < L) (hd : d < L) (he : e < L)
    (g : ℕ) (hg : (f a b c d e).Calls g) : g < L := by
  let σ : ℕ → ℕ := fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e
  have heq : f a b c d e = stmtMapCalls σ (f 0 1 2 3 4) := (hmap σ 0 1 2 3 4).symm
  rw [heq, stmt_calls_mapCalls_iff] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  have hmem := stmtCallsIn_sound hchk g' hg'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

private theorem body_ok_5 {f : ℕ → ℕ → ℕ → ℕ → ℕ → Stmt} {n₁ n₂ n₃ n₄ n₅ : String}
    (hmap : ∀ σ a b c d e, stmtMapCalls σ (f a b c d e) = f (σ a) (σ b) (σ c) (σ d) (σ e))
    (hchk : stmtCallsIn [0, 1, 2, 3, 4] (f 0 1 2 3 4) = true)
    (h₁ : n₁ ∈ linkNames dictModules) (h₂ : n₂ ∈ linkNames dictModules)
    (h₃ : n₃ ∈ linkNames dictModules) (h₄ : n₄ ∈ linkNames dictModules)
    (h₅ : n₅ ∈ linkNames dictModules) :
    BodyDictClosed (fun idx => f (idx n₁) (idx n₂) (idx n₃) (idx n₄) (idx n₅)) :=
  ⟨fun idx => by
    rw [hmap, dictMap_dictIdx idx h₁, dictMap_dictIdx idx h₂, dictMap_dictIdx idx h₃,
      dictMap_dictIdx idx h₄, dictMap_dictIdx idx h₅],
   calls_lt_5 hmap hchk (dictIdx_lt_length h₁) (dictIdx_lt_length h₂) (dictIdx_lt_length h₃)
     (dictIdx_lt_length h₄) (dictIdx_lt_length h₅)⟩

/-- `calls_lt_2` for 6 call targets. -/
private theorem calls_lt_6 {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt}
    (hmap : ∀ σ a b c d e h, stmtMapCalls σ (f a b c d e h) = f (σ a) (σ b) (σ c) (σ d) (σ e) (σ h))
    (hchk : stmtCallsIn [0, 1, 2, 3, 4, 5] (f 0 1 2 3 4 5) = true) {L a b c d e h : ℕ}
    (ha : a < L) (hb : b < L) (hc : c < L) (hd : d < L) (he : e < L) (hh : h < L)
    (g : ℕ) (hg : (f a b c d e h).Calls g) : g < L := by
  let σ : ℕ → ℕ := fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else
    if i = 4 then e else h
  have heq : f a b c d e h = stmtMapCalls σ (f 0 1 2 3 4 5) := (hmap σ 0 1 2 3 4 5).symm
  rw [heq, stmt_calls_mapCalls_iff] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  have hmem := stmtCallsIn_sound hchk g' hg'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hh

private theorem body_ok_6 {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Stmt} {n₁ n₂ n₃ n₄ n₅ n₆ : String}
    (hmap : ∀ σ a b c d e h,
      stmtMapCalls σ (f a b c d e h) = f (σ a) (σ b) (σ c) (σ d) (σ e) (σ h))
    (hchk : stmtCallsIn [0, 1, 2, 3, 4, 5] (f 0 1 2 3 4 5) = true)
    (h₁ : n₁ ∈ linkNames dictModules) (h₂ : n₂ ∈ linkNames dictModules)
    (h₃ : n₃ ∈ linkNames dictModules) (h₄ : n₄ ∈ linkNames dictModules)
    (h₅ : n₅ ∈ linkNames dictModules) (h₆ : n₆ ∈ linkNames dictModules) :
    BodyDictClosed (fun idx => f (idx n₁) (idx n₂) (idx n₃) (idx n₄) (idx n₅) (idx n₆)) :=
  ⟨fun idx => by
    rw [hmap, dictMap_dictIdx idx h₁, dictMap_dictIdx idx h₂, dictMap_dictIdx idx h₃,
      dictMap_dictIdx idx h₄, dictMap_dictIdx idx h₅, dictMap_dictIdx idx h₆],
   calls_lt_6 hmap hchk (dictIdx_lt_length h₁) (dictIdx_lt_length h₂) (dictIdx_lt_length h₃)
     (dictIdx_lt_length h₄) (dictIdx_lt_length h₅) (dictIdx_lt_length h₆)⟩

private theorem mod_ok_driver : ∀ nb ∈ dictDriverMod.procs, BodyDictClosed nb.2 := by
  intro nb hnb
  simp only [dictDriverMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
  rcases hnb with rfl | rfl | rfl | rfl <;> dsimp only
  · refine body_ok_5 (fun _ _ _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact body_ok_0 rfl
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)
  · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)

private theorem mod_ok_ops1 : ∀ nb ∈ dictOps1Mod.procs, BodyDictClosed nb.2 := by
  intro nb hnb
  simp only [dictOps1Mod, List.mem_cons, List.not_mem_nil, or_false] at hnb
  rcases hnb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · refine body_ok_4 (fun _ _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide) (by decide)
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)
  · refine body_ok_4 (fun _ _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide) (by decide)

private theorem mod_ok_bgStep : ∀ nb ∈ dictBgStepMod.procs, BodyDictClosed nb.2 := by
  intro nb hnb
  simp only [dictBgStepMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
  rcases hnb with rfl | rfl <;> dsimp only
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)
  · refine body_ok_6 (fun _ _ _ _ _ _ _ => rfl) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem mod_ok_bg2 : ∀ nb ∈ dictBg2Mod.procs, BodyDictClosed nb.2 := by
  intro nb hnb
  simp only [dictBg2Mod, List.mem_cons, List.not_mem_nil, or_false] at hnb
  rcases hnb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · exact body_ok_0 rfl
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)

private theorem mod_ok_bg1 : ∀ nb ∈ dictBg1Mod.procs, BodyDictClosed nb.2 := by
  intro nb hnb
  simp only [dictBg1Mod, List.mem_cons, List.not_mem_nil, or_false] at hnb
  rcases hnb with rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · exact body_ok_0 rfl
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · exact body_ok_0 rfl
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · exact body_ok_0 rfl

private theorem mod_ok_create : ∀ nb ∈ dictCreateMod.procs, BodyDictClosed nb.2 := by
  intro nb hnb
  simp only [dictCreateMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
  rcases hnb with rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)
  · refine body_ok_4 (fun _ _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide) (by decide)
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)

private theorem mod_ok_rehash : ∀ nb ∈ dictRehashMod.procs, BodyDictClosed nb.2 := by
  intro nb hnb
  simp only [dictRehashMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
  rcases hnb with rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · refine body_ok_4 (fun _ _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide) (by decide)
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)
  · exact body_ok_0 rfl
  · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)

private theorem mod_ok_table : ∀ nb ∈ dictTableMod.procs, BodyDictClosed nb.2 := by
  intro nb hnb
  simp only [dictTableMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
  rcases hnb with rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
  · exact body_ok_0 rfl
  · exact body_ok_0 rfl
  · exact body_ok_0 rfl
  · exact body_ok_0 rfl

private theorem mod_ok_mr : ∀ nb ∈ dictMRMod.procs, BodyDictClosed nb.2 := by
  intro nb hnb
  simp only [dictMRMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
  rcases hnb with rfl | rfl | rfl <;> dsimp only
  · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)
  · refine body_ok_5 (fun _ _ _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)

private theorem mod_ok_prime_hash_arith :
    (∀ nb ∈ dictPrimeMod.procs, BodyDictClosed nb.2) ∧
    (∀ nb ∈ dictHashMod.procs, BodyDictClosed nb.2) ∧
    (∀ nb ∈ dictArithMod.procs, BodyDictClosed nb.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro nb hnb
    simp only [dictPrimeMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
    rcases hnb with rfl | rfl <;> dsimp only
    · refine body_ok_2 (fun _ _ _ => rfl) rfl (by decide) (by decide)
    · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)
  · intro nb hnb
    simp only [dictHashMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
    rcases hnb with rfl | rfl | rfl | rfl <;> dsimp only
    · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)
    · refine body_ok_5 (fun _ _ _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)
    · refine body_ok_4 (fun _ _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide) (by decide)
  · intro nb hnb
    simp only [dictArithMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
    rcases hnb with rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · refine body_ok_4 (fun _ _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide) (by decide)
    · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)
    · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)
    · exact body_ok_0 rfl
    · exact body_ok_0 rfl

private theorem mod_ok_util_rand_div :
    (∀ nb ∈ dictUtilMod.procs, BodyDictClosed nb.2) ∧
    (∀ nb ∈ dictRandMod.procs, BodyDictClosed nb.2) ∧
    (∀ nb ∈ dictLimbsDivMod.procs, BodyDictClosed nb.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro nb hnb
    simp only [dictUtilMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
    rcases hnb with rfl | rfl | rfl | rfl <;> dsimp only
    · refine body_ok_3 (fun _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide)
    · exact body_ok_0 rfl
    · exact body_ok_0 rfl
    · exact body_ok_0 rfl
  · intro nb hnb
    simp only [dictRandMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
    rcases hnb with rfl | rfl <;> dsimp only
    · refine body_ok_1 (fun _ _ => rfl) rfl (by decide)
    · exact body_ok_0 rfl
  · intro nb hnb
    simp only [dictLimbsDivMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
    rcases hnb with rfl | rfl <;> dsimp only
    · refine body_ok_4 (fun _ _ _ _ _ => rfl) rfl (by decide) (by decide) (by decide) (by decide)
    · exact body_ok_0 rfl

private theorem mod_ok_std :
    (∀ nb ∈ limbsMulMod.procs, BodyDictClosed nb.2) ∧
    (∀ nb ∈ limbsBitsMod.procs, BodyDictClosed nb.2) ∧
    (∀ nb ∈ limbsMod.procs, BodyDictClosed nb.2) ∧
    (∀ nb ∈ arrayMod.procs, BodyDictClosed nb.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nb hnb
    simp only [limbsMulMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
    rcases hnb with rfl; exact body_ok_0 rfl
  · intro nb hnb
    simp only [limbsBitsMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
    rcases hnb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact body_ok_0 rfl
  · intro nb hnb
    simp only [limbsMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
    rcases hnb with rfl | rfl | rfl | rfl <;> exact body_ok_0 rfl
  · intro nb hnb
    simp only [arrayMod, List.mem_cons, List.not_mem_nil, or_false] at hnb
    rcases hnb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact body_ok_0 rfl

private theorem dictModules_body_ok {m : Module String} (hm : m ∈ dictModules)
    {name : String} {b : Body String} (hb : (name, b) ∈ m.procs) :
    BodyDictClosed b := by
  simp only [dictModules, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mod_ok_driver _ hb
  · exact mod_ok_ops1 _ hb
  · exact mod_ok_bgStep _ hb
  · exact mod_ok_bg2 _ hb
  · exact mod_ok_bg1 _ hb
  · exact mod_ok_create _ hb
  · exact mod_ok_rehash _ hb
  · exact mod_ok_table _ hb
  · exact mod_ok_mr _ hb
  · exact mod_ok_prime_hash_arith.1 _ hb
  · exact mod_ok_prime_hash_arith.2.1 _ hb
  · exact mod_ok_prime_hash_arith.2.2 _ hb
  · exact mod_ok_util_rand_div.1 _ hb
  · exact mod_ok_util_rand_div.2.1 _ hb
  · exact mod_ok_util_rand_div.2.2 _ hb
  · exact mod_ok_std.1 _ hb
  · exact mod_ok_std.2.1 _ hb
  · exact mod_ok_std.2.2.1 _ hb
  · exact mod_ok_std.2.2.2 _ hb

/-- Core simulation hypothesis between `dictProgram` (at `dictIdx`) and any enclosing program `p`
placing every module of `dictModules` at `idx`. -/
theorem dictModules_sim {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    ∀ f, f < dictProgram.procs.length → ∃ body,
      dictProgram.procs[f]? = some body ∧
      p.procs[dictMap idx f]? = some (stmtMapCalls (dictMap idx) body) ∧
      ∀ g, body.Calls g → g < dictProgram.procs.length := by
  intro f hf
  have hf_lp : f < (linkProcs dictModules).length := by
    simpa [dictProgram, link] using hf
  set q := (linkProcs dictModules)[f]'hf_lp
  have hq_mem : q ∈ linkProcs dictModules := List.getElem_mem hf_lp
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq_mem
  obtain ⟨hmap, hcalls⟩ := dictModules_body_ok hm (name := q.1) (b := q.2) hqm
  have hdict_get : dictProgram.procs[f]? = some (q.2 dictIdx) := by
    simp only [dictProgram, link, dictIdx, List.getElem?_map, List.getElem?_eq_getElem hf_lp,
      Option.map_some, q]
  have hname_get : (linkNames dictModules)[f]? = some q.1 := by
    simp only [linkNames, List.getElem?_map, List.getElem?_eq_getElem hf_lp, Option.map_some, q]
  have hmap_f : dictMap idx f = idx q.1 := by
    simp only [dictMap, hname_get]
  have hp_get : p.procs[idx q.1]? = some (q.2 idx) := (hplaced m hm).get hqm
  refine ⟨q.2 dictIdx, hdict_get, ?_, hcalls⟩
  rw [hmap_f, hmap idx, hp_get]

/-! ### 3. Main transfer theorems for any placing `(p, idx)` -/

/-- Exact `exec` equality between `b idx` in any placing program `p` and `b dictIdx` in
`dictProgram`, for every procedure `(name, b)` of every module `m ∈ dictModules`. -/
theorem dictModules_exec_eq {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {m : Module String} (hm : m ∈ dictModules)
    {name : String} {b : Body String} (hb : (name, b) ∈ m.procs)
    (ω : ℕ → Bool) (fuel : ℕ) (st : State) :
    exec w p ω fuel (b idx) st = exec w dictProgram ω fuel (b dictIdx) st := by
  obtain ⟨hmap, hcalls⟩ := dictModules_body_ok hm hb
  rw [← hmap idx]
  exact exec_mapCalls_eq (dictModules_sim hplaced) fuel hcalls st

/-- Exact `execO (Oracle.priv forbid)` equality between `b idx` in any placing program `p` and
`b dictIdx` in `dictProgram`, for every procedure `(name, b)` of every module `m ∈ dictModules`. -/
theorem dictModules_execO_priv_eq {forbid : ℕ → Bool} {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {m : Module String} (hm : m ∈ dictModules)
    {name : String} {b : Body String} (hb : (name, b) ∈ m.procs)
    (ω : ℕ → Bool) (fuel : ℕ) (st : State) :
    execO (Oracle.priv forbid) w p ω fuel (b idx) st () =
      execO (Oracle.priv forbid) w dictProgram ω fuel (b dictIdx) st () := by
  obtain ⟨hmap, hcalls⟩ := dictModules_body_ok hm hb
  rw [← hmap idx]
  exact execO_priv_mapCalls_eq (dictModules_sim hplaced) fuel hcalls st

/-- `Runs` equivalence between `b idx` in any placing program `p` and `b dictIdx` in `dictProgram`. -/
theorem dictModules_runs_iff {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {m : Module String} (hm : m ∈ dictModules)
    {name : String} {b : Body String} (hb : (name, b) ∈ m.procs)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    Runs w p ω (b idx) st o st' c ↔ Runs w dictProgram ω (b dictIdx) st o st' c := by
  simp only [Runs, dictModules_exec_eq hplaced hm hb]

/-- `RunsO (Oracle.priv forbid)` equivalence between `b idx` in any placing program `p` and
`b dictIdx` in `dictProgram`. -/
theorem dictModules_runsO_priv_iff {forbid : ℕ → Bool} {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {m : Module String} (hm : m ∈ dictModules)
    {name : String} {b : Body String} (hb : (name, b) ∈ m.procs)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ} :
    RunsO (Oracle.priv forbid) w p ω (b idx) st () o st' () c ↔
      RunsO (Oracle.priv forbid) w dictProgram ω (b dictIdx) st () o st' () c := by
  simp only [RunsO, dictModules_execO_priv_eq hplaced hm hb]

/-- Direct bridge from a `RunsO (Oracle.priv forbid)` run of any `dictModules` procedure in an
enclosing program `p` to a plain `Runs` run of the same procedure in `dictProgram`. -/
theorem dictModules_runsO_priv_to_dictProgram_runs {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {m : Module String} (hm : m ∈ dictModules)
    {name : String} {b : Body String} (hb : (name, b) ∈ m.procs)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : RunsO (Oracle.priv forbid) w p ω (b idx) st () o st' () c) :
    Runs w dictProgram ω (b dictIdx) st o st' c :=
  (dictModules_runs_iff hplaced hm hb).mp (runsO_priv_to_runs hrun)

/-- Any run of a deterministic procedure of `dictModules` (`isDictDet (dictIdx name) = true`)
in any placing program `p` preserves the random-tape position `st'.pos = st.pos`. -/
theorem dictModules_det_pos_eq {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {m : Module String} (hm : m ∈ dictModules)
    {name : String} {b : Body String} (hb : (name, b) ∈ m.procs)
    (hdet : isDictDet (dictIdx name) = true)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : Runs w p ω (b idx) st o st' c) :
    st'.pos = st.pos := by
  have hproc : dictProgram.procs[dictIdx name]? = some (b dictIdx) :=
    (link_placed dictModules_nodup hm).get hb
  exact dictProgram_det_pos_eq hdet hproc ((dictModules_runs_iff hplaced hm hb).mp hrun)

/-- Same deterministic tape-position preservation for `RunsO (Oracle.priv forbid)` runs. -/
theorem dictModules_det_pos_eq_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ}
    {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {m : Module String} (hm : m ∈ dictModules)
    {name : String} {b : Body String} (hb : (name, b) ∈ m.procs)
    (hdet : isDictDet (dictIdx name) = true)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {c : ℕ}
    (hrun : RunsO (Oracle.priv forbid) w p ω (b idx) st () o st' () c) :
    st'.pos = st.pos :=
  dictModules_det_pos_eq hplaced hm hb hdet (runsO_priv_to_runs hrun)

end Vizing.Dict
