module

public import Vizing.Dict.DictUniformPriv
public import Vizing.DictWrap.OneSession

/-!
# Private-memory backend instantiation for `rdictProgram` and linked programs (`BackendPriv`)

Discharges `DictBackendPriv` (`Vizing/DictWrap/Defs.lean`) and `RDictPlaced` from the uniform
`w`-independent `MeetsPriv` specifications of `dictModules` (`Vizing/Dict/DictUniformPriv.lean`),
fixing a single universal attempt-cost constant `K_rdictAttempt` independent of the word size `w`,
the enclosing program `p`, and the linker index map `idx`:

1. Uniform `w`-independent constants `K_rdictOp` and `K_rdictAttempt` matching
   `DictBackendPriv.opConst` and `rdictAttemptCostK` definitionally (`rfl`),
2. Uniform `DictBackendPriv` and `RDictPlaced` definitions for any program placing `dictModules` /
   `rdictModules` (`dictModules_backendPriv_uniform`, `rdictModules_placed_with_uniform`,
   `rdictModules_placed_uniform`, `rdictModules_placed_of_link_uniform`) and for `rdictProgram`
   (`rdictProgram_backendPriv_uniform`, `rdictProgram_placed_uniform`),
3. Uniform-constant `rdictOracle` combination bridges
   (`rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1_uniform`,
   `rdict_combine_omeetsP_rdictOracle_noClear_corollary_C_1_uniform`, and their `_of_link_uniform`
   forms) with `K_rdictAttempt` directly in place of `rdictAttemptCostK R.B`,
4. Backwards-compatible `Nonempty`-returning wrappers (`dictModules_backendPriv`,
   `rdictProgram_backendPriv`, `rdictModules_placed_with`, `rdictModules_placed`,
   `rdictModules_placed_of_link`, `rdictProgram_placed`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.Dict Vizing.DS9

namespace Vizing.DictWrap

/-! ### 1. Fixed `w`-independent backend and attempt cost constants -/

/-- Fixed `w`-independent `O(1)` fast-operation cost constant matching `DictBackendPriv.opConst`
for any program placing `dictModules`. -/
def K_rdictOp : ℕ :=
  max (K_dictFindFast + K_dictInsertNewFast) (K_dictPoolScan * K0) + 160

/-- Fixed `w`-independent per-attempt cost constant matching `rdictAttemptCostK` for any program
placing `dictModules`. -/
def K_rdictAttempt : ℕ :=
  (K_dictCreate + K_dictClear + 40) +
  (K_dictClear + K_dictCreate + K_rdictOp + 90) +
  K_rdictOp + 15000

/-! ### 2. Uniform `DictBackendPriv` and `RDictPlaced` definitions -/

/-- Package `DictProgramSpecsPriv w p idx` as a `DictBackendPriv` record. -/
def dictBackendPriv_of_specsPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (S : DictProgramSpecsPriv w p idx) :
    DictBackendPriv w p (idx "dictCreate") (idx "dictClear")
      (idx "dictLookup") (idx "dictDelete") (idx "dictInsert") (idx "dictEnum") where
  K_cr := S.K_cr
  K_clr := S.K_clr
  K_ps := S.K_ps
  K_ff := S.K_ff
  K_inf := S.K_inf
  hCreate := S.hCreate
  hClear := S.hClear
  hLookup := S.hLookup
  hDelete := S.hDelete
  hInsert := S.hInsert
  hEnum := S.hEnum

/-- Uniform `w`-independent `DictBackendPriv` for any program `p` placing `dictModules` at `idx`
and any word size `w` with `2 < 2 ^ w`. -/
def dictModules_backendPriv_uniform {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    DictBackendPriv w p (idx "dictCreate") (idx "dictClear")
      (idx "dictLookup") (idx "dictDelete") (idx "dictInsert") (idx "dictEnum") :=
  dictBackendPriv_of_specsPriv (dictModules_specsPriv_uniform hw hplaced)

@[simp] theorem dictModules_backendPriv_uniform_opConst {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    (dictModules_backendPriv_uniform hw hplaced).opConst = K_rdictOp := rfl

@[simp] theorem rdictAttemptCostK_dictModules_backendPriv_uniform {w : ℕ} {p : Program}
    {idx : String → ℕ} (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    rdictAttemptCostK (dictModules_backendPriv_uniform hw hplaced) = K_rdictAttempt := rfl

/-- Uniform `w`-independent `DictBackendPriv` for `rdictProgram` and any word size `w` with
`2 < 2 ^ w`. -/
def rdictProgram_backendPriv_uniform {w : ℕ} (hw : 2 < 2 ^ w) :
    DictBackendPriv w rdictProgram (rdictIdx "dictCreate") (rdictIdx "dictClear")
      (rdictIdx "dictLookup") (rdictIdx "dictDelete") (rdictIdx "dictInsert")
      (rdictIdx "dictEnum") :=
  dictModules_backendPriv_uniform hw fun _ hm =>
    link_placed rdictModules_nodup (List.mem_cons_of_mem _ hm)

@[simp] theorem rdictAttemptCostK_rdictProgram_backendPriv_uniform {w : ℕ} (hw : 2 < 2 ^ w) :
    rdictAttemptCostK (rdictProgram_backendPriv_uniform hw) = K_rdictAttempt := rfl

/-- Uniform `w`-independent `RDictPlaced` for any program `p` placing `rdictModules` at `idx`,
at minimum capacity `kMin` and any word size `w` with `2 < 2 ^ w`, with
`rdictAttemptCostK (...).B = K_rdictAttempt`. -/
def rdictModules_placed_with_uniform {w : ℕ} {p : Program} {idx : String → ℕ} (kMin : ℕ)
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ rdictModules, m.Placed p idx) :
    RDictPlaced w p (rdictProcsOfWith idx kMin) :=
  rdictPlaced_of_placed_with kMin
    (hplaced rdictMod (List.mem_cons_self ..))
    (dictModules_backendPriv_uniform hw fun m hm => hplaced m (List.mem_cons_of_mem _ hm))

@[simp] theorem rdictAttemptCostK_rdictModules_placed_with_uniform {w : ℕ} {p : Program}
    {idx : String → ℕ} (kMin : ℕ) (hw : 2 < 2 ^ w)
    (hplaced : ∀ m ∈ rdictModules, m.Placed p idx) :
    rdictAttemptCostK (rdictModules_placed_with_uniform kMin hw hplaced).B = K_rdictAttempt := rfl

/-- Uniform `w`-independent `RDictPlaced` (at `rdictKMin`) for any program `p` placing
`rdictModules` at `idx` and any word size `w` with `2 < 2 ^ w`, with
`rdictAttemptCostK (...).B = K_rdictAttempt`. -/
def rdictModules_placed_uniform {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ rdictModules, m.Placed p idx) :
    RDictPlaced w p (rdictProcsOf idx) :=
  rdictModules_placed_with_uniform rdictKMin hw hplaced

@[simp] theorem rdictAttemptCostK_rdictModules_placed_uniform {w : ℕ} {p : Program}
    {idx : String → ℕ} (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ rdictModules, m.Placed p idx) :
    rdictAttemptCostK (rdictModules_placed_uniform hw hplaced).B = K_rdictAttempt := rfl

/-- Uniform `w`-independent `RDictPlaced` for any linked program `link ms` whose module names are
duplicate-free and that contains `rdictModules`, for any word size `w` with `2 < 2 ^ w`, with
`rdictAttemptCostK (...).B = K_rdictAttempt`. -/
def rdictModules_placed_of_link_uniform {w : ℕ} {ms : List (Module String)}
    (hw : 2 < 2 ^ w) (hnd : (linkNames ms).Nodup)
    (hsub : ∀ m ∈ rdictModules, m ∈ ms) :
    RDictPlaced w (link ms) (rdictProcsOf (linkIndex ms)) :=
  rdictModules_placed_uniform hw fun m hm => link_placed hnd (hsub m hm)

@[simp] theorem rdictAttemptCostK_rdictModules_placed_of_link_uniform {w : ℕ}
    {ms : List (Module String)} (hw : 2 < 2 ^ w) (hnd : (linkNames ms).Nodup)
    (hsub : ∀ m ∈ rdictModules, m ∈ ms) :
    rdictAttemptCostK (rdictModules_placed_of_link_uniform hw hnd hsub).B = K_rdictAttempt := rfl

/-- Uniform `w`-independent `RDictPlaced` for `rdictProgram` and any word size `w` with
`2 < 2 ^ w`, with `rdictAttemptCostK (...).B = K_rdictAttempt`. -/
def rdictProgram_placed_uniform {w : ℕ} (hw : 2 < 2 ^ w) :
    RDictPlaced w rdictProgram (rdictProcsOf rdictIdx) :=
  rdictPlaced_of_rdictProgram (rdictProgram_backendPriv_uniform hw)

@[simp] theorem rdictAttemptCostK_rdictProgram_placed_uniform {w : ℕ} (hw : 2 < 2 ^ w) :
    rdictAttemptCostK (rdictProgram_placed_uniform hw).B = K_rdictAttempt := rfl

/-! ### 3. Uniform-constant `rdictOracle` combination bridges (Theorem 1.1 & Corollary C.1) -/

/-- **Uniform-constant `Vizing.DS9.rdictOracle` Theorem 1.1 bridge (no `rdictClear` calls)**:
for any program `p` placing `rdictModules` at `idx` and proved directly under
`Vizing.DS9.rdictOracle w (rdictProcsOf idx) isPriv`, produces a single-tape `RunsTo` bound using
the fixed `w`-independent attempt-cost constant `K_rdictAttempt` in place of
`rdictAttemptCostK R.B`. -/
theorem rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1_uniform {α : Type*} {w : ℕ}
    {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w)
    (hplaced : ∀ m ∈ rdictModules, m.Placed p idx)
    (H56 : DictProp56Hyp w p (idx "dictCreate") (idx "dictLookup")
      (idx "dictDelete") (idx "dictInsert"))
    (hKmin : 8 * H56.C_fail ≤ rdictKMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {δ_alg : α → List ℕ → Vizing.DS9.DictState → ENNReal}
    (hhash0 : (rdictProcsOf idx).isHash 0 = false)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ (rdictProcsOf idx).fClear)
    (hp : OMeetsP (rdictOracle w (rdictProcsOf idx) isPriv) w p 0
      (entryOSpecFor (rdictOracle w (rdictProcsOf idx) isPriv) w enc Valid T_A GoodO) δ_alg)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    (n d : ℕ) :
    1 - (δ_alg x [(enc x).length] ds₀ + ((max n 2 : ENNReal)⁻¹ ^ d) / 2) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A x + 2) + rdictTimeOneThm11 K_rdictAttempt n d (T_A x) K} :=
  rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1
    (rdictModules_placed_uniform hw hplaced) H56 rfl rfl rfl hKmin hPrivCap
    hhash0 hNoClear hp hvalid hclosed hlen hwords hpriv_in hGood n d

/-- **Uniform-constant `Vizing.DS9.rdictOracle` Corollary C.1 bridge (no `rdictClear` calls)**:
for any program `p` placing `rdictModules` at `idx` and proved directly under
`Vizing.DS9.rdictOracle w (rdictProcsOf idx) isPriv`, with `hnK : n ≤ 2 * K`, produces a
single-tape `RunsTo` bound using the fixed `w`-independent attempt-cost constant `K_rdictAttempt`
in place of `rdictAttemptCostK R.B`. -/
theorem rdict_combine_omeetsP_rdictOracle_noClear_corollary_C_1_uniform {α : Type*} {w : ℕ}
    {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w)
    (hplaced : ∀ m ∈ rdictModules, m.Placed p idx)
    (H56 : DictProp56Hyp w p (idx "dictCreate") (idx "dictLookup")
      (idx "dictDelete") (idx "dictInsert"))
    (hKmin : 8 * H56.C_fail ≤ rdictKMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {δ_alg : α → List ℕ → Vizing.DS9.DictState → ENNReal}
    (hhash0 : (rdictProcsOf idx).isHash 0 = false)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ (rdictProcsOf idx).fClear)
    (hp : OMeetsP (rdictOracle w (rdictProcsOf idx) isPriv) w p 0
      (entryOSpecFor (rdictOracle w (rdictProcsOf idx) isPriv) w enc Valid T_A GoodO) δ_alg)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    {n : ℕ} (hnK : n ≤ 2 * K) (d : ℕ) :
    1 - (δ_alg x [(enc x).length] ds₀ + ((max n 2 : ENNReal)⁻¹ ^ d) / 2) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A x + 2) + rdictTimeOneCorC1 K_rdictAttempt H56.C_fail d (T_A x) K} :=
  rdict_combine_omeetsP_rdictOracle_noClear_corollary_C_1
    (rdictModules_placed_uniform hw hplaced) H56 rfl rfl rfl hKmin hPrivCap
    hhash0 hNoClear hp hvalid hclosed hlen hwords hpriv_in hGood hnK d

/-- Linked-program specialization of
`rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1_uniform`. -/
theorem rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1_of_link_uniform {α : Type*} {w : ℕ}
    {ms : List (Module String)}
    (hw : 2 < 2 ^ w)
    (hnd : (linkNames ms).Nodup)
    (hsub : ∀ m ∈ rdictModules, m ∈ ms)
    (H56 : DictProp56Hyp w (link ms) (linkIndex ms "dictCreate") (linkIndex ms "dictLookup")
      (linkIndex ms "dictDelete") (linkIndex ms "dictInsert"))
    (hKmin : 8 * H56.C_fail ≤ rdictKMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {δ_alg : α → List ℕ → Vizing.DS9.DictState → ENNReal}
    (hhash0 : (rdictProcsOf (linkIndex ms)).isHash 0 = false)
    (hNoClear : ∀ g, (link ms).Reaches 0 g → g ≠ (rdictProcsOf (linkIndex ms)).fClear)
    (hp : OMeetsP (rdictOracle w (rdictProcsOf (linkIndex ms)) isPriv) w (link ms) 0
      (entryOSpecFor (rdictOracle w (rdictProcsOf (linkIndex ms)) isPriv) w enc Valid T_A GoodO)
      δ_alg)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    (n d : ℕ) :
    1 - (δ_alg x [(enc x).length] ds₀ + ((max n 2 : ENNReal)⁻¹ ^ d) / 2) ≤
      coins {ω | ∃ out cost, RunsTo w (link ms) (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A x + 2) + rdictTimeOneThm11 K_rdictAttempt n d (T_A x) K} :=
  rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1_uniform
    hw (fun m hm => link_placed hnd (hsub m hm)) H56 hKmin hPrivCap
    hhash0 hNoClear hp hvalid hclosed hlen hwords hpriv_in hGood n d

/-- Linked-program specialization of
`rdict_combine_omeetsP_rdictOracle_noClear_corollary_C_1_uniform`. -/
theorem rdict_combine_omeetsP_rdictOracle_noClear_corollary_C_1_of_link_uniform {α : Type*} {w : ℕ}
    {ms : List (Module String)}
    (hw : 2 < 2 ^ w)
    (hnd : (linkNames ms).Nodup)
    (hsub : ∀ m ∈ rdictModules, m ∈ ms)
    (H56 : DictProp56Hyp w (link ms) (linkIndex ms "dictCreate") (linkIndex ms "dictLookup")
      (linkIndex ms "dictDelete") (linkIndex ms "dictInsert"))
    (hKmin : 8 * H56.C_fail ≤ rdictKMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {δ_alg : α → List ℕ → Vizing.DS9.DictState → ENNReal}
    (hhash0 : (rdictProcsOf (linkIndex ms)).isHash 0 = false)
    (hNoClear : ∀ g, (link ms).Reaches 0 g → g ≠ (rdictProcsOf (linkIndex ms)).fClear)
    (hp : OMeetsP (rdictOracle w (rdictProcsOf (linkIndex ms)) isPriv) w (link ms) 0
      (entryOSpecFor (rdictOracle w (rdictProcsOf (linkIndex ms)) isPriv) w enc Valid T_A GoodO)
      δ_alg)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    {n : ℕ} (hnK : n ≤ 2 * K) (d : ℕ) :
    1 - (δ_alg x [(enc x).length] ds₀ + ((max n 2 : ENNReal)⁻¹ ^ d) / 2) ≤
      coins {ω | ∃ out cost, RunsTo w (link ms) (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A x + 2) + rdictTimeOneCorC1 K_rdictAttempt H56.C_fail d (T_A x) K} :=
  rdict_combine_omeetsP_rdictOracle_noClear_corollary_C_1_uniform
    hw (fun m hm => link_placed hnd (hsub m hm)) H56 hKmin hPrivCap
    hhash0 hNoClear hp hvalid hclosed hlen hwords hpriv_in hGood hnK d

/-! ### 4. Existential (`Nonempty`) wrappers -/

/-- Every program placing `dictModules` satisfies `DictBackendPriv` for any word size `w` with
`2 < 2 ^ w`. -/
theorem dictModules_backendPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    Nonempty (DictBackendPriv w p (idx "dictCreate") (idx "dictClear")
      (idx "dictLookup") (idx "dictDelete") (idx "dictInsert") (idx "dictEnum")) :=
  ⟨dictModules_backendPriv_uniform hw hplaced⟩

/-- `rdictProgram` satisfies `DictBackendPriv` for any word size `w` with `2 < 2 ^ w`. -/
theorem rdictProgram_backendPriv {w : ℕ} (hw : 2 < 2 ^ w) :
    Nonempty (DictBackendPriv w rdictProgram (rdictIdx "dictCreate") (rdictIdx "dictClear")
      (rdictIdx "dictLookup") (rdictIdx "dictDelete") (rdictIdx "dictInsert")
      (rdictIdx "dictEnum")) :=
  ⟨rdictProgram_backendPriv_uniform hw⟩

/-- Every program placing `rdictModules` satisfies `RDictPlaced` at any minimum capacity `kMin`
for any word size `w` with `2 < 2 ^ w`, with no backend hypothesis remaining. -/
theorem rdictModules_placed_with {w : ℕ} {p : Program} {idx : String → ℕ} (kMin : ℕ)
    (hw : 2 < 2 ^ w)
    (hplaced : ∀ m ∈ rdictModules, m.Placed p idx) :
    Nonempty (RDictPlaced w p (rdictProcsOfWith idx kMin)) :=
  ⟨rdictModules_placed_with_uniform kMin hw hplaced⟩

/-- Every program placing `rdictModules` satisfies `RDictPlaced` (at `rdictKMin`) for any word
size `w` with `2 < 2 ^ w`, with no backend hypothesis remaining. -/
theorem rdictModules_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w)
    (hplaced : ∀ m ∈ rdictModules, m.Placed p idx) :
    Nonempty (RDictPlaced w p (rdictProcsOf idx)) :=
  ⟨rdictModules_placed_uniform hw hplaced⟩

/-- Any linked program `link ms` whose module names are duplicate-free and that contains all
modules of `rdictModules` satisfies `RDictPlaced` for any word size `w` with `2 < 2 ^ w`. -/
theorem rdictModules_placed_of_link {w : ℕ} {ms : List (Module String)}
    (hw : 2 < 2 ^ w)
    (hnd : (linkNames ms).Nodup)
    (hsub : ∀ m ∈ rdictModules, m ∈ ms) :
    Nonempty (RDictPlaced w (link ms) (rdictProcsOf (linkIndex ms))) :=
  ⟨rdictModules_placed_of_link_uniform hw hnd hsub⟩

/-- `rdictProgram` satisfies `RDictPlaced` for any word size `w` with `2 < 2 ^ w`, with no
backend hypothesis remaining. -/
theorem rdictProgram_placed {w : ℕ} (hw : 2 < 2 ^ w) :
    Nonempty (RDictPlaced w rdictProgram (rdictProcsOf rdictIdx)) :=
  ⟨rdictProgram_placed_uniform hw⟩

end Vizing.DictWrap
