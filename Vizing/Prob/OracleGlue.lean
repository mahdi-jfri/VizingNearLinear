module

public import WordRAM.Sep.OracleSpec
public import WordRAM.Sep.OracleProbSpec
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic

/-!
# Oracle-parametric procedure specifications (`MeetsPriv`)

Procedures that run inside a program calling a randomized dictionary oracle
(`Oracle.ofModel isHash isPriv M`) must never read or write the dictionary's private memory region
`isPriv`. Because standard `Meets` (`WordRAM.exec`) allows reading unowned cells, `Meets.toOracle`
only transfers when `O.isPriv = fun _ => false`.

This file defines the private-region-parametric judgment
`MeetsPriv w p f S := ∀ isPriv, OMeets (Oracle.priv isPriv) w p f (S.toOSpec Unit)` and its big-O
version `MeetsPrivO`, together with:

* `MeetsPriv.meets` / `MeetsPrivO.meetsO`: specialization at `isPriv = fun _ => false` to recover
  standard `Meets` / `MeetsO`.
* `MeetsPriv.toOracle` / `MeetsPrivO.toOracle` / `OMeets.priv_toOracle`: transfer to any oracle
  `O : Oracle σ` with `p.NoOracle O f`, for arbitrary `O.isPriv`.
* `MeetsPriv.priv`: instantiation at a fixed `isPriv` so `sep_step` / `sep_run` inside an `OSE`
  proof under `Oracle.priv isPriv` finds a `MeetsPriv` callee.
* Structural rules (`MeetsPriv.conseq`, `MeetsPriv.weaken`, `MeetsPriv.withCost_mono`,
  `meetsPriv_of_below`), call-graph helpers (`Program.noOracle_of_closed`,
  `Program.noOracle_of_directCalls`, `Program.noOracle_of_noCalls`), and `fill_meetsPriv` for
  `WordRAM.Std.fill`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

universe u v

/-! ### Basic `Oracle.priv` and `Spec.toOSpec` equations -/

@[simp] theorem oracle_priv_isPriv (isPriv : ℕ → Bool) :
    (Oracle.priv isPriv).isPriv = isPriv := rfl

@[simp] theorem oracle_priv_call (isPriv : ℕ → Bool) (f : ℕ) :
    (Oracle.priv isPriv).call f = none := rfl

theorem oracle_priv_false : Oracle.priv (fun _ => false) = Oracle.none := rfl

theorem spec_toOSpec_withCost {α : Type u} (S : Spec α) (T : α → List ℕ → ℕ) (σ : Type) :
    (S.withCost T).toOSpec σ = (S.toOSpec σ).withCost T := rfl

theorem spec_toOSpec_below {α : Type u} (S : Spec α) (μ : α → List ℕ → ℕ) (n : ℕ) (σ : Type) :
    (S.below μ n).toOSpec σ = (S.toOSpec σ).below μ n := rfl

/-! ### `MeetsPriv` and `MeetsPrivO` -/

/-- Procedure `f` of `p` meets `S` at word size `w` while respecting every private memory region
`isPriv : ℕ → Bool` (never loading from or storing to any address with `isPriv a = true`). -/
def MeetsPriv {α : Type u} (w : ℕ) (p : Program) (f : ℕ) (S : Spec α) : Prop :=
  ∀ isPriv, OMeets (Oracle.priv isPriv) w p f (S.toOSpec Unit)

/-- Big-O form of `MeetsPriv`: there is a single constant `K` (independent of `isPriv`) such that
procedure `f` meets `S` at cost at most `K * g` for every private memory region `isPriv`. -/
def MeetsPrivO {α : Type u} (w : ℕ) (p : Program) (f : ℕ) (S : Spec α)
    (g : α → List ℕ → ℕ) : Prop :=
  ∃ K : ℕ, MeetsPriv w p f (S.withCost fun x args => K * g x args)

namespace MeetsPriv

variable {α : Type u} {w : ℕ} {p : Program} {f : ℕ}

/-- Instantiate `MeetsPriv` at a fixed `isPriv`, giving the `OMeets (Oracle.priv isPriv)`
hypothesis that `sep_step` and `sep_run` recognize inside `OSE` proofs under `Oracle.priv isPriv`. -/
theorem priv {S : Spec α} (h : MeetsPriv w p f S) (isPriv : ℕ → Bool) :
    OMeets (Oracle.priv isPriv) w p f (S.toOSpec Unit) :=
  h isPriv

/-- Specialize `MeetsPriv` at `isPriv = fun _ => false` to recover standard `Meets`. -/
theorem meets {S : Spec α} (h : MeetsPriv w p f S) : Meets w p f S :=
  meets_iff_omeets_none.mpr (h (fun _ => false))

/-- Transfer `MeetsPriv` to any oracle `O : Oracle σ` whose oracle indices are unreachable from
`f` (`p.NoOracle O f`), with no restriction on `O.isPriv`. -/
theorem toOracle {σ : Type} {O : Oracle σ} {S : Spec α}
    (h : MeetsPriv w p f S) (hno : p.NoOracle O f) :
    OMeets O w p f (S.toOSpec σ) :=
  OMeets.transfer (O₁ := Oracle.priv O.isPriv) (O₂ := O) rfl () (fun _ _ => rfl) hno (h O.isPriv)

/-- Variant of `MeetsPriv.toOracle` taking an explicit equality `O.isPriv = isPriv`. -/
theorem toOracle_eq {σ : Type} {O : Oracle σ} {isPriv : ℕ → Bool} {S : Spec α}
    (h : MeetsPriv w p f S) (hpriv : O.isPriv = isPriv) (hno : p.NoOracle O f) :
    OMeets O w p f (S.toOSpec σ) :=
  OMeets.transfer hpriv.symm () (fun _ _ => rfl) hno (h isPriv)

/-- Consequence rule for `MeetsPriv`. -/
theorem conseq {S S' : Spec α} (hS : MeetsPriv w p f S)
    (hpre : ∀ x args, S'.pre x args ≤ S.pre x args * Assn.gc)
    (hpost : ∀ x args v, S.post x args v ≤ S'.post x args v * Assn.gc) :
    MeetsPriv w p f S' := by
  intro isPriv
  refine (hS isPriv).conseq (fun x args _ => hpre x args) fun x args ds v ds' => ?_
  dsimp only [Spec.toOSpec]
  calc ⌜ds' = ds⌝ * S.post x args v
      ≤ ⌜ds' = ds⌝ * (S'.post x args v * Assn.gc) :=
        Assn.mul_le_mul_of_le le_rfl (hpost x args v)
    _ = ⌜ds' = ds⌝ * S'.post x args v * Assn.gc := (mul_assoc _ _ _).symm

/-- Weakening `MeetsPriv`, possibly changing the named-value type `α`. -/
theorem weaken {β : Type v} {S : Spec α} {S' : Spec β} (hS : MeetsPriv w p f S)
    (H : ∀ y args, (∀ a ∈ args, a < 2 ^ w) → ∀ h c, h.AddrOk w → S'.pre y args h c →
      ∃ x, S.pre x args h c ∧ ∀ u, S.post x args u ≤ S'.post y args u * Assn.gc) :
    MeetsPriv w p f S' := by
  intro isPriv
  refine (hS isPriv).weaken fun y args ds hargs h c hok hpre => ?_
  have hok' : h.AddrOk w := fun a v ha => (hok a v ha).1
  obtain ⟨x, hx, hpost⟩ := H y args hargs h c hok' hpre
  refine ⟨x, hx, fun u ds' => ?_⟩
  dsimp only [Spec.toOSpec]
  calc ⌜ds' = ds⌝ * S.post x args u
      ≤ ⌜ds' = ds⌝ * (S'.post y args u * Assn.gc) :=
        Assn.mul_le_mul_of_le le_rfl (hpost u)
    _ = ⌜ds' = ds⌝ * S'.post y args u * Assn.gc := (mul_assoc _ _ _).symm

/-- Monotonicity of explicit costs under `MeetsPriv`. -/
theorem withCost_mono {S : Spec α} {T T' : α → List ℕ → ℕ}
    (h : MeetsPriv w p f (S.withCost T)) (hT : ∀ x args, T x args ≤ T' x args) :
    MeetsPriv w p f (S.withCost T') :=
  fun isPriv => OMeets.withCost_mono (S := S.toOSpec Unit) (h isPriv) hT

end MeetsPriv

/-- Specialize a single `isPriv = fun _ => false` `OMeets` judgment to standard `Meets`. -/
theorem omeets_priv_to_meets {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    (h : OMeets (Oracle.priv fun _ => false) w p f (S.toOSpec Unit)) : Meets w p f S :=
  meets_iff_omeets_none.mpr h

/-- Transfer a single-`isPriv` judgment `OMeets (Oracle.priv isPriv)` to any oracle `O : Oracle σ`
with `O.isPriv = isPriv` and `p.NoOracle O f`. -/
theorem omeets_priv_toOracle {σ : Type} {α : Type u} {O : Oracle σ} {isPriv : ℕ → Bool}
    {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    (h : OMeets (Oracle.priv isPriv) w p f (S.toOSpec Unit))
    (hpriv : O.isPriv = isPriv) (hno : p.NoOracle O f) :
    OMeets O w p f (S.toOSpec σ) :=
  OMeets.transfer hpriv.symm () (fun _ _ => rfl) hno h

/-- Recursion principle for `MeetsPriv`, mirroring `WordRAM.meets_of_below`. -/
theorem meetsPriv_of_below {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α} {body : Stmt}
    (μ : α → List ℕ → ℕ) (hproc : p.procs[f]? = some body)
    (hstep : ∀ isPriv N,
      OMeets (Oracle.priv isPriv) w p f ((S.below μ N).toOSpec Unit) →
      OMeets (Oracle.priv isPriv) w p f ((S.below μ (N + 1)).toOSpec Unit)) :
    MeetsPriv w p f S :=
  fun isPriv => omeets_of_below μ rfl hproc (hstep isPriv)

namespace MeetsPrivO

variable {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}

theorem of_meetsPriv {T g : α → List ℕ → ℕ} (h : MeetsPriv w p f (S.withCost T))
    (hd : Dominated (fun xa : α × List ℕ => T xa.1 xa.2) fun xa => g xa.1 xa.2) :
    MeetsPrivO w p f S g := by
  obtain ⟨K, hK⟩ := hd
  exact ⟨K, h.withCost_mono fun x args => hK (x, args)⟩

theorem exists_const {g : α → List ℕ → ℕ} (h : MeetsPrivO w p f S g) :
    ∃ K : ℕ, MeetsPriv w p f (S.withCost fun x args => K * g x args) := h

/-- Specialize `MeetsPrivO` to standard `MeetsO`. -/
theorem meetsO {g : α → List ℕ → ℕ} (h : MeetsPrivO w p f S g) : MeetsO w p f S g := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, hK.meets⟩

/-- Transfer `MeetsPrivO` to `OMeetsO` under any oracle `O` with `p.NoOracle O f`. -/
theorem toOracle {σ : Type} {O : Oracle σ} {g : α → List ℕ → ℕ}
    (h : MeetsPrivO w p f S g) (hno : p.NoOracle O f) :
    OMeetsO O w p f (S.toOSpec σ) g := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, hK.toOracle hno⟩

/-- Consequence rule for `MeetsPrivO`. -/
theorem conseq {S' : Spec α} {g : α → List ℕ → ℕ} (h : MeetsPrivO w p f S g)
    (hpre : ∀ x args, S'.pre x args ≤ S.pre x args * Assn.gc)
    (hpost : ∀ x args v, S.post x args v ≤ S'.post x args v * Assn.gc) :
    MeetsPrivO w p f S' g := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, hK.conseq (fun x args => ?_) hpost⟩
  simp only [Spec.withCost]
  calc S'.pre x args * $ ((K * g x args : ℕ) : ℤ)
      ≤ S.pre x args * Assn.gc * $ ((K * g x args : ℕ) : ℤ) :=
        Assn.mul_le_mul_of_le (hpre x args) le_rfl
    _ = S.pre x args * $ ((K * g x args : ℕ) : ℤ) * Assn.gc := mul_right_comm _ _ _

end MeetsPrivO

/-! ### Call-graph helpers for `Program.NoOracle` -/

/-- If `S : ℕ → Prop` is closed under direct calls in `p` and contains no oracle index of `O`,
then every `f` in `S` satisfies `p.NoOracle O f`. -/
theorem noOracle_of_closed {σ : Type} {O : Oracle σ} {p : Program} (S : ℕ → Prop)
    (hnone : ∀ g, S g → O.call g = none)
    (hclosed : ∀ g body h, S g → p.procs[g]? = some body → body.DirectCalls h → S h)
    {f : ℕ} (hf : S f) : p.NoOracle O f := by
  intro g hreach
  have hSg : S g := by
    induction hreach with
    | refl => exact hf
    | step _ hp hdir ih => exact hclosed _ _ _ ih hp hdir
  exact hnone g hSg

/-- If `O.call f = none`, `p.procs[f]? = some body`, and every direct callee of `body` satisfies
`p.NoOracle O`, then `p.NoOracle O f`. -/
theorem noOracle_of_directCalls {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ} {body : Stmt}
    (hO : O.call f = none) (hproc : p.procs[f]? = some body)
    (hcallees : ∀ g, body.DirectCalls g → p.NoOracle O g) : p.NoOracle O f := by
  have hreach_step : ∀ k, p.Reaches f k →
      k = f ∨ ∃ g, body.DirectCalls g ∧ p.Reaches g k := by
    intro k hk
    induction hk with
    | refl => exact Or.inl rfl
    | step _ hp hdir ih =>
      rcases ih with rfl | ⟨g, hg, hgk⟩
      · rw [hproc] at hp; cases hp
        exact Or.inr ⟨_, hdir, .refl⟩
      · exact Or.inr ⟨g, hg, .step hgk hp hdir⟩
  intro k hk
  rcases hreach_step k hk with rfl | ⟨g, hg, hgk⟩
  · exact hO
  · exact hcallees g hg k hgk

/-- If `O.call f = none` and `body` makes no procedure calls, then `p.NoOracle O f`. -/
theorem noOracle_of_noCalls {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ} {body : Stmt}
    (hO : O.call f = none) (hproc : p.procs[f]? = some body)
    (hno : ∀ g, ¬ body.DirectCalls g) : p.NoOracle O f :=
  noOracle_of_directCalls hO hproc fun g hg => absurd hg (hno g)

/-! ### `MeetsPriv` for `WordRAM.Std.fill` -/

/-- Private-region-parametric specification for `WordRAM.Std.fill`. -/
theorem fill_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some fill) :
    MeetsPriv w p f ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10) := by
  intro isPriv
  sep_enter ⟨xs, v⟩
  sep_for fun i => ⟨[a, xs.length, v, i], (), i ≤ xs.length, 5 * (xs.length - i) + 2,
    [Assn.list a ((List.replicate xs.length v).take i ++ xs.drop i)]⟩
  · sep_run
    exact set_take_append_drop (by simpa using hhi) (by simp) (by simp)
  · sep_run

theorem fill_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some fill) :
    MeetsPrivO w p f (fillSpec w) fun x _ => x.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (fill_meetsPriv hp) (by wram_dominated)

/-! ### Probabilistic private-region-parametric specs (`MeetsPPriv`) -/

/-- Probabilistic counterpart of `MeetsPriv`: procedure `f` of `p` meets `S` with failure
probability at most `δ` while respecting every private memory region `isPriv : ℕ → Bool`. -/
def MeetsPPriv {α : Type u} (w : ℕ) (p : Program) (f : ℕ) (S : Spec α)
    (δ : α → List ℕ → ENNReal) : Prop :=
  ∀ isPriv, OMeetsP (Oracle.priv isPriv) w p f (S.toOSpec Unit) (fun x args _ => δ x args)

/-- Specialize a single `isPriv = fun _ => false` `OMeetsP` judgment to standard `MeetsP`. -/
theorem omeetsP_priv_to_meetsP {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {δ : α → List ℕ → ENNReal}
    (h : OMeetsP (Oracle.priv fun _ => false) w p f (S.toOSpec Unit) (fun x args _ => δ x args)) :
    MeetsP w p f S δ :=
  meetsP_iff_omeetsP_none.mpr h

/-- Transfer a single-`isPriv` judgment `OMeetsP (Oracle.priv isPriv)` to any oracle `O : Oracle σ`
with `O.isPriv = isPriv` and `p.NoOracle O f`. -/
theorem omeetsP_priv_toOracle {σ : Type} {α : Type u} {O : Oracle σ} {isPriv : ℕ → Bool}
    {w : ℕ} {p : Program} {f : ℕ} {S : Spec α} {δ : α → List ℕ → ENNReal}
    (h : OMeetsP (Oracle.priv isPriv) w p f (S.toOSpec Unit) (fun x args _ => δ x args))
    (hpriv : O.isPriv = isPriv) (hno : p.NoOracle O f) :
    OMeetsP O w p f (S.toOSpec σ) (fun x args _ => δ x args) :=
  OMeetsP.transfer hpriv.symm () (fun _ _ => rfl) hno h

namespace MeetsPPriv

variable {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α} {δ : α → List ℕ → ENNReal}

theorem priv (h : MeetsPPriv w p f S δ) (isPriv : ℕ → Bool) :
    OMeetsP (Oracle.priv isPriv) w p f (S.toOSpec Unit) (fun x args _ => δ x args) :=
  h isPriv

theorem meetsP (h : MeetsPPriv w p f S δ) : MeetsP w p f S δ :=
  omeetsP_priv_to_meetsP (h (fun _ => false))

theorem toOracle {σ : Type} {O : Oracle σ} (h : MeetsPPriv w p f S δ) (hno : p.NoOracle O f) :
    OMeetsP O w p f (S.toOSpec σ) (fun x args _ => δ x args) :=
  omeetsP_priv_toOracle (h O.isPriv) rfl hno

theorem toOracle_eq {σ : Type} {O : Oracle σ} {isPriv : ℕ → Bool}
    (h : MeetsPPriv w p f S δ) (hpriv : O.isPriv = isPriv) (hno : p.NoOracle O f) :
    OMeetsP O w p f (S.toOSpec σ) (fun x args _ => δ x args) :=
  omeetsP_priv_toOracle (h isPriv) hpriv hno

end MeetsPPriv

/-! ### Entry heap split (`Assn.cells` to contiguous `Assn.free`) -/

/-- Exact split of the non-private free cells from `entryOSpec` / `entryOSpecNoCostFor` into a
contiguous workspace `Assn.free len k` plus the remaining non-private free cells above `len + k`,
whenever `[len, len + k)` lies below `2 ^ w` and outside `isPriv`. -/
theorem cells_nonPriv_eq_free_mul_cells {w len k : ℕ} {isPriv : ℕ → Bool}
    (hbound : len + k ≤ 2 ^ w)
    (hnonpriv : ∀ a, len ≤ a → a < len + k → isPriv a = false) :
    Assn.cells {a | len ≤ a ∧ a < 2 ^ w ∧ isPriv a = false} (fun _ => 0) =
      Assn.free len k * Assn.cells {a | len + k ≤ a ∧ a < 2 ^ w ∧ isPriv a = false} (fun _ => 0) := by
  rw [Assn.free_eq_cells, ← Assn.cells_union]
  · congr 1
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
    constructor
    · intro ⟨hlen, hlt, hnp⟩
      by_cases hk : a < len + k
      · exact Or.inl ⟨hlen, hk⟩
      · exact Or.inr ⟨Nat.le_of_not_lt hk, hlt, hnp⟩
    · rintro (⟨hlen, hk⟩ | ⟨hle, hlt, hnp⟩)
      · exact ⟨hlen, lt_of_lt_of_le hk hbound, hnonpriv a hlen hk⟩
      · exact ⟨le_trans (Nat.le_add_right len k) hle, hlt, hnp⟩
  · rw [Set.disjoint_left]
    intro a ha₁ ha₂
    simp only [Set.mem_Ico] at ha₁
    simp only [Set.mem_ofPred_eq] at ha₂
    omega

/-- Entry heap split into contiguous `Assn.free len k` (discarding the remaining non-private free
cells above `len + k` to `Assn.gc`). -/
theorem cells_nonPriv_le_free_gc {w len k : ℕ} {isPriv : ℕ → Bool}
    (hbound : len + k ≤ 2 ^ w)
    (hnonpriv : ∀ a, len ≤ a → a < len + k → isPriv a = false) :
    Assn.cells {a | len ≤ a ∧ a < 2 ^ w ∧ isPriv a = false} (fun _ => 0) ≤
      Assn.free len k * Assn.gc := by
  rw [cells_nonPriv_eq_free_mul_cells hbound hnonpriv]
  exact Assn.mul_le_mul_of_le le_rfl (fun _ _ h => le_of_eq h.2.symm)

end Vizing
