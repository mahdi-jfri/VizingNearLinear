module

public import WordRAM.Sep.OracleProb
public import WordRAM.Sep.Prob
public import WordRAM.Sep.Layout

/-!
# Running-time random variables and Markov's inequality (oracle-parametric and non-oracle)

This file defines the running time of a WordRAM statement as an `ENNReal`-valued random variable
on `(ℕ → Bool, coins)`, both under an arbitrary `Oracle σ` and in the non-oracle case:

* `Assn.NoCredit P` / `Assn.ZeroCredit P`: assertions that hold with `c ≤ 0` / `c = 0` credits
  (true of every spatial/logical assertion built without `$ z`).
* `OEndsAt O w p ω s Q st ds hf k` and `costOfO O w p s Q st ds hf ω : ENNReal`:
  exact-cost termination predicate and running-time random variable under oracle `O`.
* `EndsAt w p ω s Q st hf k` and `costOf w p s Q st hf ω : ENNReal`:
  non-oracle specializations, equivalent to `OEndsAt Oracle.none` / `costOfO Oracle.none`
  (`oEndsAt_none_iff`, `costOfO_none`), with every lemma derived directly from the oracle form.
* Markov's inequality (`coins_ge_le_div_lintegral`).
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

/-! ### Credit-free assertions -/

/-- An assertion holds with at most zero credits (`c ≤ 0`). -/
def Assn.NoCredit (P : Assn) : Prop := ∀ h c, P h c → c ≤ 0

/-- An assertion holds only with zero credits (`c = 0`). -/
def Assn.ZeroCredit (P : Assn) : Prop := ∀ h c, P h c → c = 0

theorem Assn.ZeroCredit.noCredit {P : Assn} (h : Assn.ZeroCredit P) : Assn.NoCredit P :=
  fun _ _ hx => le_of_eq (h _ _ hx)

theorem Assn.ZeroCredit.noDebt {P : Assn} (h : Assn.ZeroCredit P) : Assn.NoDebt P :=
  fun _ _ hx => le_of_eq (h _ _ hx).symm

theorem Assn.zeroCredit_one : Assn.ZeroCredit (1 : Assn) := fun _ _ h => h.2
theorem Assn.zeroCredit_pure (φ : Prop) : Assn.ZeroCredit ⌜φ⌝ := fun _ _ h => h.2.2
theorem Assn.zeroCredit_pointsTo (a v : ℕ) : Assn.ZeroCredit (a ↦ v) := fun _ _ h => h.2

theorem Assn.zeroCredit_mul {P Q : Assn} (hP : Assn.ZeroCredit P) (hQ : Assn.ZeroCredit Q) :
    Assn.ZeroCredit (P * Q) := by
  rintro _ _ ⟨_, _, c₁, c₂, -, -, rfl, hp, hq⟩
  rw [hP _ _ hp, hQ _ _ hq, add_zero]

theorem Assn.zeroCredit_iSup {ι : Sort*} {P : ι → Assn} (hP : ∀ i, Assn.ZeroCredit (P i)) :
    Assn.ZeroCredit (⨆ i, P i) := by
  intro h c hx
  obtain ⟨i, hi⟩ := (Assn.iSup_apply _ _ _).mp hx
  exact hP i h c hi

theorem Assn.zeroCredit_list (a : ℕ) (xs : List ℕ) : Assn.ZeroCredit (Assn.list a xs) := by
  induction xs generalizing a with
  | nil => exact Assn.zeroCredit_one
  | cons x xs ih =>
    simpa [Assn.list] using Assn.zeroCredit_mul (Assn.zeroCredit_pointsTo a x) (ih (a + 1))

theorem Assn.zeroCredit_free (a n : ℕ) : Assn.ZeroCredit (Assn.free a n) :=
  Assn.zeroCredit_list a (List.replicate n 0)

theorem Assn.noCredit_mul {P Q : Assn} (hP : Assn.NoCredit P) (hQ : Assn.NoCredit Q) :
    Assn.NoCredit (P * Q) := by
  rintro _ _ ⟨_, _, c₁, c₂, -, -, rfl, hp, hq⟩
  have := hP _ _ hp; have := hQ _ _ hq; omega

theorem Assn.noCredit_iSup {ι : Sort*} {P : ι → Assn} (hP : ∀ i, Assn.NoCredit (P i)) :
    Assn.NoCredit (⨆ i, P i) := by
  intro h c hx
  obtain ⟨i, hi⟩ := (Assn.iSup_apply _ _ _).mp hx
  exact hP i h c hi

theorem Assn.mul_gc_zero_of_noCredit {Q : Assn} (hQ : Assn.NoCredit Q) {h : Heap} {c : ℤ}
    (hx : (Q * Assn.gc) h c) : (Q * Assn.gc) h 0 := by
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, hq, -⟩ := hx
  have hc₁ := hQ h₁ c₁ hq
  exact ⟨h₁, h₂, c₁, -c₁, hd, rfl, by omega, hq, by show 0 ≤ -c₁; omega⟩

/-! ### Oracle exact-cost termination predicate `OEndsAt` -/

/-- `OEndsAt O w p ω s Q st ds hf k` says that on random bits `ω` under oracle `O`, statement `s`
halts from `(st, ds)` in exactly `k` steps, establishing `Q` (up to garbage, with zero net
credits) on owned non-private cells disjoint from frame `hf`, and leaving `hf` unchanged. -/
def OEndsAt {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (ω : ℕ → Bool) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) (k : ℕ) : Prop :=
  ∃ o st' ds' h', RunsO O w p ω s st ds o st' ds' k ∧ (Q o st'.regs ds' * Assn.gc) h' 0 ∧
    h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOkO O.isPriv w

namespace OEndsAt

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt}
  {Q Q' : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {k k₁ k₂ : ℕ}

/-- By determinism of `RunsO`, the step count `k` of a good oracle run is unique. -/
theorem det (h₁ : OEndsAt O w p ω s Q st ds hf k₁) (h₂ : OEndsAt O w p ω s Q st ds hf k₂) :
    k₁ = k₂ := by
  obtain ⟨_, _, _, _, hr₁, -⟩ := h₁
  obtain ⟨_, _, _, _, hr₂, -⟩ := h₂
  exact (hr₁.det hr₂).2.2.2

/-- Weakening the postcondition up to garbage. -/
theorem mono_post (he : OEndsAt O w p ω s Q st ds hf k)
    (hQ : ∀ o ρ ds', Q o ρ ds' ≤ Q' o ρ ds' * Assn.gc) :
    OEndsAt O w p ω s Q' st ds hf k := by
  obtain ⟨o, st', ds', h', hrun, hq, rest⟩ := he
  refine ⟨o, st', ds', h', hrun, ?_, rest⟩
  rw [← Assn.mul_gc_mul_gc]
  exact Assn.mul_le_mul_of_le (hQ _ _ _) le_rfl _ _ hq

/-- Framing `OEndsAt` with an assertion `R` holding at `c₂ ≤ 0` credits on non-private cells. -/
theorem frame {R : Assn} {h₂ : Heap} {c₂ : ℤ}
    (he : OEndsAt O w p ω s Q st ds (h₂.union hf) k) (hR : R h₂ c₂) (hc₂ : c₂ ≤ 0)
    (hok₂ : h₂.AddrOkO O.isPriv w) (hd₂ : h₂.Disjoint hf) :
    OEndsAt O w p ω s (fun o ρ ds' => Q o ρ ds' * R) st ds hf k := by
  obtain ⟨o, st', ds', h', hrun, hq, hd', hin', hok'⟩ := he
  rw [Heap.disjoint_union_right] at hd'
  obtain ⟨h₁, hg, c₁, cg, hd₁g, rfl, hsum, hq₁, hcg⟩ := hq
  have hd₁ : h₁.Disjoint h₂ ∧ hg.Disjoint h₂ := Heap.disjoint_union_left.mp hd'.1
  have hd₂' : h₁.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd'.2
  refine ⟨o, st', ds', (h₁.union h₂).union hg, hrun, ?_, ?_, ?_, ?_⟩
  · refine ⟨h₁.union h₂, hg, c₁ + c₂, cg - c₂,
      Heap.disjoint_union_left.mpr ⟨hd₁g, hd₁.2.symm⟩, rfl, by omega,
      Assn.mul_intro hd₁.1 hq₁ hR, ?_⟩
    show 0 ≤ cg - c₂
    have : 0 ≤ cg := hcg
    omega
  · exact Heap.disjoint_union_left.mpr
      ⟨Heap.disjoint_union_left.mpr ⟨hd₂'.1, hd₂⟩, hd₂'.2⟩
  · have hunion : ((h₁.union h₂).union hg).union hf = (h₁.union hg).union (h₂.union hf) := by
      have hcomm : (h₁.union h₂).union hg = (h₁.union hg).union h₂ := by
        rw [Heap.union_assoc, Heap.union_comm hd₁.2.symm, ← Heap.union_assoc]
      rw [hcomm, Heap.union_assoc]
    rwa [hunion]
  · rw [Heap.addrOkO_union] at hok' ⊢
    exact ⟨Heap.addrOkO_union.mpr ⟨hok'.1, hok₂⟩, hok'.2⟩

/-- Framing `OEndsAt` with `Assn.gc`. -/
theorem frame_gc {h₂ : Heap}
    (he : OEndsAt O w p ω s Q st ds (h₂.union hf) k) (hok₂ : h₂.AddrOkO O.isPriv w)
    (hd₂ : h₂.Disjoint hf) :
    OEndsAt O w p ω s (fun o ρ ds' => Q o ρ ds' * Assn.gc) st ds hf k :=
  he.frame (show Assn.gc h₂ 0 from le_rfl) le_rfl hok₂ hd₂

/-- `OEndsAt` depends only on random bits at positions `≥ st.pos`. -/
theorem congr_bits_ge (he : OEndsAt O w p ω s Q st ds hf k) {ω' : ℕ → Bool}
    (heq : ∀ i, st.pos ≤ i → ω' i = ω i) : OEndsAt O w p ω' s Q st ds hf k := by
  obtain ⟨o, st', ds', h', hrun, rest⟩ := he
  exact ⟨o, st', ds', h', hrun.congr_bits_ge heq, rest⟩

/-- `OEndsAt` at cost `k ≤ c` implies `OEndsOk` at budget `c`. -/
theorem to_oEndsOk (he : OEndsAt O w p ω s Q st ds hf k) {c : ℤ} (hk : (k : ℤ) ≤ c) :
    OEndsOk O w p ω s Q st ds hf c := by
  obtain ⟨o, st', ds', h', hrun, hq, hd, hin, hok⟩ := he
  exact ⟨o, st', ds', k, h', 0, hrun, hq, hd, hin, hok, by omega⟩

/-- Conversely, `OEndsOk` with a `ZeroCredit` postcondition gives `OEndsAt` with `k ≤ c`. -/
theorem of_oEndsOk {c : ℤ} (he : OEndsOk O w p ω s Q st ds hf c)
    (hQ : ∀ o ρ ds', Assn.ZeroCredit (Q o ρ ds')) :
    ∃ k : ℕ, (k : ℤ) ≤ c ∧ OEndsAt O w p ω s Q st ds hf k := by
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd, hin, hok, hk⟩ := he
  have hc' : 0 ≤ c' := ((hQ o st'.regs ds').noDebt.mul Assn.noDebt_gc) h' c' hq
  exact ⟨k, by omega, o, st', ds', h', hrun,
    Assn.mul_gc_zero_of_noCredit (hQ o st'.regs ds').noCredit hq, hd, hin, hok⟩

/-- Transfer `OEndsAt` between two oracles with the same `isPriv` when `s` never reaches an oracle
index of either. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    (hpriv : O₁.isPriv = O₂.isPriv) {Q : Outcome → Regs → Assn} {ds₁ : σ₁} {ds₂ : σ₂}
    (hall : s.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none))
    (he : OEndsAt O₁ w p ω s (fun o ρ _ => Q o ρ) st ds₁ hf k) :
    OEndsAt O₂ w p ω s (fun o ρ ds' => ⌜ds' = ds₂⌝ * Q o ρ) st ds₂ hf k := by
  obtain ⟨o, st', ds₁', h', hrun, hq, hd, hin, hok⟩ := he
  have hrun₂ := hrun.transfer (ds₂ := ds₂) hpriv hall
  refine ⟨o, st', ds₂, h', hrun₂.2, ?_, hd, hin, hpriv ▸ hok⟩
  exact Assn.mul_le_mul_of_le (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨rfl, H⟩) le_rfl _ _ hq

end OEndsAt

/-- For any fixed `k`, the event `{ω | OEndsAt O w p ω s Q st ds hf k}` is measurable. -/
theorem measurableSet_oEndsAt {σ : Type} (O : Oracle σ) {w : ℕ} {p : Program} (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) (k : ℕ) :
    MeasurableSet {ω | OEndsAt O w p ω s Q st ds hf k} := by
  have heq : {ω | OEndsAt O w p ω s Q st ds hf k} =
      {ω | ∃ o st' ds' k', RunsO O w p ω s st ds o st' ds' k' ∧ k' = k ∧
        ∃ h', (Q o st'.regs ds' * Assn.gc) h' 0 ∧ h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧
          h'.AddrOkO O.isPriv w} := by
    ext ω
    constructor
    · rintro ⟨o, st', ds', h', hrun, rest⟩
      exact ⟨o, st', ds', k, hrun, rfl, h', rest⟩
    · rintro ⟨o, st', ds', _, hrun, rfl, h', rest⟩
      exact ⟨o, st', ds', h', hrun, rest⟩
  rw [heq]
  exact measurableSet_exists_runsO O w p s st ds _

/-! ### The oracle running-time random variable `costOfO` -/

/-- The running time of `s` under oracle `O` from `(st, ds, hf)` with postcondition `Q` on bit
stream `ω`: returns `(k : ENNReal)` when `OEndsAt O w p ω s Q st ds hf k`, and `⊤` on failure or
non-termination. -/
noncomputable def costOfO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) (ω : ℕ → Bool) : ENNReal := by
  classical
  exact if h : ∃ k : ℕ, OEndsAt O w p ω s Q st ds hf k then (h.choose : ENNReal) else ⊤

theorem costOfO_eq_nat_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {ω : ℕ → Bool} {k : ℕ} :
    costOfO O w p s Q st ds hf ω = (k : ENNReal) ↔ OEndsAt O w p ω s Q st ds hf k := by
  classical
  unfold costOfO
  split_ifs with h
  · constructor
    · intro heq
      have hk : h.choose = k := Nat.cast_injective heq
      exact hk ▸ h.choose_spec
    · intro hk
      exact congrArg Nat.cast (h.choose_spec.det hk)
  · constructor
    · intro heq; exact absurd heq (ENNReal.natCast_ne_top k).symm
    · intro hk; exact absurd ⟨k, hk⟩ h

theorem costOfO_eq_top_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {ω : ℕ → Bool} :
    costOfO O w p s Q st ds hf ω = ⊤ ↔ ¬ ∃ k : ℕ, OEndsAt O w p ω s Q st ds hf k := by
  classical
  unfold costOfO
  split_ifs with h
  · exact ⟨fun htop => absurd htop (ENNReal.natCast_ne_top _), fun hne => absurd h hne⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

theorem costOfO_lt_top_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {ω : ℕ → Bool} :
    costOfO O w p s Q st ds hf ω < ⊤ ↔ ∃ k : ℕ, OEndsAt O w p ω s Q st ds hf k := by
  rw [lt_top_iff_ne_top, ne_eq, costOfO_eq_top_iff, not_not]

theorem costOfO_le_nat_iff {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {ω : ℕ → Bool} {T : ℕ} :
    costOfO O w p s Q st ds hf ω ≤ (T : ENNReal) ↔ ∃ k ≤ T, OEndsAt O w p ω s Q st ds hf k := by
  constructor
  · intro hle
    have hlt : costOfO O w p s Q st ds hf ω < ⊤ := lt_of_le_of_lt hle (ENNReal.natCast_lt_top T)
    obtain ⟨k, hk⟩ := costOfO_lt_top_iff.mp hlt
    rw [costOfO_eq_nat_iff.mpr hk, Nat.cast_le] at hle
    exact ⟨k, hle, hk⟩
  · rintro ⟨k, hle, hk⟩
    rw [costOfO_eq_nat_iff.mpr hk]
    exact Nat.cast_le.mpr hle

theorem costOfO_le_of_oEndsAt {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {ω : ℕ → Bool} {k : ℕ}
    (hk : OEndsAt O w p ω s Q st ds hf k) :
    costOfO O w p s Q st ds hf ω = (k : ENNReal) :=
  costOfO_eq_nat_iff.mpr hk

theorem oEndsOk_of_costOfO_le_nat {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {ω : ℕ → Bool} {T : ℕ}
    (hle : costOfO O w p s Q st ds hf ω ≤ (T : ENNReal)) :
    OEndsOk O w p ω s Q st ds hf (T : ℤ) := by
  obtain ⟨k, hkT, hk⟩ := costOfO_le_nat_iff.mp hle
  exact hk.to_oEndsOk (Int.ofNat_le.mpr hkT)

theorem costOfO_le_of_oEndsOk {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {ω : ℕ → Bool} {T : ℕ}
    (he : OEndsOk O w p ω s Q st ds hf (T : ℤ)) (hQ : ∀ o ρ ds', Assn.ZeroCredit (Q o ρ ds')) :
    costOfO O w p s Q st ds hf ω ≤ (T : ENNReal) := by
  obtain ⟨k, hkT, hk⟩ := OEndsAt.of_oEndsOk he hQ
  exact costOfO_le_nat_iff.mpr ⟨k, Int.ofNat_le.mp hkT, hk⟩

theorem costOfO_mono_post {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q Q' : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {ω : ℕ → Bool}
    (hQ : ∀ o ρ ds', Q o ρ ds' ≤ Q' o ρ ds' * Assn.gc) :
    costOfO O w p s Q' st ds hf ω ≤ costOfO O w p s Q st ds hf ω := by
  by_cases h : ∃ k : ℕ, OEndsAt O w p ω s Q st ds hf k
  · obtain ⟨k, hk⟩ := h
    rw [costOfO_eq_nat_iff.mpr hk, costOfO_eq_nat_iff.mpr (hk.mono_post hQ)]
  · rw [costOfO_eq_top_iff.mpr h]; exact le_top

theorem costOfO_frame {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → σ → Assn} {R : Assn} {st : State} {ds : σ} {h₂ hf : Heap} {c₂ : ℤ}
    {ω : ℕ → Bool} (hR : R h₂ c₂) (hc₂ : c₂ ≤ 0) (hok₂ : h₂.AddrOkO O.isPriv w)
    (hd₂ : h₂.Disjoint hf) :
    costOfO O w p s (fun o ρ ds' => Q o ρ ds' * R) st ds hf ω ≤
      costOfO O w p s Q st ds (h₂.union hf) ω := by
  by_cases h : ∃ k : ℕ, OEndsAt O w p ω s Q st ds (h₂.union hf) k
  · obtain ⟨k, hk⟩ := h
    rw [costOfO_eq_nat_iff.mpr hk, costOfO_eq_nat_iff.mpr (hk.frame hR hc₂ hok₂ hd₂)]
  · rw [costOfO_eq_top_iff.mpr h]; exact le_top

theorem costOfO_transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    (hpriv : O₁.isPriv = O₂.isPriv) {w : ℕ} {p : Program} {s : Stmt}
    {Q : Outcome → Regs → Assn} {st : State} {ds₁ : σ₁} {ds₂ : σ₂} {hf : Heap} {ω : ℕ → Bool}
    (hall : s.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none)) :
    costOfO O₂ w p s (fun o ρ ds' => ⌜ds' = ds₂⌝ * Q o ρ) st ds₂ hf ω ≤
      costOfO O₁ w p s (fun o ρ _ => Q o ρ) st ds₁ hf ω := by
  by_cases h : ∃ k : ℕ, OEndsAt O₁ w p ω s (fun o ρ _ => Q o ρ) st ds₁ hf k
  · obtain ⟨k, hk⟩ := h
    rw [costOfO_eq_nat_iff.mpr hk, costOfO_eq_nat_iff.mpr (hk.transfer hpriv hall)]
  · rw [costOfO_eq_top_iff.mpr h]; exact le_top

/-- `costOfO` depends only on random bits at positions `≥ st.pos`. -/
theorem dependsOn_costOfO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) :
    DependsOn (costOfO O w p s Q st ds hf) {i | st.pos ≤ i} := by
  intro ω₁ ω₂ heq
  by_cases h : ∃ k : ℕ, OEndsAt O w p ω₁ s Q st ds hf k
  · obtain ⟨k, hk⟩ := h
    have hk₂ : OEndsAt O w p ω₂ s Q st ds hf k := hk.congr_bits_ge fun i hi => (heq i hi).symm
    rw [costOfO_eq_nat_iff.mpr hk, costOfO_eq_nat_iff.mpr hk₂]
  · have h₂ : ¬ ∃ k : ℕ, OEndsAt O w p ω₂ s Q st ds hf k := by
      rintro ⟨k, hk₂⟩
      exact h ⟨k, hk₂.congr_bits_ge fun i hi => heq i hi⟩
    rw [costOfO_eq_top_iff.mpr h, costOfO_eq_top_iff.mpr h₂]

/-- `costOfO` is always measurable with respect to `coins`. -/
@[fun_prop]
theorem measurable_costOfO {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) :
    Measurable (costOfO O w p s Q st ds hf) := by
  refine measurable_of_Iic fun a => ?_
  by_cases ha : a = ⊤
  · subst ha; simp
  · have heq : costOfO O w p s Q st ds hf ⁻¹' Set.Iic a =
        ⋃ k ∈ Finset.range (⌊a.toReal⌋₊ + 1), {ω | OEndsAt O w p ω s Q st ds hf k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Finset.mem_range,
        Set.mem_ofPred_eq]
      constructor
      · intro hle
        have hlt : costOfO O w p s Q st ds hf ω < ⊤ := lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr ha)
        obtain ⟨k, hk⟩ := costOfO_lt_top_iff.mp hlt
        rw [costOfO_eq_nat_iff.mpr hk] at hle
        have hk_real : (k : ℝ) ≤ a.toReal := by
          have := ENNReal.toReal_mono ha hle
          simpa using this
        exact ⟨k, Nat.lt_succ_of_le (Nat.le_floor hk_real), hk⟩
      · rintro ⟨k, hk_lt, hk⟩
        rw [costOfO_eq_nat_iff.mpr hk]
        have hk_le : k ≤ ⌊a.toReal⌋₊ := Nat.lt_succ_iff.mp hk_lt
        have hk_real : (k : ℝ) ≤ a.toReal := le_trans (Nat.cast_le.mpr hk_le)
          (Nat.floor_le ENNReal.toReal_nonneg)
        calc (k : ENNReal) = ENNReal.ofReal (k : ℝ) := by simp
          _ ≤ ENNReal.ofReal a.toReal := ENNReal.ofReal_le_ofReal hk_real
          _ = a := ENNReal.ofReal_toReal ha
    rw [heq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ =>
      measurableSet_oEndsAt O s Q st ds hf k

/-! ### Non-oracle specializations `EndsAt` and `costOf` (derived from `Oracle.none`) -/

/-- `EndsAt w p ω s Q st hf k` says that on random bits `ω`, statement `s` halts from `st` in
exactly `k` steps, establishing `Q` (up to garbage, with zero net credits) on owned cells
disjoint from frame `hf`, and leaving `hf` unchanged. -/
def EndsAt (w : ℕ) (p : Program) (ω : ℕ → Bool) (s : Stmt) (Q : Outcome → Regs → Assn)
    (st : State) (hf : Heap) (k : ℕ) : Prop :=
  ∃ o st' h', Runs w p ω s st o st' k ∧ (Q o st'.regs * Assn.gc) h' 0 ∧
    h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOk w

/-- At `Oracle.none`, `OEndsAt` coincides with `EndsAt`. -/
theorem oEndsAt_none_iff {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt}
    {Q : Outcome → Regs → Assn} {st : State} {hf : Heap} {k : ℕ} :
    OEndsAt Oracle.none w p ω s (fun o ρ _ => Q o ρ) st () hf k ↔
      EndsAt w p ω s Q st hf k := by
  constructor
  · rintro ⟨o, st', _, h', hr, hq, hd, hin, hok⟩
    exact ⟨o, st', h', runsO_none_iff.mp hr, hq, hd, hin, hok.addrOk⟩
  · rintro ⟨o, st', h', hr, hq, hd, hin, hok⟩
    exact ⟨o, st', (), h', runsO_none_iff.mpr hr, hq, hd, hin, Heap.addrOkO_false_iff.mpr hok⟩

namespace EndsAt

variable {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt} {Q Q' : Outcome → Regs → Assn}
  {st : State} {hf : Heap} {k k₁ k₂ : ℕ}

/-- By determinism of `Runs`, the step count `k` of a good run is unique. -/
theorem det (h₁ : EndsAt w p ω s Q st hf k₁) (h₂ : EndsAt w p ω s Q st hf k₂) : k₁ = k₂ :=
  (oEndsAt_none_iff.mpr h₁).det (oEndsAt_none_iff.mpr h₂)

/-- Weakening the postcondition up to garbage. -/
theorem mono_post (he : EndsAt w p ω s Q st hf k) (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) :
    EndsAt w p ω s Q' st hf k :=
  oEndsAt_none_iff.mp ((oEndsAt_none_iff.mpr he).mono_post fun o ρ _ => hQ o ρ)

/-- Framing `EndsAt` with an assertion `R` holding at `c₂ ≤ 0` credits. -/
theorem frame {R : Assn} {h₂ : Heap} {c₂ : ℤ}
    (he : EndsAt w p ω s Q st (h₂.union hf) k) (hR : R h₂ c₂) (hc₂ : c₂ ≤ 0)
    (hok₂ : h₂.AddrOk w) (hd₂ : h₂.Disjoint hf) :
    EndsAt w p ω s (fun o ρ => Q o ρ * R) st hf k :=
  oEndsAt_none_iff.mp ((oEndsAt_none_iff.mpr he).frame hR hc₂ (Heap.addrOkO_false_iff.mpr hok₂) hd₂)

/-- Framing `EndsAt` with `Assn.gc`. -/
theorem frame_gc {h₂ : Heap}
    (he : EndsAt w p ω s Q st (h₂.union hf) k) (hok₂ : h₂.AddrOk w) (hd₂ : h₂.Disjoint hf) :
    EndsAt w p ω s (fun o ρ => Q o ρ * Assn.gc) st hf k :=
  he.frame (show Assn.gc h₂ 0 from le_rfl) le_rfl hok₂ hd₂

/-- `EndsAt` depends only on random bits at positions `≥ st.pos`. -/
theorem congr_bits_ge (he : EndsAt w p ω s Q st hf k) {ω' : ℕ → Bool}
    (heq : ∀ i, st.pos ≤ i → ω' i = ω i) : EndsAt w p ω' s Q st hf k :=
  oEndsAt_none_iff.mp ((oEndsAt_none_iff.mpr he).congr_bits_ge heq)

/-- `EndsAt` at cost `k ≤ c` implies `EndsOk` at budget `c`. -/
theorem to_endsOk (he : EndsAt w p ω s Q st hf k) {c : ℤ} (hk : (k : ℤ) ≤ c) :
    EndsOk w p ω s Q st hf c :=
  endsOk_iff_oEndsOk_none.mpr ((oEndsAt_none_iff.mpr he).to_oEndsOk hk)

/-- Conversely, `EndsOk` with a `ZeroCredit` postcondition gives `EndsAt` with `k ≤ c`. -/
theorem of_endsOk {c : ℤ} (he : EndsOk w p ω s Q st hf c) (hQ : ∀ o ρ, Assn.ZeroCredit (Q o ρ)) :
    ∃ k : ℕ, (k : ℤ) ≤ c ∧ EndsAt w p ω s Q st hf k := by
  obtain ⟨k, hk, he'⟩ := OEndsAt.of_oEndsOk (endsOk_iff_oEndsOk_none.mp he) fun o ρ _ => hQ o ρ
  exact ⟨k, hk, oEndsAt_none_iff.mp he'⟩

end EndsAt

/-- For any fixed `k`, the event `{ω | EndsAt w p ω s Q st hf k}` is measurable. -/
theorem measurableSet_endsAt {w : ℕ} {p : Program} (s : Stmt) (Q : Outcome → Regs → Assn)
    (st : State) (hf : Heap) (k : ℕ) :
    MeasurableSet {ω | EndsAt w p ω s Q st hf k} := by
  have heq : {ω | EndsAt w p ω s Q st hf k} =
      {ω | OEndsAt Oracle.none w p ω s (fun o ρ _ => Q o ρ) st () hf k} := by
    ext ω; exact oEndsAt_none_iff.symm
  rw [heq]; exact measurableSet_oEndsAt Oracle.none s (fun o ρ _ => Q o ρ) st () hf k

/-- The running time of `s` from `(st, hf)` with postcondition `Q` on bit stream `ω`: returns
`(k : ENNReal)` when `EndsAt w p ω s Q st hf k`, and `⊤` on failure or non-termination. -/
noncomputable def costOf (w : ℕ) (p : Program) (s : Stmt) (Q : Outcome → Regs → Assn)
    (st : State) (hf : Heap) (ω : ℕ → Bool) : ENNReal := by
  classical
  exact if h : ∃ k : ℕ, EndsAt w p ω s Q st hf k then (h.choose : ENNReal) else ⊤

/-- At `Oracle.none`, `costOfO` coincides with `costOf`. -/
theorem costOfO_none {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {ω : ℕ → Bool} :
    costOfO Oracle.none w p s (fun o ρ _ => Q o ρ) st () hf ω = costOf w p s Q st hf ω := by
  classical
  unfold costOfO costOf
  by_cases h : ∃ k : ℕ, EndsAt w p ω s Q st hf k
  · have hO : ∃ k : ℕ, OEndsAt Oracle.none w p ω s (fun o ρ _ => Q o ρ) st () hf k :=
      let ⟨k, hk⟩ := h; ⟨k, oEndsAt_none_iff.mpr hk⟩
    rw [dite_eq_left hO, dite_eq_left h]
    exact congrArg Nat.cast ((oEndsAt_none_iff.mp hO.choose_spec).det h.choose_spec)
  · have hO : ¬ ∃ k : ℕ, OEndsAt Oracle.none w p ω s (fun o ρ _ => Q o ρ) st () hf k :=
      fun ⟨k, hk⟩ => h ⟨k, oEndsAt_none_iff.mp hk⟩
    rw [dite_eq_right hO, dite_eq_right h]

theorem costOf_eq_nat_iff {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {ω : ℕ → Bool} {k : ℕ} :
    costOf w p s Q st hf ω = (k : ENNReal) ↔ EndsAt w p ω s Q st hf k := by
  rw [← costOfO_none, costOfO_eq_nat_iff, oEndsAt_none_iff]

theorem costOf_eq_top_iff {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {ω : ℕ → Bool} :
    costOf w p s Q st hf ω = ⊤ ↔ ¬ ∃ k : ℕ, EndsAt w p ω s Q st hf k := by
  rw [← costOfO_none, costOfO_eq_top_iff]; exact not_congr (exists_congr fun _ => oEndsAt_none_iff)

theorem costOf_lt_top_iff {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {ω : ℕ → Bool} :
    costOf w p s Q st hf ω < ⊤ ↔ ∃ k : ℕ, EndsAt w p ω s Q st hf k := by
  rw [← costOfO_none, costOfO_lt_top_iff]; exact exists_congr fun _ => oEndsAt_none_iff

theorem costOf_le_nat_iff {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {ω : ℕ → Bool} {T : ℕ} :
    costOf w p s Q st hf ω ≤ (T : ENNReal) ↔ ∃ k ≤ T, EndsAt w p ω s Q st hf k := by
  rw [← costOfO_none, costOfO_le_nat_iff]
  exact exists_congr fun _ => and_congr_right fun _ => oEndsAt_none_iff

theorem costOf_le_of_endsAt {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {ω : ℕ → Bool} {k : ℕ} (hk : EndsAt w p ω s Q st hf k) :
    costOf w p s Q st hf ω = (k : ENNReal) :=
  costOf_eq_nat_iff.mpr hk

theorem endsOk_of_costOf_le_nat {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {ω : ℕ → Bool} {T : ℕ}
    (hle : costOf w p s Q st hf ω ≤ (T : ENNReal)) :
    EndsOk w p ω s Q st hf (T : ℤ) :=
  endsOk_iff_oEndsOk_none.mpr (oEndsOk_of_costOfO_le_nat (costOfO_none.symm ▸ hle))

theorem costOf_le_of_endsOk {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {ω : ℕ → Bool} {T : ℕ}
    (he : EndsOk w p ω s Q st hf (T : ℤ)) (hQ : ∀ o ρ, Assn.ZeroCredit (Q o ρ)) :
    costOf w p s Q st hf ω ≤ (T : ENNReal) :=
  costOfO_none ▸ costOfO_le_of_oEndsOk (endsOk_iff_oEndsOk_none.mp he) fun o ρ _ => hQ o ρ

theorem costOf_mono_post {w : ℕ} {p : Program} {s : Stmt} {Q Q' : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {ω : ℕ → Bool} (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) :
    costOf w p s Q' st hf ω ≤ costOf w p s Q st hf ω := by
  simpa only [← costOfO_none] using costOfO_mono_post (O := Oracle.none) fun o ρ _ => hQ o ρ

theorem costOf_frame {w : ℕ} {p : Program} {s : Stmt} {Q : Outcome → Regs → Assn}
    {R : Assn} {st : State} {h₂ hf : Heap} {c₂ : ℤ} {ω : ℕ → Bool}
    (hR : R h₂ c₂) (hc₂ : c₂ ≤ 0) (hok₂ : h₂.AddrOk w) (hd₂ : h₂.Disjoint hf) :
    costOf w p s (fun o ρ => Q o ρ * R) st hf ω ≤ costOf w p s Q st (h₂.union hf) ω := by
  simpa only [← costOfO_none] using
    costOfO_frame (O := Oracle.none) (ds := ()) hR hc₂ (Heap.addrOkO_false_iff.mpr hok₂) hd₂

/-- `costOf` depends only on random bits at positions `≥ st.pos`. -/
theorem dependsOn_costOf (w : ℕ) (p : Program) (s : Stmt) (Q : Outcome → Regs → Assn)
    (st : State) (hf : Heap) :
    DependsOn (costOf w p s Q st hf) {i | st.pos ≤ i} := by
  have heq : costOf w p s Q st hf = costOfO Oracle.none w p s (fun o ρ _ => Q o ρ) st () hf :=
    funext fun _ => costOfO_none.symm
  rw [heq]; exact dependsOn_costOfO Oracle.none w p s (fun o ρ _ => Q o ρ) st () hf

/-- `costOf` is always measurable with respect to `coins`. -/
@[fun_prop]
theorem measurable_costOf (w : ℕ) (p : Program) (s : Stmt) (Q : Outcome → Regs → Assn)
    (st : State) (hf : Heap) :
    Measurable (costOf w p s Q st hf) := by
  have heq : costOf w p s Q st hf = costOfO Oracle.none w p s (fun o ρ _ => Q o ρ) st () hf :=
    funext fun _ => costOfO_none.symm
  rw [heq]; exact measurable_costOfO Oracle.none w p s (fun o ρ _ => Q o ρ) st () hf

/-! ### Markov's inequality -/

/-- Markov's inequality for an `ENNReal`-valued measurable random variable under `coins`. -/
theorem coins_ge_le_div_lintegral {X : (ℕ → Bool) → ENNReal} (hX : Measurable X)
    {t : ENNReal} (ht0 : t ≠ 0) (ht_top : t ≠ ⊤) :
    coins {ω | t ≤ X ω} ≤ (∫⁻ ω, X ω ∂coins) / t := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ht_top), mul_comm]
  exact mul_meas_ge_le_lintegral₀ hX.aemeasurable t

end Vizing
