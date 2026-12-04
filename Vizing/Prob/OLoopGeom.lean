module

public import Vizing.Prob.OLoopBase

/-!
# Oracle-parametric expected cost of geometric-progress while loops (`OTriE.loop_geom`)

This file proves `OTriE.loop_geom` under an arbitrary oracle `O : Oracle σ`: for a
while loop with invariant `I k` (`k` successes remaining, exiting at `k = 0`) where each iteration
from `k > 0` has expected cost at most `E_step` and succeeds (`m < k` or early return) with
probability at least `pProb > 0`, the total expected cost is at most
`(e.size + 1) + s * (E_step + (e.size + 1)) / pProb`.

The non-oracle `TriE.loop_geom` in `Vizing/Prob/LoopGeom.lean` is derived from this theorem at
`Oracle.none`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

namespace OTriE

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-- **Geometric-progress while-loop rule for `OTriE`** (used for Lemma 3.8 and the expectation
bound of Lemma 10.1, under an arbitrary oracle `O`): if `I k` records `k` successes remaining
(exiting at `k = 0`), and at every `k > 0` each iteration of `body` has expected cost at most
`E_step` and succeeds (`m < k` or early return) with probability at least `pProb > 0`, then the
loop has expected cost at most `(e.size + 1) + s * (E_step + (e.size + 1)) / pProb`. -/
theorem loop_geom {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn}
    {E_step pProb : ENNReal} (hp0 : pProb ≠ 0) (hp1 : pProb ≤ 1)
    (hI : ∀ k ρ ds₀, ∃ v, EvalsToO O.isPriv w ρ (I k ρ ds₀) e v ∧
      (k = 0 → v = 0 ∧ I 0 ρ ds₀ ≤ Q .normal ρ ds₀ * Assn.gc) ∧
      (k ≠ 0 → v ≠ 0 ∧
        OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * I k ρ' ds') body
          (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m ≤ k⌝ * I m ρ' ds')
            fun u => Q (.returned u)) E_step ∧
        ∀ st ds h hf c, c ≤ 0 → (⌜st.regs = ρ ∧ ds = ds₀⌝ * I k st.regs ds) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          pProb ≤ coins {ω | ∃ c₁, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < k⌝ * I m ρ' ds')
              fun u => Q (.returned u)) st ds hf c₁}))
    (s : ℕ) :
    OTriE O w p (I s) (.loop e body) Q
      (((e.size + 1 : ℕ) : ENNReal) +
        (s : ENNReal) * (E_step + ((e.size + 1 : ℕ) : ENNReal)) / pProb) := by
  by_cases hEtop : E_step = ⊤
  · subst hEtop
    intro st ds h hf c hc hIs hd hin hok hw
    by_cases hs : s = 0
    · subst hs
      obtain ⟨v, hev, hzero, _⟩ := hI 0 st.regs ds
      obtain ⟨rfl, hpost⟩ := hzero rfl
      have hval := hev.eval rfl hIs hok hin.of_union_left
      have hcost : ∀ ω, costOfO O w p (.loop e body) Q st ds hf ω ≤
          ((e.size + 1 : ℕ) : ENNReal) := fun ω => by
        have hend : OEndsAt O w p ω (.loop e body) Q st ds hf (e.size + 1) :=
          ⟨.normal, st, ds, h, runsO_loop_iff.mpr (Or.inl ⟨hval, rfl, rfl, rfl, rfl⟩),
            Assn.mul_gc_zero_of_le_zero (hpost h c hIs) hc, hd, hin, hok⟩
        rw [costOfO_eq_nat_iff.mpr hend]
      calc (∫⁻ ω, costOfO O w p (.loop e body) Q st ds hf ω ∂coins)
          ≤ ∫⁻ _, ((e.size + 1 : ℕ) : ENNReal) ∂coins := lintegral_mono hcost
        _ = ((e.size + 1 : ℕ) : ENNReal) := by simp
        _ ≤ _ := le_self_add
    · have hp_ne_top : pProb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
      have hs0 : (s : ENNReal) ≠ 0 := by simpa using hs
      have htop : (s : ENNReal) * (⊤ + ((e.size + 1 : ℕ) : ENNReal)) / pProb = ⊤ := by
        rw [top_add, ENNReal.mul_top hs0, ENNReal.top_div_of_ne_top hp_ne_top]
      rw [htop, add_top]; exact le_top
  let a : ENNReal := ((e.size + 1 : ℕ) : ENNReal)
  let B : ℕ → ENNReal := fun k => a + (k : ENNReal) * (E_step + a) / pProb
  have hp_ne_top : pProb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hB_mono : ∀ {m k}, m ≤ k → B m ≤ B k := fun hmk => by dsimp only [B]; gcongr
  have hI_as : ∀ k ρ ds₀, ∃ v, EvalsToO O.isPriv w ρ (I k ρ ds₀) e v ∧
      (k = 0 → v = 0 ∧ I 0 ρ ds₀ ≤ Q .normal ρ ds₀ * Assn.gc) ∧
      (k ≠ 0 → v ≠ 0 ∧
        ∀ st ds h hf c, c ≤ 0 → (⌜st.regs = ρ ∧ ds = ds₀⌝ * I k st.regs ds) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          coins {ω | ¬ ∃ c₁, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m ≤ k⌝ * I m ρ' ds')
              fun u => Q (.returned u)) st ds hf c₁} = 0 ∧
          pProb ≤ coins {ω | ∃ c₁, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < k⌝ * I m ρ' ds')
              fun u => Q (.returned u)) st ds hf c₁}) := by
    intro k ρ ds₀
    obtain ⟨v, hev, hz, hnz⟩ := hI k ρ ds₀
    refine ⟨v, hev, hz, fun hk => ?_⟩
    obtain ⟨hv, htri, hprob⟩ := hnz hk
    refine ⟨hv, fun st ds h hf c hc hpre hd hin hok hw =>
      ⟨?_, hprob st ds h hf c hc hpre hd hin hok hw⟩⟩
    have hE := htri st ds h hf c hc hpre hd hin hok hw
    by_contra hne
    let R_k := outcomePostO (fun ρ' ds' => ⨆ m, ⌜m ≤ k⌝ * I m ρ' ds') (fun u => Q (.returned u))
    have hinf : (∫⁻ ω, costOfO O w p body R_k st ds hf ω ∂coins) = ⊤ := by
      have hsub : {ω | ¬ ∃ c₁, OEndsAt O w p ω body R_k st ds hf c₁} =
          {ω | costOfO O w p body R_k st ds hf ω = ⊤} := by
        ext ω; exact costOfO_eq_top_iff.symm
      have hge : ⊤ * coins {ω | costOfO O w p body R_k st ds hf ω = ⊤} ≤
          ∫⁻ ω, costOfO O w p body R_k st ds hf ω ∂coins := by
        simpa using mul_meas_ge_le_lintegral₀ (measurable_costOfO O w p body R_k st ds hf).aemeasurable ⊤
      rw [← hsub, ENNReal.top_mul hne] at hge
      exact top_unique hge
    exact hEtop (top_unique (hinf ▸ hE))
  have hboundN : ∀ N k st ds h hf c, c ≤ 0 → I k st.regs ds h c → h.Disjoint hf →
      (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
      (∫⁻ ω, costLoopLeO O N w p e body Q st ds hf ω ∂coins) ≤ B k := by
    intro N
    induction N with
    | zero =>
      intro k st ds h hf c hc hIk hd hin hok hw
      obtain ⟨v, hev, hz, hnz⟩ := hI k st.regs ds
      have hval := hev.eval rfl hIk hok hin.of_union_left
      by_cases hk : k = 0
      · subst hk
        obtain ⟨rfl, _⟩ := hz rfl
        have hle : ∀ ω, costLoopLeO O 0 w p e body Q st ds hf ω ≤ a := fun ω => by
          by_cases hex : ∃ c', OEndsAtLoopLe O 0 w p ω e body Q st ds hf c'
          · obtain ⟨c', o, st', ds', h', hr, hq', hd', hin', hok'⟩ := hex
            cases hr with
            | exit _ _ _ _ _ _ _ _ _ =>
              rw [costLoopLeO_eq_nat
                ⟨.normal, st, ds, h', .exit 0 _ _ _ _ _ _ _ hval, hq', hd', hin', hok'⟩]
          · unfold costLoopLeO; rw [dite_eq_right_of_eq_false (eq_false hex)]; exact zero_le
        calc (∫⁻ ω, costLoopLeO O 0 w p e body Q st ds hf ω ∂coins)
            ≤ ∫⁻ _, a ∂coins := lintegral_mono hle
          _ = a := by simp
          _ ≤ B 0 := le_self_add
      · obtain ⟨hv, _, _⟩ := hnz hk
        have hzero : ∀ ω, costLoopLeO O 0 w p e body Q st ds hf ω = 0 := fun ω => by
          have hno : ¬ ∃ c', OEndsAtLoopLe O 0 w p ω e body Q st ds hf c' := by
            rintro ⟨c', o, st', ds', h', hr, _⟩
            cases hr with
            | exit _ _ _ _ _ _ _ _ he' => rw [hval] at he'; cases he'; exact hv rfl
          unfold costLoopLeO; rw [dite_eq_right_of_eq_false (eq_false hno)]
        simp [hzero]
    | succ N ih =>
      intro k st ds h hf c hc hIk hd hin hok hw
      obtain ⟨v, hev, hz, hnz⟩ := hI k st.regs ds
      have hval := hev.eval rfl hIk hok hin.of_union_left
      by_cases hk : k = 0
      · subst hk
        obtain ⟨rfl, hpost⟩ := hz rfl
        have hle : ∀ ω, costLoopLeO O (N + 1) w p e body Q st ds hf ω ≤ a := fun ω => by
          have hend : OEndsAtLoopLe O (N + 1) w p ω e body Q st ds hf (e.size + 1) :=
            ⟨.normal, st, ds, h, .exit (N + 1) _ _ _ _ _ _ _ hval,
              Assn.mul_gc_zero_of_le_zero (hpost h c hIk) hc, hd, hin, hok⟩
          rw [costLoopLeO_eq_nat hend]
        calc (∫⁻ ω, costLoopLeO O (N + 1) w p e body Q st ds hf ω ∂coins)
            ≤ ∫⁻ _, a ∂coins := lintegral_mono hle
          _ = a := by simp
          _ ≤ B 0 := le_self_add
      · obtain ⟨hv, htri, hprob⟩ := hnz hk
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        classical
        let R_all := outcomePostO (fun ρ' ds' => ⨆ m, ⌜m ≤ k' + 1⌝ * I m ρ' ds')
          (fun u => Q (.returned u))
        let R_lt := outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < k' + 1⌝ * I m ρ' ds')
          (fun u => Q (.returned u))
        have hE1 := htri st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hIk⟩) hd hin hok hw
        have hfail0 : coins {ω | ¬ ∃ c₁, OEndsAt O w p ω body R_all st ds hf c₁} = 0 := by
          obtain ⟨_, _, _, hnz_as⟩ := hI_as (k' + 1) st.regs ds
          exact ((hnz_as (Nat.succ_ne_zero k')).2 st ds h hf c hc
            (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hIk⟩) hd hin hok hw).1
        have hsucc_ge := hprob st ds h hf c hc
          (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hIk⟩) hd hin hok hw
        let GoodLt (st₁ : State) (ds₁ : σ) : Prop :=
          ∃ h₁, ((⨆ m, ⌜m < k' + 1⌝ * I m st₁.regs ds₁) * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
            (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w
        let GoodAll (st₁ : State) (ds₁ : σ) : Prop :=
          ∃ h₁, ((⨆ m, ⌜m ≤ k' + 1⌝ * I m st₁.regs ds₁) * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
            (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w
        let τ_lt : (ℕ → Bool) → Option (ℕ × (State × σ)) := fun ω =>
          if h : ∃ x : State × σ, ∃ c₁, RunsO O w p ω body st ds .normal x.1 x.2 c₁ ∧
              GoodLt x.1 x.2 then
            some (h.choose.1.pos, h.choose)
          else none
        let τ_eq : (ℕ → Bool) → Option (ℕ × (State × σ)) := fun ω =>
          if h : (∃ x : State × σ, ∃ c₁, RunsO O w p ω body st ds .normal x.1 x.2 c₁ ∧
                GoodAll x.1 x.2) ∧
              ¬ (∃ c₁, OEndsAt O w p ω body R_lt st ds hf c₁) then
            some (h.1.choose.1.pos, h.1.choose)
          else none
        have hτ_lt_some : ∀ ω q x, τ_lt ω = some (q, x) →
            q = x.1.pos ∧ (∃ c₁, RunsO O w p ω body st ds .normal x.1 x.2 c₁) ∧
              GoodLt x.1 x.2 := by
          intro ω q x hω
          dsimp only [τ_lt] at hω; split_ifs at hω with h
          simp only [Option.some.injEq, Prod.mk.injEq] at hω
          obtain ⟨rfl, rfl⟩ := hω; obtain ⟨c₁, hr, hg⟩ := h.choose_spec
          exact ⟨rfl, ⟨c₁, hr⟩, hg⟩
        have hτ_lt : PrefixDetermined τ_lt := by
          intro ω ω' q x hω heq
          obtain ⟨rfl, ⟨c₁, hr⟩, hg⟩ := hτ_lt_some ω q x hω
          have hr' : RunsO O w p ω' body st ds .normal x.1 x.2 c₁ :=
            hr.congr_bits fun i _ hi => heq i hi
          have h' : ∃ y : State × σ, ∃ c₂, RunsO O w p ω' body st ds .normal y.1 y.2 c₂ ∧
              GoodLt y.1 y.2 := ⟨x, c₁, hr', hg⟩
          dsimp only [τ_lt]; rw [dite_eq_left_of_eq_true (eq_true h')]
          obtain ⟨c₂, hr₂, _⟩ := h'.choose_spec
          have hdet := hr₂.det hr'
          have hpeq : h'.choose = x := Prod.ext hdet.2.1 hdet.2.2.1
          rw [hpeq]
        have hτ_eq_some : ∀ ω q x, τ_eq ω = some (q, x) →
            q = x.1.pos ∧ (∃ c₁, RunsO O w p ω body st ds .normal x.1 x.2 c₁) ∧
              GoodAll x.1 x.2 ∧ ¬ (∃ c₁, OEndsAt O w p ω body R_lt st ds hf c₁) := by
          intro ω q x hω
          dsimp only [τ_eq] at hω; split_ifs at hω with h
          simp only [Option.some.injEq, Prod.mk.injEq] at hω
          obtain ⟨rfl, rfl⟩ := hω; obtain ⟨c₁, hr, hg⟩ := h.1.choose_spec
          exact ⟨rfl, ⟨c₁, hr⟩, hg, h.2⟩
        have hτ_eq : PrefixDetermined τ_eq := by
          intro ω ω' q x hω heq
          obtain ⟨rfl, ⟨c₁, hr⟩, hg, hnot⟩ := hτ_eq_some ω q x hω
          have hr' : RunsO O w p ω' body st ds .normal x.1 x.2 c₁ :=
            hr.congr_bits fun i _ hi => heq i hi
          have hnot' : ¬ ∃ c₂, OEndsAt O w p ω' body R_lt st ds hf c₂ := by
            rintro ⟨c₂, o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'.det hr₂
            exact hnot ⟨c₁, .normal, x.1, x.2, h₂, hr, hq₂, hd₂, hin₂, hok₂⟩
          have h' : (∃ y : State × σ, ∃ c₂, RunsO O w p ω' body st ds .normal y.1 y.2 c₂ ∧
                GoodAll y.1 y.2) ∧
              ¬ (∃ c₂, OEndsAt O w p ω' body R_lt st ds hf c₂) := ⟨⟨x, c₁, hr', hg⟩, hnot'⟩
          dsimp only [τ_eq]; rw [dite_eq_left_of_eq_true (eq_true h')]
          obtain ⟨c₂, hr₂, _⟩ := h'.1.choose_spec
          have hdet := hr₂.det hr'
          have hpeq : h'.1.choose = x := Prod.ext hdet.2.1 hdet.2.2.1
          rw [hpeq]
        have hih_of : ∀ (m : ℕ) (st₁ : State) (ds₁ : σ) (h_i h_g : Heap) (c_i : ℤ),
            c_i ≤ 0 → I m st₁.regs ds₁ h_i c_i → h_i.Disjoint (h_g.union hf) →
            ((h_i.union h_g).union hf).In st₁.mem → h_i.AddrOkO O.isPriv w →
            h_g.AddrOkO O.isPriv w → h_g.Disjoint hf → WordsOk w st₁ →
            (∫⁻ ω', costLoopLeO O N w p e body Q st₁ ds₁ hf ω' ∂coins) ≤ B m := by
          intro m st₁ ds₁ h_i h_g c_i hci hIm hdi hini hoki hokg hdg hw₁
          have hnull₁ := coins_not_oEndsAt_loop_geom I hp0 hp1 hI_as m st₁ ds₁ h_i (h_g.union hf)
            c_i hci hIm hdi (by rwa [← Heap.union_assoc]) hoki hw₁
          have hfin_ae₁ : ∀ᵐ ω' ∂coins,
              ∃ k', OEndsAt O w p ω' (.loop e body) Q st₁ ds₁ (h_g.union hf) k' := by
            rw [ae_iff]; exact hnull₁
          have hae_le : costLoopLeO O N w p e body Q st₁ ds₁ hf ≤ᵐ[coins]
              costLoopLeO O N w p e body Q st₁ ds₁ (h_g.union hf) := by
            filter_upwards [hfin_ae₁] with ω' ⟨k', o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩
            by_cases hex : ∃ c', OEndsAtLoopLe O N w p ω' e body Q st₁ ds₁ hf c'
            · obtain ⟨c', o₁, st', ds', h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ := hex
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hr₁.to_runsO.det hr₂
              have hleN : OEndsAtLoopLe O N w p ω' e body Q st₁ ds₁ (h_g.union hf) c' :=
                ⟨o₁, st', ds', h₂, hr₁, hq₂, hd₂, hin₂, hok₂⟩
              rw [costLoopLeO_eq_nat ⟨o₁, st', ds', h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩,
                costLoopLeO_eq_nat hleN]
            · unfold costLoopLeO; rw [dite_eq_right_of_eq_false (eq_false hex)]; exact zero_le
          exact le_trans (lintegral_mono_ae hae_le)
            (ih m st₁ ds₁ h_i (h_g.union hf) c_i hci hIm hdi
              (by rwa [← Heap.union_assoc]) hoki hw₁)
        have hih_lt : ∀ ω q x, τ_lt ω = some (q, x) →
            (∫⁻ ω', costLoopLeO O N w p e body Q x.1 x.2 hf ω' ∂coins) ≤ B k' := by
          intro ω q x hω
          obtain ⟨_, ⟨c₁, hr⟩, h₁, hq₁, hd₁, hin₁, hok₁⟩ := hτ_lt_some ω q x hω
          obtain ⟨h_i, h_g, c_i, c_g, hd_ig, rfl, hcsum, hsup, hcg⟩ := hq₁
          obtain ⟨m, hm⟩ := (Assn.iSup_apply _ _ _).mp hsup
          obtain ⟨hmlt, hIm⟩ := Assn.pure_mul_apply.mp hm
          have hci : c_i ≤ 0 := by have : 0 ≤ c_g := hcg; omega
          rw [Heap.disjoint_union_left] at hd₁
          rw [Heap.addrOkO_union] at hok₁
          exact le_trans (hih_of m x.1 x.2 h_i h_g c_i hci hIm
            (Heap.disjoint_union_right.mpr ⟨hd_ig, hd₁.1⟩) hin₁ hok₁.1 hok₁.2 hd₁.2
            (RunsO.wordsOk hr hw).1) (hB_mono (Nat.lt_succ_iff.mp hmlt))
        have hih_eq : ∀ ω q x, τ_eq ω = some (q, x) →
            (∫⁻ ω', costLoopLeO O N w p e body Q x.1 x.2 hf ω' ∂coins) ≤ B (k' + 1) := by
          intro ω q x hω
          obtain ⟨_, ⟨c₁, hr⟩, ⟨h₁, hq₁, hd₁, hin₁, hok₁⟩, _⟩ := hτ_eq_some ω q x hω
          obtain ⟨h_i, h_g, c_i, c_g, hd_ig, rfl, hcsum, hsup, hcg⟩ := hq₁
          obtain ⟨m, hm⟩ := (Assn.iSup_apply _ _ _).mp hsup
          obtain ⟨hmle, hIm⟩ := Assn.pure_mul_apply.mp hm
          have hci : c_i ≤ 0 := by have : 0 ≤ c_g := hcg; omega
          rw [Heap.disjoint_union_left] at hd₁
          rw [Heap.addrOkO_union] at hok₁
          exact le_trans (hih_of m x.1 x.2 h_i h_g c_i hci hIm
            (Heap.disjoint_union_right.mpr ⟨hd_ig, hd₁.1⟩) hin₁ hok₁.1 hok₁.2 hd₁.2
            (RunsO.wordsOk hr hw).1) (hB_mono hmle)
        have hF_ae : costLoopLeO O (N + 1) w p e body Q st ds hf ≤ᵐ[coins]
            fun ω => (a + costOfO O w p body R_all st ds hf ω) +
              ((match τ_lt ω with
                | none => 0
                | some (_, x) => costLoopLeO O N w p e body Q x.1 x.2 hf ω) +
               (match τ_eq ω with
                | none => 0
                | some (_, x) => costLoopLeO O N w p e body Q x.1 x.2 hf ω)) := by
          have hall_ae : ∀ᵐ ω ∂coins, ∃ c₁, OEndsAt O w p ω body R_all st ds hf c₁ := by
            rw [ae_iff]; exact hfail0
          filter_upwards [hall_ae] with ω ⟨c₁, o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩
          have hcbody : costOfO O w p body R_all st ds hf ω = (c₁ : ENNReal) :=
            costOfO_eq_nat_iff.mpr ⟨o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩
          by_cases hex : ∃ c', OEndsAtLoopLe O (N + 1) w p ω e body Q st ds hf c'
          · obtain ⟨c', hc'⟩ := hex
            have ⟨o', st', ds', h', hr', hq', hd', hin', hok'⟩ := hc'
            rw [costLoopLeO_eq_nat hc', hcbody]
            cases hr' with
            | exit _ _ _ _ _ _ _ _ he' => rw [hval] at he'; cases he'; exact absurd rfl hv
            | ret _ _ _ _ _ _ _ _ _ _ _ u c₁' _ _ hb' =>
              obtain ⟨_, _, _, rfl⟩ := hb'.det hr₁
              have : ((e.size + c₁' + 1 : ℕ) : ENNReal) = a + (c₁' : ENNReal) := by
                dsimp only [a]; push_cast; ring
              rw [this]; exact le_self_add
            | step _ _ _ _ _ _ _ st₁' _ _ ds₁' _ _ _ c₁' c₂ _ _ hb' hrest =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hb'.det hr₁
              have hc₂ : costLoopLeO O N w p e body Q st₁' ds₁' hf ω = (c₂ : ENNReal) :=
                costLoopLeO_eq_nat ⟨o', st', ds', h', hrest, hq', hd', hin', hok'⟩
              have hsum : ((e.size + c₁' + c₂ + 1 : ℕ) : ENNReal) =
                  (a + (c₁' : ENNReal)) + (c₂ : ENNReal) := by
                dsimp only [a]; push_cast; ring
              rw [hsum, ← hc₂]
              by_cases hlt : ∃ c₁'', OEndsAt O w p ω body R_lt st ds hf c₁''
              · obtain ⟨c₁'', o₁'', st₁'', ds₁'', h₁'', hr₁'', hq₁'', hd₁'', hin₁'', hok₁''⟩ := hlt
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hr₁.det hr₁''
                have hglt : GoodLt st₁' ds₁' := ⟨h₁'', hq₁'', hd₁'', hin₁'', hok₁''⟩
                have hτw : τ_lt ω = some (st₁'.pos, (st₁', ds₁')) := by
                  have hex' : ∃ y : State × σ, ∃ c₂,
                      RunsO O w p ω body st ds .normal y.1 y.2 c₂ ∧ GoodLt y.1 y.2 :=
                    ⟨(st₁', ds₁'), c₁', hr₁, hglt⟩
                  dsimp only [τ_lt]; rw [dite_eq_left_of_eq_true (eq_true hex')]
                  obtain ⟨c₂', hr₂', _⟩ := hex'.choose_spec
                  have hdet := hr₂'.det hr₁
                  have hpeq : hex'.choose = (st₁', ds₁') := Prod.ext hdet.2.1 hdet.2.2.1
                  rw [hpeq]
                rw [hτw]; gcongr; exact le_self_add
              · have hgall : GoodAll st₁' ds₁' := ⟨h₁, hq₁, hd₁, hin₁, hok₁⟩
                have hτw : τ_eq ω = some (st₁'.pos, (st₁', ds₁')) := by
                  have hex' : (∃ y : State × σ, ∃ c₂,
                        RunsO O w p ω body st ds .normal y.1 y.2 c₂ ∧ GoodAll y.1 y.2) ∧
                      ¬ ∃ c₁'', OEndsAt O w p ω body R_lt st ds hf c₁'' :=
                    ⟨⟨(st₁', ds₁'), c₁', hr₁, hgall⟩, hlt⟩
                  dsimp only [τ_eq]; rw [dite_eq_left_of_eq_true (eq_true hex')]
                  obtain ⟨c₂', hr₂', _⟩ := hex'.1.choose_spec
                  have hdet := hr₂'.det hr₁
                  have hpeq : hex'.1.choose = (st₁', ds₁') := Prod.ext hdet.2.1 hdet.2.2.1
                  rw [hpeq]
                rw [hτw]; gcongr; exact le_add_self
          · unfold costLoopLeO; rw [dite_eq_right_of_eq_false (eq_false hex)]; exact zero_le
        have hbind_lt := coins_lintegral_bind_const_le τ_lt hτ_lt
          (fun x => costLoopLeO O N w p e body Q x.1 x.2 hf) (B k')
          (fun _ _ x _ => measurable_costLoopLeO O N e body Q x.1 x.2 hf)
          (fun ω q x hω => by
            obtain ⟨rfl, -⟩ := hτ_lt_some ω q x hω
            exact dependsOn_costLoopLeO O N e body Q x.1 x.2 hf)
          hih_lt
        have hbind_eq := coins_lintegral_bind_const_le τ_eq hτ_eq
          (fun x => costLoopLeO O N w p e body Q x.1 x.2 hf) (B (k' + 1))
          (fun _ _ x _ => measurable_costLoopLeO O N e body Q x.1 x.2 hf)
          (fun ω q x hω => by
            obtain ⟨rfl, -⟩ := hτ_eq_some ω q x hω
            exact dependsOn_costLoopLeO O N e body Q x.1 x.2 hf)
          hih_eq
        let S_lt := {ω | ∃ c₁, OEndsAt O w p ω body R_lt st ds hf c₁}
        have hS_lt_meas : MeasurableSet S_lt := by
          have : S_lt = ⋃ c₁ : ℕ, {ω | OEndsAt O w p ω body R_lt st ds hf c₁} := by
            ext ω; simp [S_lt]
          rw [this]
          exact MeasurableSet.iUnion fun c₁ => measurableSet_oEndsAt O body R_lt st ds hf c₁
        have hsub_lt : {ω | (τ_lt ω).isSome} ⊆ S_lt := by
          intro ω hω
          rcases Option.isSome_iff_exists.mp hω with ⟨⟨q, x⟩, hq⟩
          obtain ⟨_, ⟨c₁, hr⟩, h₁, hq₁, hd₁, hin₁, hok₁⟩ := hτ_lt_some ω q x hq
          exact ⟨c₁, .normal, x.1, x.2, h₁, hr, hq₁, hd₁, hin₁, hok₁⟩
        have hsub_eq : {ω | (τ_eq ω).isSome} ⊆ S_ltᶜ := by
          intro ω hω
          rcases Option.isSome_iff_exists.mp hω with ⟨⟨q, x⟩, hq⟩
          exact (hτ_eq_some ω q x hq).2.2.2
        have hsum1 : coins S_lt + coins {ω | (τ_eq ω).isSome} ≤ 1 := by
          calc coins S_lt + coins {ω | (τ_eq ω).isSome}
              ≤ coins S_lt + coins S_ltᶜ := add_le_add_right (measure_mono hsub_eq) _
            _ = 1 := by rw [measure_add_measure_compl hS_lt_meas, measure_univ]
        have hm_lt : Measurable (fun ω => match τ_lt ω with
            | none => (0 : ENNReal)
            | some (_, x) => costLoopLeO O N w p e body Q x.1 x.2 hf ω) := by
          let I' := Σ q : ℕ, (Fin q → Bool)
          let pExt (q : ℕ) (b : Fin q → Bool) : ℕ → Bool :=
            fun i => if h : i < q then b ⟨i, h⟩ else false
          let pCyl (q : ℕ) (b : Fin q → Bool) : Set (ℕ → Bool) := {ω | ∀ i : Fin q, ω i.1 = b i}
          let gd (idx : I') : Prop := ∃ x, τ_lt (pExt idx.1 idx.2) = some (idx.1, x)
          choose stv hstv using fun idx : {idx : I' // gd idx} => idx.2
          have hτ_on : ∀ idx ω, ω ∈ pCyl idx.1.1 idx.1.2 → τ_lt ω = some (idx.1.1, stv idx) :=
            fun idx ω hω => hτ_lt (hstv idx) fun i hi => by simp [pExt, hi, hω ⟨i, hi⟩]
          have hdisj : Pairwise fun idx₁ idx₂ : {idx : I' // gd idx} =>
              Disjoint (pCyl idx₁.1.1 idx₁.1.2) (pCyl idx₂.1.1 idx₂.1.2) := by
            intro idx₁ idx₂ hne
            rw [Set.disjoint_left]
            intro ω h₁ h₂
            have heq := (hτ_on idx₁ ω h₁).symm.trans (hτ_on idx₂ ω h₂)
            injection heq with hpr
            have hq : idx₁.1.1 = idx₂.1.1 := congrArg Prod.fst hpr
            apply hne
            rcases idx₁ with ⟨⟨q₁, b₁⟩, _⟩; rcases idx₂ with ⟨⟨q₂, b₂⟩, _⟩
            dsimp only at hq; subst hq; ext
            · rfl
            · exact heq_of_eq (funext fun i => (h₁ i).symm.trans (h₂ i))
          have heq : (fun ω => match τ_lt ω with
              | none => (0 : ENNReal)
              | some (_, x) => costLoopLeO O N w p e body Q x.1 x.2 hf ω) =
              fun ω => ∑' idx : {idx : I' // gd idx},
                (pCyl idx.1.1 idx.1.2).indicator
                  (costLoopLeO O N w p e body Q (stv idx).1 (stv idx).2 hf) ω := by
            funext ω
            cases h : τ_lt ω with
            | none =>
              symm; refine ENNReal.tsum_eq_zero.mpr fun idx => ?_
              have hnot : ω ∉ pCyl idx.1.1 idx.1.2 := fun hm => by rw [hτ_on idx ω hm] at h; cases h
              simp [hnot]
            | some qs =>
              rcases qs with ⟨q, x⟩
              let b : Fin q → Bool := fun i => ω i.1
              have hgd : gd ⟨q, b⟩ := ⟨x, hτ_lt h fun i hi => by simp [pExt, hi, b]⟩
              let idx₀ : {idx : I' // gd idx} := ⟨⟨q, b⟩, hgd⟩
              have hmem₀ : ω ∈ pCyl q b := fun _ => rfl
              have hst_eq : stv idx₀ = x := by
                have h1 := (hτ_on idx₀ ω hmem₀).symm.trans h
                injection h1 with hp'; exact congrArg Prod.snd hp'
              rw [tsum_eq_single idx₀]
              · exact (by rw [Set.indicator_of_mem hmem₀, hst_eq] :
                  (pCyl idx₀.1.1 idx₀.1.2).indicator
                    (costLoopLeO O N w p e body Q (stv idx₀).1 (stv idx₀).2 hf) ω = _).symm
              · intro idx hidx
                have hnot : ω ∉ pCyl idx.1.1 idx.1.2 := fun hm =>
                  Set.disjoint_left.mp (hdisj hidx) hm hmem₀
                simp [hnot]
          rw [heq]
          refine Measurable.tsum fun idx =>
            (measurable_costLoopLeO O N e body Q (stv idx).1 (stv idx).2 hf).indicator ?_
          refine measurableSet_of_dependsOn_finite (Set.finite_lt_nat idx.1.1) ?_
          intro ω₁ ω₂ heq'
          apply propext
          exact ⟨fun h i => by rw [← heq' i.1 i.isLt, h i],
            fun h i => by rw [heq' i.1 i.isLt, h i]⟩
        have halg : (a + E_step) + (pProb * B k' + (1 - pProb) * B (k' + 1)) = B (k' + 1) := by
          dsimp only [B]
          have hstep_eq : a + ((k' + 1 : ℕ) : ENNReal) * (E_step + a) / pProb =
              (a + (k' : ENNReal) * (E_step + a) / pProb) + (E_step + a) / pProb := by
            push_cast
            rw [add_mul, one_mul, ENNReal.add_div, add_assoc]
          rw [hstep_eq]
          set X := a + (k' : ENNReal) * (E_step + a) / pProb
          set D := (E_step + a) / pProb
          have hpD : pProb * D = E_step + a := by
            dsimp only [D]
            rw [mul_comm, ENNReal.div_mul_cancel hp0 hp_ne_top]
          calc (a + E_step) + (pProb * X + (1 - pProb) * (X + D))
              = pProb * D + ((pProb * X + (1 - pProb) * X) + (1 - pProb) * D) := by
                rw [add_comm a E_step, ← hpD, mul_add (1 - pProb)]; ac_rfl
            _ = (pProb * D + (1 - pProb) * D) + (pProb + (1 - pProb)) * X := by
                rw [← add_mul]; ac_rfl
            _ = (pProb + (1 - pProb)) * D + 1 * X := by
                rw [← add_mul, add_tsub_cancel_of_le hp1]
            _ = X + D := by
                rw [add_tsub_cancel_of_le hp1, one_mul, one_mul, add_comm]
        calc (∫⁻ ω, costLoopLeO O (N + 1) w p e body Q st ds hf ω ∂coins)
            ≤ ∫⁻ ω, ((a + costOfO O w p body R_all st ds hf ω) +
                ((match τ_lt ω with
                  | none => 0
                  | some (_, x) => costLoopLeO O N w p e body Q x.1 x.2 hf ω) +
                 (match τ_eq ω with
                  | none => 0
                  | some (_, x) => costLoopLeO O N w p e body Q x.1 x.2 hf ω))) ∂coins :=
              lintegral_mono_ae hF_ae
          _ = (∫⁻ ω, (a + costOfO O w p body R_all st ds hf ω) ∂coins) +
                ((∫⁻ ω, (match τ_lt ω with
                  | none => 0
                  | some (_, x) => costLoopLeO O N w p e body Q x.1 x.2 hf ω) ∂coins) +
                 (∫⁻ ω, (match τ_eq ω with
                  | none => 0
                  | some (_, x) => costLoopLeO O N w p e body Q x.1 x.2 hf ω) ∂coins)) := by
              have hm1 : Measurable (fun ω => a + costOfO O w p body R_all st ds hf ω) :=
                measurable_const.add (measurable_costOfO O w p body R_all st ds hf)
              rw [lintegral_add_left hm1 _]
              congr 1
              exact lintegral_add_left hm_lt _
          _ ≤ (a + E_step) + (coins {ω | (τ_lt ω).isSome} * B k' +
                coins {ω | (τ_eq ω).isSome} * B (k' + 1)) := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
              refine add_le_add (add_le_add_right hE1 a) (add_le_add ?_ ?_)
              · convert hbind_lt using 2; funext ω; cases τ_lt ω <;> rfl
              · convert hbind_eq using 2; funext ω; cases τ_eq ω <;> rfl
          _ ≤ (a + E_step) + (coins S_lt * B k' + coins {ω | (τ_eq ω).isSome} * B (k' + 1)) := by
              gcongr
          _ ≤ (a + E_step) + (pProb * B k' + (1 - pProb) * B (k' + 1)) :=
              add_le_add_right (ennreal_weighted_le hp1 hsucc_ge hsum1 (hB_mono (Nat.le_succ k'))) _
          _ = B (k' + 1) := halg
  intro st ds h hf c hc hIs hd hin hok hw
  have hnull := coins_not_oEndsAt_loop_geom I hp0 hp1 hI_as s st ds h hf c hc hIs hd hin hok hw
  have hae : costOfO O w p (.loop e body) Q st ds hf =ᵐ[coins]
      fun ω => ⨆ N : ℕ, costLoopLeO O N w p e body Q st ds hf ω := by
    have hfin_ae : ∀ᵐ ω ∂coins, ∃ c', OEndsAt O w p ω (.loop e body) Q st ds hf c' := by
      rw [ae_iff]; exact hnull
    filter_upwards [hfin_ae] with ω ⟨c', hc'⟩
    rw [costOfO_eq_nat_iff.mpr hc']
    obtain ⟨o, st', ds', h', hr, hq, hd', hin', hok'⟩ := hc'
    obtain ⟨N₀, hN₀⟩ := RunsLoopLeO.of_runsO hr
    refine le_antisymm ?_ (iSup_le fun N => ?_)
    · exact le_iSup_of_le N₀
        (le_of_eq (costLoopLeO_eq_nat ⟨o, st', ds', h', hN₀, hq, hd', hin', hok'⟩).symm)
    · by_cases hex : ∃ c₂, OEndsAtLoopLe O N w p ω e body Q st ds hf c₂
      · obtain ⟨c₂, hc₂⟩ := hex
        rw [costLoopLeO_eq_nat hc₂, hc₂.to_oEndsAt.det ⟨o, st', ds', h', hr, hq, hd', hin', hok'⟩]
      · unfold costLoopLeO; rw [dite_eq_right_of_eq_false (eq_false hex)]; exact zero_le
  rw [lintegral_congr_ae hae,
    lintegral_iSup (fun N => measurable_costLoopLeO O N e body Q st ds hf)
      (fun _ _ hle ω => costLoopLeO_mono hle e body Q st ds hf ω)]
  exact iSup_le fun N => hboundN N s st ds h hf c hc hIs hd hin hok hw

end OTriE

end Vizing
