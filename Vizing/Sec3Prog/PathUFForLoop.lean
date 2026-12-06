module

public import Vizing.Sec3Prog.PathUFSetup

/-!
# Full `for` loop of Algorithm 1 on `PathUF` and model-cost comparison

Completes Item 1 of the Section 3 data structures:

* `IsFirstActivePickPhi` and `withFirstActivePickPhi`: instantiate `BipExtChoices.pickPhi` to
  choose the smallest-index active edge in `Φ'` (leaving `orient` and `pickMiss` unchanged, so
  `whileRun` is untouched).
* `pathUFForRun`: executes the entire `for` loop (`forLoopRun G Δ ch α β S.fSt`) in
  `O((kPhi + 1) * (Nat.log 2 M.V + 1))` steps, ending with `act` all zeros.
* `pathUFRunForLoop`: end-to-end WordRAM procedure running `pathUFInitActInc`, `pathUFInitAB`,
  `pathUFForRun`, `pathUFReadout`, and `pathUFForClear` from `Assn.free` scratch memory, outputting
  the exact final edge colors `optColorWord (fRes.χ (M.globE i hi))` of
  `fRes = forLoopRun G Δ ch α β (initForLoopState stMid)`, returning all internal scratch memory
  completely zeroed (`Assn.free`), and running in
  `O((abSetup + fRes.steps + 1) * (Nat.log 2 (max n 2) + 1))` steps — within `O(log n)` of
  Algorithm 1's model cost (`bipartiteExtensionRun.forSteps`).
* `pathUFForMod`: non-recursive module bundling all graph-level `PathUF` procedures (callers
  before callees, calling `pathUFCoreMod`), with `pathUFForMod_noRand` and `pathUFForMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Canonical `pickPhi` order and `forLoopRun` step-count lemmas -/

/-- A choice function `ch` picks the smallest-index active edge in `Φ'` under `M`. -/
def IsFirstActivePickPhi {n m : ℕ} (M : PathUFMap n m) (kAB kPhi : ℕ) (hsum : kAB + kPhi = M.K)
    {G : EdgeGraph (Fin n) (Fin m)} {Δ : ℕ} (ch : BipExtChoices G Δ) : Prop :=
  ∀ (Φ' : Finset (Fin m)) (hne : Φ'.Nonempty) (i : ℕ) (hi : i < kPhi),
    M.globE (kAB + i) (by omega) ∈ Φ' →
    (∀ j (hj : j < i), M.globE (kAB + j) (by omega) ∉ Φ') →
    ch.pickPhi Φ' hne = M.globE (kAB + i) (by omega)

/-- Replace `ch₀.pickPhi` by picking the smallest-index active edge in `Φ'` under `M`, leaving
`orient` and `pickMiss` unchanged. -/
noncomputable def withFirstActivePickPhi {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)} {Δ : ℕ}
    (ch₀ : BipExtChoices G Δ) (M : PathUFMap n m) (kAB kPhi : ℕ) (hsum : kAB + kPhi = M.K) :
    BipExtChoices G Δ where
  orient := ch₀.orient
  orient_spec := ch₀.orient_spec
  pickMiss := ch₀.pickMiss
  pickMiss_mem := ch₀.pickMiss_mem
  pickPhi := fun S hS => by
    classical
    exact if h : ∃ i, ∃ hi : i < kPhi, M.globE (kAB + i) (by omega) ∈ S then
      let i₀ := Nat.find h
      M.globE (kAB + i₀) (by have := (Nat.find_spec h).1; omega)
    else
      ch₀.pickPhi S hS
  pickPhi_mem := fun S hS => by
    classical
    dsimp only
    split_ifs with h
    · exact (Nat.find_spec h).2
    · exact ch₀.pickPhi_mem S hS

theorem withFirstActivePickPhi_isFirstActive {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)} {Δ : ℕ}
    (ch₀ : BipExtChoices G Δ) (M : PathUFMap n m) (kAB kPhi : ℕ) (hsum : kAB + kPhi = M.K) :
    IsFirstActivePickPhi M kAB kPhi hsum (withFirstActivePickPhi ch₀ M kAB kPhi hsum) := by
  classical
  intro Φ' hne i hi hmem hmin
  unfold withFirstActivePickPhi
  dsimp only
  have hex : ∃ t, ∃ ht : t < kPhi, M.globE (kAB + t) (by omega) ∈ Φ' := ⟨i, hi, hmem⟩
  simp only [hex, ↓reduceDIte]
  have hfind : Nat.find hex = i := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨hi, hmem⟩, fun j hj ⟨hjk, hjmem⟩ => hmin j hj hjmem⟩
  congr 1; simp [hfind]

theorem forLoopRun_empty {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (ch : BipExtChoices G Δ) (α β : ℕ)
    {st : ForLoopState E} (hemp : st.Φ' = ∅) :
    forLoopRun G Δ ch α β st = st := by
  rw [forLoopRun]
  simp [hemp]

theorem forLoopRun_nonempty {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (ch : BipExtChoices G Δ) (α β : ℕ)
    {st : ForLoopState E} (hne : st.Φ'.Nonempty) :
    forLoopRun G Δ ch α β st =
      forLoopRun G Δ ch α β (forLoopStep G Δ α β st (ch.pickPhi st.Φ' hne)) := by
  rw [forLoopRun]
  simp [hne]

/-- `forLoopStep` only ever colors edges with `α` or `β` (or flips `{α, β}`), so any edge with
color `some c` (`c ∉ {α, β}`) already had color `some c` before the step. -/
theorem forLoopStep_color_of_ne_ab {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ} {st : ForLoopState E} {e f : E} {c : ℕ}
    (hcα : c ≠ α) (hcβ : c ≠ β)
    (hfc : (forLoopStep G Δ α β st e).χ f = some c) :
    st.χ f = some c := by
  classical
  unfold forLoopStep at hfc
  dsimp only at hfc
  split_ifs at hfc with hpop h1 h2 <;> dsimp only at hfc
  · by_cases hfe : f = e
    · subst hfe; rw [Function.update_self] at hfc; exact absurd (Option.some.inj hfc) hcα.symm
    · rwa [Function.update_of_ne hfe] at hfc
  · by_cases hfe : f = e
    · subst hfe; rw [Function.update_self] at hfc; exact absurd (Option.some.inj hfc) hcβ.symm
    · rwa [Function.update_of_ne hfe] at hfc
  · by_cases hfe : f = e
    · subst hfe; rw [Function.update_self] at hfc; exact absurd (Option.some.inj hfc) hcβ.symm
    · rw [Function.update_of_ne hfe] at hfc
      exact (flipPath_eq_some_iff_of_ne _ hcα hcβ _ _).mp hfc
  · exact hfc

theorem forLoopRun_color_of_ne_ab {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {α β : ℕ} {f : E} {c : ℕ}
    (hcα : c ≠ α) (hcβ : c ≠ β) :
    ∀ (st : ForLoopState E), (forLoopRun G Δ ch α β st).χ f = some c → st.χ f = some c := by
  intro st
  induction hk : st.Φ'.card using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    intro hfc
    by_cases hne : st.Φ'.Nonempty
    · rw [forLoopRun_nonempty G Δ ch α β hne] at hfc
      have hlt : (forLoopStep G Δ α β st (ch.pickPhi st.Φ' hne)).Φ'.card < k := by
        rw [← hk]; exact forLoopStep_card_lt G Δ α β st (ch.pickPhi_mem st.Φ' hne)
      have hstep := ih _ hlt _ rfl hfc
      exact forLoopStep_color_of_ne_ab hcα hcβ hstep
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rwa [forLoopRun_empty G Δ ch α β hne] at hfc

theorem forLoopStep_steps_eq_card {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ} {Φ₀ : Finset E} {χ_mid : E → Option ℕ}
    {st : ForLoopState E} {e : E} (hinv : ForInv G Δ Φ₀ χ_mid α β st) (he : e ∈ st.Φ')
    (hsteps : st.steps = st.colored.card) :
    (forLoopStep G Δ α β st e).steps = (forLoopStep G Δ α β st e).colored.card := by
  classical
  have hpop : Popular G Δ st.χ α β e := hinv.Phi'_popular e he
  have hnotCol : e ∉ st.colored := Finset.disjoint_left.mp hinv.disjoint he
  unfold forLoopStep
  dsimp only
  simp only [hpop, ↓reduceDIte]
  split_ifs <;> dsimp only <;> rw [Finset.card_insert_of_notMem hnotCol, hsteps]

theorem forLoopRun_steps_eq_card {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {Φ₀ : Finset E} {χ_mid : E → Option ℕ}
    {α β : ℕ} (hbip : G.toSimpleGraph.IsBipartite) (hmatch : G.IsMatching Φ₀)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ) :
    ∀ (st : ForLoopState E), ForInv G Δ Φ₀ χ_mid α β st → st.steps = st.colored.card →
      (forLoopRun G Δ ch α β st).Φ' = ∅ ∧
      ForInv G Δ Φ₀ χ_mid α β (forLoopRun G Δ ch α β st) ∧
      (forLoopRun G Δ ch α β st).steps = (forLoopRun G Δ ch α β st).colored.card := by
  intro st
  induction hk : st.Φ'.card using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    intro hinv hsteps
    by_cases hne : st.Φ'.Nonempty
    · rw [forLoopRun_nonempty G Δ ch α β hne]
      set e := ch.pickPhi st.Φ' hne
      have he : e ∈ st.Φ' := ch.pickPhi_mem st.Φ' hne
      have hlt : (forLoopStep G Δ α β st e).Φ'.card < k := by
        rw [← hk]; exact forLoopStep_card_lt G Δ α β st he
      exact ih _ hlt _ rfl (forLoopStep_preserves_inv hbip hmatch hα hβ hinv he)
        (forLoopStep_steps_eq_card hinv he hsteps)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [forLoopRun_empty G Δ ch α β hne]
      exact ⟨hne, hinv, hsteps⟩

/-- `Φ₀.card ≤ 2 * fRes.steps` for `fRes = forLoopRun G Δ ch α β (initForLoopState stMid)`. -/
theorem forLoopRun_card_le_two_steps {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {Φ₀ : Finset E} {χ_mid : E → Option ℕ}
    {α β : ℕ} (hbip : G.toSimpleGraph.IsBipartite) (hmatch : G.IsMatching Φ₀)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ)
    {st₀ : ForLoopState E} (hinv : ForInv G Δ Φ₀ χ_mid α β st₀)
    (hsteps : st₀.steps = st₀.colored.card) :
    Φ₀.card ≤ 2 * (forLoopRun G Δ ch α β st₀).steps := by
  obtain ⟨hemp, hinv', hst'⟩ := forLoopRun_steps_eq_card hbip hmatch hα hβ st₀ hinv hsteps
  have hprog := hinv'.progress
  rw [hemp, Finset.card_empty, zero_add, ← hst'] at hprog
  exact hprog

/-! ### Full `for` loop execution (`pathUFForRun`) -/

wram_def pathUFForRun (fStep : ℕ) (ufA, V, ebBase, luBase, lvBase, actBase, incBase, kAB, kPhi) {
  for i in 0 .. kPhi {
    a := mem[actBase + i]
    if a == 1 {
      lu := mem[luBase + (kAB + i)]
      lv := mem[lvBase + (kAB + i)]
      r := fStep(ufA, V, ebBase, actBase, incBase, kAB, i, lu, lv)
    }
  }
  return 0
}

/-- Bundled input for `pathUFForRun`: the initial `PathUFForState` and a `BipExtChoices` whose
`pickPhi` selects the first active edge. -/
structure PathUFForRunData (n m : ℕ) where
  S : PathUFForState n m
  ch : BipExtChoices S.G S.Δ

/-- Specification of `pathUFForRun`: executes the complete `for` loop of Algorithm 1, producing the
exact `ForLoopState` of `forLoopRun D.S.G D.S.Δ D.ch D.S.α D.S.β D.S.fSt` and zeroing `act`. -/
def pathUFForLoopSpec {n m : ℕ} : Spec (PathUFForRunData n m) where
  pre := fun D args =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (luBase : ℕ) (lvBase : ℕ) (actBase : ℕ) (incBase : ℕ),
      ⌜args = [ufA, D.S.M.V, ebBase, luBase, lvBase, actBase, incBase, D.S.kAB, D.S.kPhi] ∧
        D.S.Inv ∧
        (∀ hsum : D.S.kAB + D.S.kPhi = D.S.M.K,
          IsFirstActivePickPhi D.S.M D.S.kAB D.S.kPhi hsum D.ch)⌝ *
      pathUF ufA D.S.M.V D.S.ufSt * Assn.list ebBase D.S.eb *
      Assn.list luBase D.S.M.edgeLU * Assn.list lvBase D.S.M.edgeLV *
      Assn.list actBase D.S.act * Assn.list incBase D.S.inc
  post := fun D args v =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (luBase : ℕ) (lvBase : ℕ) (actBase : ℕ) (incBase : ℕ)
      (ufSt' : PathUFState) (eb' : List ℕ),
      ⌜args = [ufA, D.S.M.V, ebBase, luBase, lvBase, actBase, incBase, D.S.kAB, D.S.kPhi] ∧
        v = 0 ∧
        ({ D.S with
           fSt := forLoopRun D.S.G D.S.Δ D.ch D.S.α D.S.β D.S.fSt
           ufSt := ufSt'
           eb := eb'
           act := List.replicate D.S.kPhi 0 } : PathUFForState n m).Inv⌝ *
      pathUF ufA D.S.M.V ufSt' * Assn.list ebBase eb' *
      Assn.list luBase D.S.M.edgeLU * Assn.list lvBase D.S.M.edgeLV *
      Assn.list actBase (List.replicate D.S.kPhi 0) * Assn.list incBase D.S.inc

theorem pathUFForRun_meets {n m : ℕ} {w : ℕ} {p : Program} {f fStep : ℕ} {FStep : ℕ → ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFForRun fStep))
    (hStep : Meets w p fStep (pathUFForStepSpec (n := n) (m := m) |>.withCost fun x _ => FStep x.1.M.V)) :
    Meets w p f (pathUFForLoopSpec (n := n) (m := m) |>.withCost fun D _ =>
      D.S.kPhi * (FStep D.S.M.V + 65) + 35) := by
  sep_enter D with hInv hFirst
  sep_words
  have hsum : D.S.kAB + D.S.kPhi = D.S.M.K := hInv.sum_eq
  have hFst := hFirst hsum
  have hlul : D.S.M.edgeLU.length = D.S.M.K := D.S.M.edgeLU_len
  have hlvl : D.S.M.edgeLV.length = D.S.M.K := D.S.M.edgeLV_len
  sep_for (fun i (s : PathUFState × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[ufA, D.S.M.V, ebBase, luBase, lvBase, actBase, incBase, D.S.kAB, D.S.kPhi,
      i, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2],
     i ≤ D.S.kPhi ∧
       (∀ j < i, s.2.2.1.getD j 0 = 0) ∧
       ∃ fStCur : ForLoopState (Fin m),
         ({ D.S with fSt := fStCur, ufSt := s.1, eb := s.2.1, act := s.2.2.1 } : PathUFForState n m).Inv ∧
         forLoopRun D.S.G D.S.Δ D.ch D.S.α D.S.β fStCur =
           forLoopRun D.S.G D.S.Δ D.ch D.S.α D.S.β D.S.fSt,
     (D.S.kPhi - i) * (FStep D.S.M.V + 50) + 12,
     [pathUF ufA D.S.M.V s.1, Assn.list ebBase s.2.1,
      Assn.list luBase D.S.M.edgeLU, Assn.list lvBase D.S.M.edgeLV,
      Assn.list actBase s.2.2.1, Assn.list incBase D.S.inc]⟩)
    with ⟨ufCur, ebCur, actCur, a_cur, lu_cur, lv_cur, r_cur⟩
  · obtain ⟨fStCur, hFStInv, hFStRun⟩ := hinv_2
    have hactL : actCur.length = D.S.kPhi := hFStInv.act_len
    have ha_eq : actCur[i]'(by wr_omega) = actCur.getD i 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step; sep_step
    · -- `actCur[i] = 1`: run `fStep` on active edge `i`
      have hact1 : actCur.getD i 0 = 1 := by rw [← ha_eq]; exact hcond
      have hK : D.S.kAB + i < D.S.M.K := by omega
      have hlu_eq : D.S.M.edgeLU[D.S.kAB + i]'(by wr_omega) = D.S.M.edgeLU.getD (D.S.kAB + i) 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hlv_eq : D.S.M.edgeLV[D.S.kAB + i]'(by wr_omega) = D.S.M.edgeLV.getD (D.S.kAB + i) 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hactIff := hFStInv.actIff
      dsimp only at hactIff
      have he_in : D.S.M.globE (D.S.kAB + i) hK ∈ fStCur.Φ' := (hactIff i hhi).1.mp hact1
      have hne : fStCur.Φ'.Nonempty := ⟨_, he_in⟩
      have hmin : ∀ j (hj : j < i), D.S.M.globE (D.S.kAB + j) (by omega) ∉ fStCur.Φ' := fun j hj hm => by
        have h1 := (hactIff j (by omega)).1.mpr hm
        have h0 := hinv_1 j hj
        omega
      have hpick : D.ch.pickPhi fStCur.Φ' hne = D.S.M.globE (D.S.kAB + i) hK :=
        hFst fStCur.Φ' hne i hhi he_in hmin
      have hrun_step : forLoopRun D.S.G D.S.Δ D.ch D.S.α D.S.β
          (forLoopStep D.S.G D.S.Δ D.S.α D.S.β fStCur (D.S.M.globE (D.S.kAB + i) hK)) =
          forLoopRun D.S.G D.S.Δ D.ch D.S.α D.S.β D.S.fSt := by
        rw [← hFStRun, forLoopRun_nonempty D.S.G D.S.Δ D.ch D.S.α D.S.β hne, hpick]
      sep_step; sep_step
      subst lu lv
      rw [hlu_eq, hlv_eq]
      sep_step from ({ D.S with fSt := fStCur, ufSt := ufCur, eb := ebCur, act := actCur }, i)
      · intro j hj
        by_cases hji : j = i
        · subst j; exact h_3
        · exact h_2 j (by omega) (hinv_1 j (by omega))
      · exact ⟨_, h_1 hK, hrun_step⟩
    · -- `actCur[i] = 0`: edge `i` is inactive, skip
      have hactIff := hFStInv.actIff
      dsimp only at hactIff
      have hlt2 : actCur.getD i 0 < 2 := (hactIff i hhi).2
      have hact0 : actCur.getD i 0 = 0 := by rw [← ha_eq] at hlt2 ⊢; omega
      sep_run
      · intro j hj
        by_cases hji : j = i
        · subst j; exact hact0
        · exact hinv_1 j (by omega)
      · exact ⟨fStCur, hFStInv, hFStRun⟩
  · obtain ⟨fStCur, hFStInv, hFStRun⟩ := hinv_2
    have hactL : actCur.length = D.S.kPhi := hFStInv.act_len
    have hact0 : actCur = List.replicate D.S.kPhi 0 :=
      List.eq_replicate_iff.mpr ⟨hactL, fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hj]; exact hinv_1 j (by omega)⟩
    have hemp : fStCur.Φ' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have he0 : e ∈ D.S.Φ₀ := hFStInv.forInv.Phi'_sub he
      have hsurj := hFStInv.phiSurj
      have hactIff := hFStInv.actIff
      dsimp only at hsurj hactIff
      obtain ⟨j, hj, rfl⟩ := hsurj e he0
      have h1 := (hactIff j hj).1.mpr he
      have h0 := hinv_1 j hj
      omega
    have hfSt_eq : fStCur = forLoopRun D.S.G D.S.Δ D.ch D.S.α D.S.β D.S.fSt := by
      rw [← hFStRun, forLoopRun_empty D.S.G D.S.Δ D.ch D.S.α D.S.β hemp]
    rw [hact0] at hFStInv ⊢
    rw [hfSt_eq] at hFStInv
    sep_run
  · exact ⟨D.S.fSt, hInv, rfl⟩

theorem pathUFForRun_meetsO {n m : ℕ} {w : ℕ} {p : Program} {f fStep : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFForRun fStep))
    (hStep : MeetsO w p fStep (pathUFForStepSpec (n := n) (m := m)) fun x _ => Nat.log 2 x.1.M.V + 1) :
    MeetsO w p f (pathUFForLoopSpec (n := n) (m := m)) fun D _ =>
      (D.S.kPhi + 1) * (Nat.log 2 D.S.M.V + 1) := by
  obtain ⟨K₁, hK₁⟩ := hStep
  exact MeetsO.of_meets
    (pathUFForRun_meets (FStep := fun V => K₁ * (Nat.log 2 V + 1)) hw hp hK₁)
    ⟨K₁ + 100, fun ⟨D, _⟩ => by
      dsimp only
      have hL : 1 ≤ Nat.log 2 D.S.M.V + 1 := by omega
      have h1 : D.S.kPhi * (Nat.log 2 D.S.M.V + 1) ≤ (D.S.kPhi + 1) * (Nat.log 2 D.S.M.V + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : D.S.kPhi + 1 ≤ (D.S.kPhi + 1) * (Nat.log 2 D.S.M.V + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      nlinarith⟩

/-! ### End-to-end `for`-loop procedure (`pathUFRunForLoop`) and model-cost bound -/

/-- Bundled problem data for a complete end-to-end run of Algorithm 1's `for` loop on `PathUF`
starting from the `while`-loop end state `stMid`. -/
structure PathUFEndToEndData (n m : ℕ) where
  M : PathUFMap n m
  G : EdgeGraph (Fin n) (Fin m)
  Δ : ℕ
  U : Finset (Fin m)
  χ₀ : Fin m → Option ℕ
  α : ℕ
  β : ℕ
  stMid : BipExtState (Fin m)
  ch : BipExtChoices G Δ
  kAB : ℕ
  kPhi : ℕ
  abBits : List ℕ
  outOld : List ℕ

/-- Precondition for `pathUFRunForLoop`: `stMid` satisfies `WhileInv`, `M` indexes the `kAB`
initial `{α, β}` edges followed by the `kPhi` matching edges of `stMid.Φ`, with `M.V ≤ 2 * M.K`
(as guaranteed by `pathUFMapVerts`) and `ch` picking the first active edge. -/
structure PathUFEndToEndData.Valid {n m : ℕ} (D : PathUFEndToEndData n m) : Prop where
  isBip : D.G.toSimpleGraph.IsBipartite
  isMatch : D.G.IsMatching D.stMid.Φ
  whileInv : WhileInv D.G D.Δ D.U D.χ₀ D.α D.β D.stMid
  matchesGraph : D.M.MatchesGraph D.G
  hα : D.α ∈ Finset.Icc 1 D.Δ
  hβ : D.β ∈ Finset.Icc 1 D.Δ
  hαβ : D.α ≠ D.β
  sum_eq : D.kAB + D.kPhi = D.M.K
  v_le_2K : D.M.V ≤ 2 * D.M.K
  abBits_len : D.abBits.length = D.kAB
  outOld_len : D.outOld.length = D.M.K
  abBits_spec : ∀ i (hi : i < D.kAB), D.abBits.getD i 0 < 2 ∧
    D.stMid.χ (D.M.globE i (by omega)) = some (colorOfBit D.α D.β (D.abBits.getD i 0))
  ab_track : ∀ e ∈ D.G.edges, D.stMid.χ e = some D.α ∨ D.stMid.χ e = some D.β →
    ∃ i, ∃ hi : i < D.kAB, D.M.globE i (by omega) = e
  phiMem : ∀ j (hj : j < D.kPhi), D.M.globE (D.kAB + j) (by omega) ∈ D.stMid.Φ
  phiSurj : ∀ e ∈ D.stMid.Φ, ∃ j, ∃ hj : j < D.kPhi, D.M.globE (D.kAB + j) (by omega) = e
  firstActive : ∀ hsum : D.kAB + D.kPhi = D.M.K, IsFirstActivePickPhi D.M D.kAB D.kPhi hsum D.ch

/-- The model's `for`-loop output `forLoopRun D.G D.Δ D.ch D.α D.β (initForLoopState D.stMid)`. -/
noncomputable def PathUFEndToEndData.fRes {n m : ℕ} (D : PathUFEndToEndData n m) :
    ForLoopState (Fin m) :=
  forLoopRun D.G D.Δ D.ch D.α D.β (initForLoopState D.stMid)

/-- The model's `abSetup` cost: `colorCount stMid.χ α + colorCount stMid.χ β`. -/
def PathUFEndToEndData.abSetup {n m : ℕ} (D : PathUFEndToEndData n m) : ℕ :=
  D.G.colorCount D.stMid.χ D.α + D.G.colorCount D.stMid.χ D.β

theorem PathUFEndToEndData.kAB_eq_abSetup {n m : ℕ} {D : PathUFEndToEndData n m} (hV : D.Valid) :
    D.kAB = D.abSetup := by
  obtain ⟨_, _, _, hMG, _, _, hαβ, hsum, _, _, _, hbits, htrack, _, _, _⟩ := hV
  have hdisj : Disjoint (D.G.edges.filter fun e => D.stMid.χ e = some D.α)
      (D.G.edges.filter fun e => D.stMid.χ e = some D.β) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => hαβ (Option.some.inj (h1.symm.trans h2))
  have hunion : (D.G.edges.filter fun e => D.stMid.χ e = some D.α) ∪
      (D.G.edges.filter fun e => D.stMid.χ e = some D.β) =
      (Finset.range D.kAB).attach.image fun x => D.M.globE x.1 (by have := Finset.mem_range.mp x.2; omega) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_range]
    constructor
    · rintro (⟨he, hα⟩ | ⟨he, hβ⟩)
      · obtain ⟨i, hi, rfl⟩ := htrack e he (Or.inl hα)
        exact ⟨i, hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := htrack e he (Or.inr hβ)
        exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have he := (hMG i (by omega)).1
      have hc := (hbits i hi).2
      unfold colorOfBit at hc
      split_ifs at hc
      · exact Or.inl ⟨he, hc⟩
      · exact Or.inr ⟨he, hc⟩
  unfold PathUFEndToEndData.abSetup EdgeGraph.colorCount EdgeGraph.colorClass
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    exact Subtype.ext (D.M.globE_inj _ _ hxy)

theorem PathUFEndToEndData.kPhi_eq_card {n m : ℕ} {D : PathUFEndToEndData n m} (hV : D.Valid) :
    D.kPhi = D.stMid.Φ.card := by
  obtain ⟨_, _, _, _, _, _, _, hsum, _, _, _, _, _, hphiMem, hphiSurj, _⟩ := hV
  have hset : D.stMid.Φ = (Finset.range D.kPhi).attach.image fun x =>
      D.M.globE (D.kAB + x.1) (by have := Finset.mem_range.mp x.2; omega) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    constructor
    · intro he; exact hphiSurj e he
    · rintro ⟨j, hj, rfl⟩; exact hphiMem j hj
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    have := D.M.globE_inj _ _ hxy
    exact Subtype.ext (by omega)

theorem PathUFEndToEndData.V_le_n {n m : ℕ} (D : PathUFEndToEndData n m) : D.M.V ≤ n := by
  have hsub : D.M.actVert.toFinset ⊆ Finset.range n := fun u hu =>
    Finset.mem_range.mpr (D.M.actVert_lt u (List.mem_toFinset.mp hu))
  calc D.M.V = D.M.actVert.length := D.M.actVert_len.symm
    _ = D.M.actVert.toFinset.card := (List.toFinset_card_of_nodup D.M.actVert_nodup).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

wram_def pathUFRunForLoop (fInitActInc fInitAB fForRun fReadout fClear : ℕ)
    (ufA, V, ebBase, luBase, lvBase, bitBase, actBase, incBase, outBase, kAB, kPhi, K, α, β) {
  r := fInitActInc(luBase, lvBase, actBase, incBase, kAB, kPhi)
  r := fInitAB(ufA, V, ebBase, luBase, lvBase, bitBase, kAB)
  r := fForRun(ufA, V, ebBase, luBase, lvBase, actBase, incBase, kAB, kPhi)
  r := fReadout(ufA, V, ebBase, luBase, outBase, K, α, β)
  r := fClear(ufA, V, ebBase, actBase, incBase, K, kPhi)
  return 0
}

/-- End-to-end specification of `pathUFRunForLoop`:
* consumes `Assn.free` internal scratch (`7 * M.V + M.K + kPhi + M.V` cells),
* outputs `out` of length `M.K` with `out[i] = optColorWord (D.fRes.χ (M.globE i hi))` for every
  tracked edge `i < M.K` (where `D.fRes = forLoopRun D.G D.Δ D.ch D.α D.β (initForLoopState D.stMid)`),
* returns ALL internal scratch completely zeroed (`Assn.free`). -/
def pathUFRunForLoopSpec {n m : ℕ} : Spec (PathUFEndToEndData n m) where
  pre := fun D args =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (luBase : ℕ) (lvBase : ℕ) (bitBase : ℕ)
      (actBase : ℕ) (incBase : ℕ) (outBase : ℕ),
      ⌜args = [ufA, D.M.V, ebBase, luBase, lvBase, bitBase, actBase, incBase, outBase,
        D.kAB, D.kPhi, D.M.K, D.α, D.β] ∧ D.Valid⌝ *
      Assn.free ufA (7 * D.M.V) * Assn.free ebBase D.M.K *
      Assn.list luBase D.M.edgeLU * Assn.list lvBase D.M.edgeLV * Assn.list bitBase D.abBits *
      Assn.free actBase D.kPhi * Assn.free incBase D.M.V * Assn.list outBase D.outOld
  post := fun D args v =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (luBase : ℕ) (lvBase : ℕ) (bitBase : ℕ)
      (actBase : ℕ) (incBase : ℕ) (outBase : ℕ) (out : List ℕ),
      ⌜args = [ufA, D.M.V, ebBase, luBase, lvBase, bitBase, actBase, incBase, outBase,
        D.kAB, D.kPhi, D.M.K, D.α, D.β] ∧ v = 0 ∧
        out.length = D.M.K ∧
        (∀ i (hi : i < D.M.K),
          out.getD i 0 = optColorWord (D.fRes.χ (D.M.globE i hi)))⌝ *
      Assn.free ufA (7 * D.M.V) * Assn.free ebBase D.M.K *
      Assn.list luBase D.M.edgeLU * Assn.list lvBase D.M.edgeLV * Assn.list bitBase D.abBits *
      Assn.free actBase D.kPhi * Assn.free incBase D.M.V * Assn.list outBase out

theorem pathUFRunForLoop_meets {n m : ℕ} {w : ℕ} {p : Program}
    {f fInitActInc fInitAB fForRun fReadout fClear : ℕ}
    {F1 F2 F3 F4 F5 : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (pathUFRunForLoop fInitActInc fInitAB fForRun fReadout fClear))
    (h1 : Meets w p fInitActInc (pathUFInitActIncSpec (n := n) (m := m) |>.withCost
      fun x _ => F1 x.1.V x.1.K x.2.2.2.1 x.2.2.2.2))
    (h2 : Meets w p fInitAB (pathUFInitABSpec (n := n) (m := m) |>.withCost
      fun x _ => F2 x.M.V x.M.K x.kAB (x.M.K - x.kAB)))
    (h3 : Meets w p fForRun (pathUFForLoopSpec (n := n) (m := m) |>.withCost
      fun x _ => F3 x.S.M.V x.S.M.K x.S.kAB x.S.kPhi))
    (h4 : Meets w p fReadout (pathUFReadoutSpec (n := n) (m := m) |>.withCost
      fun x _ => F4 x.1.V x.1.K 0 0))
    (h5 : Meets w p fClear (pathUFForClearSpec.withCost
      fun x _ => F5 x.1 x.2.1 0 x.2.2.1)) :
    Meets w p f (pathUFRunForLoopSpec (n := n) (m := m) |>.withCost fun D _ =>
      F1 D.M.V D.M.K D.kAB D.kPhi + F2 D.M.V D.M.K D.kAB D.kPhi +
      F3 D.M.V D.M.K D.kAB D.kPhi + F4 D.M.V D.M.K 0 0 + F5 D.M.V D.M.K 0 D.kPhi + 100) := by
  sep_enter D with hVal
  obtain ⟨hbip, hmatch, hWInv, hMG, hα, hβ, hαβ, hsum, hVle2K, hblen, houtL,
    hbits, htrack, hphiMem, hphiSurj, hFirst⟩ := hVal
  sep_words
  have hFInit : ForInv D.G D.Δ D.stMid.Φ D.stMid.χ D.α D.β (initForLoopState D.stMid) :=
    forInv_init hWInv
  let initAB : PathUFInitABData n m :=
    { M := D.M, G := D.G, Δ := D.Δ, α := D.α, β := D.β,
      χ_mid := D.stMid.χ, kAB := D.kAB, abBits := D.abBits }
  have hInitABVal : initAB.Valid :=
    ⟨hMG, hWInv.isPartial, hα, hβ, hαβ, by dsimp [initAB]; omega, hblen, hbits, htrack⟩
  have hphiMem' : ∀ j < D.kPhi, ∀ hK : D.kAB + j < D.M.K, D.M.globE (D.kAB + j) hK ∈ D.stMid.Φ :=
    fun j hj _ => hphiMem j hj
  sep_step from (D.M, D.G, D.stMid.Φ, D.kAB, D.kPhi) with hincL hincSpec
  sep_step from initAB with hGInit
  -- Bridge `partialABColoring ... kAB kAB` to `D.stMid.χ` on `G.edges` for `PathUFGraphInv`!
  have hGInv0 : PathUFGraphInv D.M D.G D.Δ D.α D.β D.stMid.χ st eb := by
    dsimp only [initAB] at hGInit
    have heq_on : ∀ e ∈ D.G.edges,
        partialABColoring D.M D.α D.β D.stMid.χ D.kAB D.kAB e = D.stMid.χ e :=
      fun e he => partialABColoring_eq_self (by omega) htrack he
    have hmiss_eq : ∀ v, D.G.miss D.Δ (partialABColoring D.M D.α D.β D.stMid.χ D.kAB D.kAB) v =
        D.G.miss D.Δ D.stMid.χ v := by
      intro v; ext c; rw [mem_miss, mem_miss]
      exact ⟨fun ⟨hc, hno⟩ => ⟨hc, fun e heE hve hce => hno e heE hve ((heq_on e heE).trans hce)⟩,
             fun ⟨hc, hno⟩ => ⟨hc, fun e heE hve hce => hno e heE hve ((heq_on e heE).symm.trans hce)⟩⟩
    refine {
      matchesGraph := hGInit.matchesGraph
      isPartial := hWInv.isPartial
      hα := hGInit.hα
      hβ := hGInit.hβ
      hαβ := hGInit.hαβ
      rep_lt := hGInit.rep_lt
      rep_rep := hGInit.rep_rep
      par_lt := hGInit.par_lt
      ep_lt := hGInit.ep_lt
      ms_lt := hGInit.ms_lt
      edgeBase_len := hGInit.edgeBase_len
      edgeBase_lt := hGInit.edgeBase_lt
      ab_tracked := fun e he hab => by
        rw [← heq_on e he] at hab; exact hGInit.ab_tracked e he hab
      edge_decode_zero := fun i hi h0 => by
        have hd := hGInit.edge_decode_zero i hi h0
        rw [heq_on _ (hMG i hi).1] at hd; exact hd
      edge_decode_pos := fun i hi hne => by
        have hd := hGInit.edge_decode_pos i hi hne
        rw [heq_on _ (hMG i hi).1] at hd; exact hd
      comps := fun r hr hrr => by
        rcases hGInit.comps r hr hrr with hcyc | hpath
        · left
          intro x hx hS
          simp only [← hmiss_eq]; exact hcyc x hx hS
        · right
          obtain ⟨he1, he2, P, vs, hMax, hWalk, hHead, hLast, hNd, hMem, hSz1, hSzGt⟩ := hpath
          refine ⟨he1, he2, P, vs, ?_, hWalk, hHead, hLast, hNd, hMem, hSz1, ?_⟩
          · refine ⟨⟨hMax.1.1, ?_⟩, ?_, ?_⟩
            · rcases hMax.1.2 with halt | halt
              · left; exact fun i hi => (heq_on P[i] (hWalk.2 i hi).1).symm.trans (halt i hi)
              · right; exact fun i hi => (heq_on P[i] (hWalk.2 i hi).1).symm.trans (halt i hi)
            · intro hnil; simp only [← hmiss_eq]; exact hMax.2.1 hnil
            · intro hne; simp only [← hmiss_eq]; exact hMax.2.2 hne
          · intro hgt
            simp only [← hmiss_eq]
            exact hSzGt hgt
    }
  -- Build initial `PathUFForState` and prove `Inv`!
  set S0 : PathUFForState n m :=
    { M := D.M, G := D.G, Δ := D.Δ, α := D.α, β := D.β, Φ₀ := D.stMid.Φ, χ_mid := D.stMid.χ,
      kAB := D.kAB, kPhi := D.kPhi, fSt := initForLoopState D.stMid,
      ufSt := st, eb := eb, act := List.replicate D.kPhi 1, inc := inc }
  have hS0Inv : S0.Inv :=
    ⟨hbip, hmatch, hsum, hFInit, hGInv0, by simp [S0], hincL, hphiMem, hphiSurj,
      fun j hj => by
        simp only [S0, List.getD_eq_getElem?_getD, List.getElem?_replicate, hj, ↓reduceIte,
          Option.getD_some, initForLoopState, true_iff]
        exact ⟨hphiMem j hj, by omega⟩,
      fun x hx => by
        dsimp only [S0] at hx ⊢
        exact ⟨fun h0 j hj => (hincSpec x hx).1 h0 j hj (by omega),
          fun b hb => let ⟨hb_lt, hmem⟩ := (hincSpec x hx).2 b hb; ⟨hb_lt, hmem (by omega)⟩⟩⟩
  sep_step from ⟨S0, D.ch⟩ with hFinInv
  have hFinGInv := hFinInv.graphInv
  dsimp only [S0] at hFinGInv
  have hebL : eb'.length = D.M.K := hFinGInv.edgeBase_len
  have hebLt : ∀ i < D.M.K, eb'.getD i 0 < 3 := hFinGInv.edgeBase_lt
  sep_step from (D.M, D.α, D.β, ufSt', eb', D.outOld)
  have hact0L : (List.replicate S0.kPhi 0).length = D.kPhi := by simp [S0]
  have hinc0L : S0.inc.length = D.M.V := hincL
  sep_run
  · dsimp only [initAB, S0]; rw [show D.M.K - D.kAB = D.kPhi by omega]; omega
  · intro i hi
    have hzero_none : ∀ j (hj : j < D.M.K), eb'.getD j 0 = 0 → D.fRes.χ (D.M.globE j hj) = none := by
      intro j hj h0
      cases hval : D.fRes.χ (D.M.globE j hj) with
      | none => rfl
      | some c =>
        exfalso
        by_cases hab : c = D.α ∨ c = D.β
        · have hab' : D.fRes.χ (D.M.globE j hj) = some D.α ∨ D.fRes.χ (D.M.globE j hj) = some D.β := by
            rcases hab with rfl | rfl <;> [exact Or.inl hval; exact Or.inr hval]
          obtain ⟨k, hk, heq⟩ := hFinGInv.ab_tracked _ (hMG j hj).1 hab'
          have hkj : k = j := D.M.globE_inj hk hj heq
          subst k
          have hne := hFinGInv.edge_decode_zero j hj h0
          rcases hab' with h1 | h2 <;> [exact hne.1 h1; exact hne.2 h2]
        · push Not at hab
          have hmid := forLoopRun_color_of_ne_ab hab.1 hab.2 (initForLoopState D.stMid) hval
          dsimp only [initForLoopState] at hmid
          by_cases hjk : j < D.kAB
          · have hc := (hbits j hjk).2
            rw [hmid] at hc
            have hceq := Option.some.inj hc
            unfold colorOfBit at hceq
            split_ifs at hceq <;> [exact hab.1 hceq; exact hab.2 hceq]
          · have hjp : j - D.kAB < D.kPhi := by omega
            have he_in : D.M.globE j hj ∈ D.stMid.Φ := by
              have := hphiMem (j - D.kAB) hjp
              convert this using 2; omega
            have huncol := hFInit.Phi'_uncolored _ he_in
            dsimp only [initForLoopState] at huncol
            rw [huncol] at hmid; simp at hmid
    rw [List.getD_eq_getElem _ _ (by rw [length_pathUFDecodedColors]; exact hi)]
    exact pathUFDecodedColors_eq_chi hFinGInv hzero_none hi

theorem pathUFRunForLoop_meetsO {n m : ℕ} {w : ℕ} {p : Program}
    {f fInitActInc fInitAB fForRun fReadout fClear : ℕ}
    (hp : p.procs[f]? = some (pathUFRunForLoop fInitActInc fInitAB fForRun fReadout fClear))
    (h1 : MeetsO w p fInitActInc (pathUFInitActIncSpec (n := n) (m := m)) fun x _ => x.2.2.2.2 + 1)
    (h2 : MeetsO w p fInitAB (pathUFInitABSpec (n := n) (m := m)) fun D _ =>
      D.M.V + (D.kAB + 1) * (Nat.log 2 D.M.V + 1))
    (h3 : MeetsO w p fForRun (pathUFForLoopSpec (n := n) (m := m)) fun D _ =>
      (D.S.kPhi + 1) * (Nat.log 2 D.S.M.V + 1))
    (h4 : MeetsO w p fReadout (pathUFReadoutSpec (n := n) (m := m)) fun x _ =>
      (x.1.K + 1) * (Nat.log 2 x.1.V + 1))
    (h5 : MeetsO w p fClear pathUFForClearSpec fun x _ => x.1 + x.2.1 + x.2.2.1 + 1) :
    MeetsO w p f (pathUFRunForLoopSpec (n := n) (m := m)) fun D _ =>
      (D.abSetup + D.fRes.steps + 1) * (Nat.log 2 (max n 2) + 1) := by
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  obtain ⟨K3, hK3⟩ := h3
  obtain ⟨K4, hK4⟩ := h4
  obtain ⟨K5, hK5⟩ := h5
  refine MeetsO.of_meets_on
    (P := fun D _ => D.Valid)
    (pathUFRunForLoop_meets
      (F1 := fun _ _ _ kPhi => K1 * (kPhi + 1))
      (F2 := fun V _ kAB _ => K2 * (V + (kAB + 1) * (Nat.log 2 V + 1)))
      (F3 := fun V _ _ kPhi => K3 * ((kPhi + 1) * (Nat.log 2 V + 1)))
      (F4 := fun V K _ _ => K4 * ((K + 1) * (Nat.log 2 V + 1)))
      (F5 := fun V K _ kPhi => K5 * (V + K + kPhi + 1))
      hp hK1 hK2 hK3 hK4 hK5)
    (fun D args => by
      simp only [pathUFRunForLoopSpec]
      refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
        iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
      intro g c hx
      have hValid : D.Valid := by
        rcases hx with ⟨_, _, _, _, _, _, _, h1, _⟩
        rcases h1 with ⟨_, _, _, _, _, _, _, h2, _⟩
        rcases h2 with ⟨_, _, _, _, _, _, _, h3, _⟩
        rcases h3 with ⟨_, _, _, _, _, _, _, h4, _⟩
        rcases h4 with ⟨_, _, _, _, _, _, _, h5, _⟩
        rcases h5 with ⟨_, _, _, _, _, _, _, h6, _⟩
        rcases h6 with ⟨_, _, _, _, _, _, _, h7, _⟩
        rcases h7 with ⟨_, _, _, _, _, _, _, h8, _⟩
        exact h8.1.2
      exact ⟨Heap.empty, g, 0, c, Heap.disjoint_empty_left g, (Heap.empty_union g).symm,
        (zero_add c).symm, ⟨hValid, rfl, rfl⟩, trivial⟩)
    ⟨10 * (K1 + K2 + K3 + K4 + K5 + 100), fun ⟨D, _⟩ hVal => by
      dsimp only
      have hkAB : D.kAB = D.abSetup := D.kAB_eq_abSetup hVal
      have hkPhi : D.kPhi = D.stMid.Φ.card := D.kPhi_eq_card hVal
      have hcard : D.stMid.Φ.card ≤ 2 * D.fRes.steps :=
        forLoopRun_card_le_two_steps hVal.isBip hVal.isMatch hVal.hα hVal.hβ
          (forInv_init hVal.whileInv) (by simp [initForLoopState])
      have hsum : D.kAB + D.kPhi = D.M.K := hVal.sum_eq
      have hV2K : D.M.V ≤ 2 * D.M.K := hVal.v_le_2K
      have hVn : D.M.V ≤ max n 2 := le_trans D.V_le_n (le_max_left n 2)
      have hlog : Nat.log 2 D.M.V ≤ Nat.log 2 (max n 2) := Nat.log_mono_right hVn
      have hK_le : D.M.K ≤ D.abSetup + 2 * D.fRes.steps := by omega
      have hV_le : D.M.V ≤ 2 * D.abSetup + 4 * D.fRes.steps := by omega
      have hL1 : Nat.log 2 D.M.V + 1 ≤ Nat.log 2 (max n 2) + 1 := by omega
      have hLpos : 1 ≤ Nat.log 2 (max n 2) + 1 := by omega
      set B := (D.abSetup + D.fRes.steps + 1) * (Nat.log 2 (max n 2) + 1)
      have hbase : D.abSetup + D.fRes.steps + 1 ≤ B := Nat.le_mul_of_pos_right _ hLpos
      have h1_le : D.kPhi + 1 ≤ 2 * B := by omega
      have h2a : (D.kAB + 1) * (Nat.log 2 D.M.V + 1) ≤ B :=
        Nat.mul_le_mul (by omega) hL1
      have h2_le : D.M.V + (D.kAB + 1) * (Nat.log 2 D.M.V + 1) ≤ 5 * B := by omega
      have h3_le : (D.kPhi + 1) * (Nat.log 2 D.M.V + 1) ≤ 2 * B := by
        calc (D.kPhi + 1) * (Nat.log 2 D.M.V + 1)
            ≤ (2 * (D.abSetup + D.fRes.steps + 1)) * (Nat.log 2 (max n 2) + 1) :=
              Nat.mul_le_mul (by omega) hL1
          _ = 2 * B := by ring
      have h4_le : (D.M.K + 1) * (Nat.log 2 D.M.V + 1) ≤ 2 * B := by
        calc (D.M.K + 1) * (Nat.log 2 D.M.V + 1)
            ≤ (2 * (D.abSetup + D.fRes.steps + 1)) * (Nat.log 2 (max n 2) + 1) :=
              Nat.mul_le_mul (by omega) hL1
          _ = 2 * B := by ring
      have h5_le : D.M.V + D.M.K + D.kPhi + 1 ≤ 8 * B := by omega
      have hB1 : 1 ≤ B := by omega
      nlinarith⟩

/-! ### Module bundle (`pathUFForMod`) -/

/-- Non-recursive module bundling all graph-level `PathUF` procedures (callers precede callees,
calling `pathUFCoreMod`). -/
def pathUFForMod : Module String :=
  ⟨[("pathUFRunForLoop", fun idx =>
      pathUFRunForLoop (idx "pathUFInitActInc") (idx "pathUFInitAB") (idx "pathUFForRun")
        (idx "pathUFReadout") (idx "pathUFForClear")),
    ("pathUFForRun", fun idx => pathUFForRun (idx "pathUFForStep")),
    ("pathUFForStep", fun idx =>
      pathUFForStep (idx "pathUFIsMiss") (idx "pathUFOtherEnd")
        (idx "pathUFFlip") (idx "pathUFAddTrackedEdge")),
    ("pathUFInitAB", fun idx => pathUFInitAB (idx "pathUFInit") (idx "pathUFAddTrackedEdge")),
    ("pathUFReadout", fun idx => pathUFReadout (idx "pathUFFindParity")),
    ("pathUFAddTrackedEdge", fun idx =>
      pathUFAddTrackedEdge (idx "pathUFFindParity") (idx "pathUFMerge")),
    ("pathUFForClear", fun idx => pathUFForClear (idx "pathUFClear")),
    ("pathUFInitActInc", fun _ => pathUFInitActInc),
    ("pathUFMapVerts", fun idx => pathUFMapVerts (idx "pathUFMapOneVert")),
    ("pathUFMapOneVert", fun _ => pathUFMapOneVert),
    ("pathUFUnmapVerts", fun _ => pathUFUnmapVerts)]⟩

theorem pathUFForMod_noRand : pathUFForMod.NoRand := by
  unfold pathUFForMod; wram_no_rand

/-- Every procedure of `pathUFForMod` meets its `O`-specification whenever both `pathUFForMod`
and `pathUFCoreMod` are placed in `p`. In particular, `pathUFRunForLoop` executes Algorithm 1's
`for` loop in `O((abSetup + fRes.steps + 1) * (Nat.log 2 (max n 2) + 1))` WordRAM steps. -/
theorem pathUFForMod_meetsO {n m : ℕ} {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 6 < 2 ^ w)
    (hpF : pathUFForMod.Placed p idx) (hpC : pathUFCoreMod.Placed p idx) :
    MeetsO w p (idx "pathUFAddTrackedEdge") pathUFAddTrackedEdgeSpec (fun x _ => Nat.log 2 x.1 + 1) ∧
    MeetsO w p (idx "pathUFInitAB") (pathUFInitABSpec (n := n) (m := m))
      (fun D _ => D.M.V + (D.kAB + 1) * (Nat.log 2 D.M.V + 1)) ∧
    MeetsO w p (idx "pathUFForStep") (pathUFForStepSpec (n := n) (m := m))
      (fun x _ => Nat.log 2 x.1.M.V + 1) ∧
    MeetsO w p (idx "pathUFReadout") (pathUFReadoutSpec (n := n) (m := m))
      (fun x _ => (x.1.K + 1) * (Nat.log 2 x.1.V + 1)) ∧
    MeetsO w p (idx "pathUFForRun") (pathUFForLoopSpec (n := n) (m := m))
      (fun D _ => (D.S.kPhi + 1) * (Nat.log 2 D.S.M.V + 1)) ∧
    MeetsO w p (idx "pathUFRunForLoop") (pathUFRunForLoopSpec (n := n) (m := m))
      (fun D _ => (D.abSetup + D.fRes.steps + 1) * (Nat.log 2 (max n 2) + 1)) ∧
    MeetsO w p (idx "pathUFForClear") pathUFForClearSpec
      (fun x _ => x.1 + x.2.1 + x.2.2.1 + 1) ∧
    MeetsO w p (idx "pathUFInitActInc") (pathUFInitActIncSpec (n := n) (m := m))
      (fun x _ => x.2.2.2.2 + 1) ∧
    MeetsO w p (idx "pathUFMapOneVert") pathUFMapOneVertSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "pathUFMapVerts") pathUFMapVertsSpec (fun x _ => x.2.1 + 1) ∧
    MeetsO w p (idx "pathUFUnmapVerts") pathUFUnmapVertsSpec
      (fun x _ => x.2.1 + x.2.2.1 + 1) := by
  have hw2 : 2 < 2 ^ w := by wr_omega
  obtain ⟨hInit, hClear, _, hPar, _, hFlip, hOther, hMiss, _, hMerge⟩ := pathUFCoreMod_meetsO hw hpC
  have hAdd := pathUFAddTrackedEdge_meetsO hw2
    (hpF.get (n := "pathUFAddTrackedEdge")
      (b := fun idx => pathUFAddTrackedEdge (idx "pathUFFindParity") (idx "pathUFMerge"))
      (by simp [pathUFForMod])) hPar hMerge
  have hInitAB := pathUFInitAB_meetsO (n := n) (m := m) hw2
    (hpF.get (n := "pathUFInitAB")
      (b := fun idx => pathUFInitAB (idx "pathUFInit") (idx "pathUFAddTrackedEdge"))
      (by simp [pathUFForMod])) hInit hAdd
  have hStep := pathUFForStep_meetsO (n := n) (m := m) hw2
    (hpF.get (n := "pathUFForStep")
      (b := fun idx => pathUFForStep (idx "pathUFIsMiss") (idx "pathUFOtherEnd")
        (idx "pathUFFlip") (idx "pathUFAddTrackedEdge"))
      (by simp [pathUFForMod])) hMiss hOther hFlip hAdd
  have hRead := pathUFReadout_meetsO (n := n) (m := m) hw2
    (hpF.get (n := "pathUFReadout")
      (b := fun idx => pathUFReadout (idx "pathUFFindParity"))
      (by simp [pathUFForMod])) hPar
  have hForRun := pathUFForRun_meetsO (n := n) (m := m) hw2
    (hpF.get (n := "pathUFForRun")
      (b := fun idx => pathUFForRun (idx "pathUFForStep"))
      (by simp [pathUFForMod])) hStep
  have hForClear := pathUFForClear_meetsO hw2
    (hpF.get (n := "pathUFForClear")
      (b := fun idx => pathUFForClear (idx "pathUFClear"))
      (by simp [pathUFForMod])) hClear
  have hInitActInc := pathUFInitActInc_meetsO (n := n) (m := m) hw2
    (hpF.get (n := "pathUFInitActInc") (b := fun _ => pathUFInitActInc) (by simp [pathUFForMod]))
  have hRunForLoop := pathUFRunForLoop_meetsO (n := n) (m := m)
    (hpF.get (n := "pathUFRunForLoop")
      (b := fun idx => pathUFRunForLoop (idx "pathUFInitActInc") (idx "pathUFInitAB")
        (idx "pathUFForRun") (idx "pathUFReadout") (idx "pathUFForClear"))
      (by simp [pathUFForMod])) hInitActInc hInitAB hForRun hRead hForClear
  have hMapOne := pathUFMapOneVert_meetsO (w := w)
    (hpF.get (n := "pathUFMapOneVert") (b := fun _ => pathUFMapOneVert) (by simp [pathUFForMod]))
  have hMapVerts := pathUFMapVerts_meetsO hw2
    (hpF.get (n := "pathUFMapVerts")
      (b := fun idx => pathUFMapVerts (idx "pathUFMapOneVert"))
      (by simp [pathUFForMod])) hMapOne
  have hUnmap := pathUFUnmapVerts_meetsO hw2
    (hpF.get (n := "pathUFUnmapVerts") (b := fun _ => pathUFUnmapVerts) (by simp [pathUFForMod]))
  exact ⟨hAdd, hInitAB, hStep, hRead, hForRun, hRunForLoop, hForClear, hInitActInc,
    hMapOne, hMapVerts, hUnmap⟩

end Sec3

end Vizing
