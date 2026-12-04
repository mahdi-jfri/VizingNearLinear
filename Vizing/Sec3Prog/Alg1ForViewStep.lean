module

public import Vizing.Sec3Prog.Alg1ForViewSetup

/-!
# View-based Algorithm 1 `for` loop: single step (`Alg1ForViewStep`)

Implements the single-step `for`-loop advancement on a copy's `bipView` and `PathUF` state:

* Pure helpers for `firstActiveFrom` and `ForViewLiveInv` transitions.
* `alg1ForViewStep`: scans `act[forIdx .. kPhi - 1]` for the next active edge `i`, executes one
  `pathUFForStep` on `i` (matching one model step of `forLoopStep`), and returns `i < kPhi` (or
  `kPhi` when `Φ' = ∅`, certifying `L.fSt = forLoopRun G Δ ch α β (initForLoopState stMid)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Pure helpers for `firstActiveFrom` and `ForViewLiveInv` transitions -/

/-- Smallest index `t` with `i ≤ t ≤ kPhi` such that `t = kPhi ∨ act.getD t 0 = 1`. -/
def firstActiveFrom (act : List ℕ) (kPhi i : ℕ) : ℕ :=
  if _ : i < kPhi then
    if act.getD i 0 = 1 then i else firstActiveFrom act kPhi (i + 1)
  else kPhi
termination_by kPhi - i

theorem firstActiveFrom_ge (act : List ℕ) (kPhi i : ℕ) (hi : i ≤ kPhi) :
    i ≤ firstActiveFrom act kPhi i := by
  unfold firstActiveFrom
  split_ifs with h1 h2
  · exact le_rfl
  · have := firstActiveFrom_ge act kPhi (i + 1) (by omega)
    omega
  · omega
termination_by kPhi - i

theorem firstActiveFrom_le (act : List ℕ) (kPhi i : ℕ) :
    firstActiveFrom act kPhi i ≤ kPhi := by
  unfold firstActiveFrom
  split_ifs with h1 h2
  · omega
  · exact firstActiveFrom_le act kPhi (i + 1)
  · exact le_rfl
termination_by kPhi - i

theorem firstActiveFrom_eq_self_of_one {act : List ℕ} {kPhi i : ℕ}
    (hi : i < kPhi) (h1 : act.getD i 0 = 1) :
    firstActiveFrom act kPhi i = i := by
  unfold firstActiveFrom; simp only [hi, ↓reduceDIte, h1, ↓reduceIte]

theorem firstActiveFrom_step_of_ne {act : List ℕ} {kPhi i : ℕ}
    (hi : i < kPhi) (h0 : act.getD i 0 ≠ 1) :
    firstActiveFrom act kPhi i = firstActiveFrom act kPhi (i + 1) := by
  conv_lhs => unfold firstActiveFrom
  simp only [hi, ↓reduceDIte, h0, ↓reduceIte]

theorem firstActiveFrom_eq_kPhi {act : List ℕ} {kPhi i : ℕ}
    (hi : ¬ i < kPhi) :
    firstActiveFrom act kPhi i = kPhi := by
  unfold firstActiveFrom; simp [hi]

theorem firstActiveFrom_active {act : List ℕ} {kPhi i : ℕ}
    (hres : firstActiveFrom act kPhi i < kPhi) :
    act.getD (firstActiveFrom act kPhi i) 0 = 1 := by
  unfold firstActiveFrom at hres ⊢
  split_ifs at hres ⊢ with h1 h2
  · exact h2
  · exact firstActiveFrom_active hres
  · omega
termination_by kPhi - i

theorem firstActiveFrom_prefix_zero {act : List ℕ} {kPhi i j : ℕ}
    (hact : ∀ t < kPhi, act.getD t 0 < 2)
    (hj1 : i ≤ j) (hj2 : j < firstActiveFrom act kPhi i) :
    act.getD j 0 = 0 := by
  unfold firstActiveFrom at hj2
  split_ifs at hj2 with h1 h2
  · omega
  · by_cases hij : i = j
    · subst hij; have := hact i h1; omega
    · exact firstActiveFrom_prefix_zero hact (by omega) hj2
  · omega
termination_by kPhi - i

theorem forLoopStep_steps_succ {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ} {st : ForLoopState E} {e : E}
    (hpop : Popular G Δ st.χ α β e) :
    (forLoopStep G Δ α β st e).steps = st.steps + 1 := by
  classical
  unfold forLoopStep
  simp only [hpop, ↓reduceDIte]
  split_ifs <;> rfl

theorem ForViewLiveInv.eb_zero_none_after_step {n m Δ α β : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {Φ₀ : Finset (Fin m)} {χ_mid : Fin m → Option ℕ}
    {L : ForViewLiveState G Δ α β} (hInv : ForViewLiveInv G Δ α β Φ₀ χ_mid L)
    {i : ℕ} (hK : L.kAB + i < L.M.K) {ufSt' : PathUFState} {eb' : List ℕ}
    (hG' : PathUFGraphInv L.M G Δ α β
      (forLoopStep G Δ α β L.fSt (L.M.globE (L.kAB + i) hK)).χ ufSt' eb') :
    ∀ t (ht : t < L.M.K), eb'.getD t 0 = 0 →
      (forLoopStep G Δ α β L.fSt (L.M.globE (L.kAB + i) hK)).χ (L.M.globE t ht) = none := by
  intro t ht h0
  cases hval : (forLoopStep G Δ α β L.fSt (L.M.globE (L.kAB + i) hK)).χ (L.M.globE t ht) with
  | none => rfl
  | some c =>
    exfalso
    by_cases hab : c = α ∨ c = β
    · have hne := hG'.edge_decode_zero t ht h0
      rcases hab with rfl | rfl
      · exact hne.1 hval
      · exact hne.2 hval
    · push Not at hab
      have hprev := forLoopStep_color_of_ne_ab hab.1 hab.2 hval
      by_cases h0_old : L.eb.getD t 0 = 0
      · have := hInv.eb_zero_none t ht h0_old
        rw [this] at hprev; simp at hprev
      · have hdec := (hInv.pufInv.graphInv.edge_decode_pos t ht h0_old).2
        dsimp only [ForViewLiveState.toForState] at hdec
        rw [hdec] at hprev
        have hc : c = colorOfBit α β (xorBit (L.eb.getD t 0 - 1) (L.ufSt.par (L.M.edgeLU.getD t 0))) :=
          Option.some.inj hprev.symm
        unfold colorOfBit at hc
        split_ifs at hc <;> [exact hab.1 hc; exact hab.2 hc]

theorem ForViewLiveInv.untracked_eq_after_step {n m Δ α β : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {Φ₀ : Finset (Fin m)} {χ_mid : Fin m → Option ℕ}
    {L : ForViewLiveState G Δ α β} (hInv : ForViewLiveInv G Δ α β Φ₀ χ_mid L)
    {e : Fin m} (he : e ∈ L.fSt.Φ') :
    ∀ f : Fin m, (∀ t (ht : t < L.M.K), L.M.globE t ht ≠ f) →
      (forLoopStep G Δ α β L.fSt e).χ f = χ_mid f := by
  intro f hnot
  have hnot_ab_phi : ¬ (χ_mid f = some α ∨ χ_mid f = some β ∨ f ∈ Φ₀) := fun h => by
    obtain ⟨t, ht, hte⟩ := hInv.ab_or_phi_tracked f h
    exact hnot t ht hte
  push Not at hnot_ab_phi
  have hf_not_Phi : f ∉ L.fSt.Φ' := fun hm => hnot_ab_phi.2.2 (hInv.pufInv.forInv.Phi'_sub hm)
  have hf_eq : L.fSt.χ f = χ_mid f := hInv.untracked_eq f hnot
  have hf_not_ab : L.fSt.χ f ≠ some α ∧ L.fSt.χ f ≠ some β := by
    rw [hf_eq]; exact ⟨hnot_ab_phi.1, hnot_ab_phi.2.1⟩
  exact (forLoopStep_untracked_eq (G := G) (Δ := Δ) (α := α) (β := β) he hf_not_Phi hf_not_ab).1.trans hf_eq

theorem ForViewLiveInv.agree_with_model_after_step {n m Δ α β : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {Φ₀ : Finset (Fin m)} {χ_mid : Fin m → Option ℕ}
    {L : ForViewLiveState G Δ α β} (hInv : ForViewLiveInv G Δ α β Φ₀ χ_mid L)
    {i : ℕ} (hi : i < L.kPhi) (hK : L.kAB + i < L.M.K)
    (h1 : L.act.getD i 0 = 1) (hpre : ∀ j < i, L.act.getD j 0 = 0) :
    ∀ ch₀ : BipExtChoices G Δ,
      let ch := withFirstActivePickPhi ch₀ L.M L.kAB L.kPhi hInv.pufInv.sum_eq
      forLoopRun G Δ ch α β (forLoopStep G Δ α β L.fSt (L.M.globE (L.kAB + i) hK)) =
        forLoopRun G Δ ch α β (initForLoopState ⟨χ_mid, Φ₀, ∅, α, β⟩) := by
  intro ch₀ ch
  have he_in : L.M.globE (L.kAB + i) hK ∈ L.fSt.Φ' := (hInv.pufInv.actIff i hi).1.mp h1
  have hne : L.fSt.Φ'.Nonempty := ⟨_, he_in⟩
  have hmin : ∀ j (hj : j < i), L.M.globE (L.kAB + j) (by have := hInv.pufInv.sum_eq; omega) ∉ L.fSt.Φ' := by
    intro j hj hm
    have hact1 := (hInv.pufInv.actIff j (by dsimp [ForViewLiveState.toForState]; omega)).1.mpr hm
    dsimp only [ForViewLiveState.toForState] at hact1
    have hact0 := hpre j hj
    omega
  have hpick : ch.pickPhi L.fSt.Φ' hne = L.M.globE (L.kAB + i) hK :=
    withFirstActivePickPhi_isFirstActive ch₀ L.M L.kAB L.kPhi hInv.pufInv.sum_eq
      L.fSt.Φ' hne i hi he_in hmin
  have hrun := forLoopRun_nonempty G Δ ch α β hne
  rw [hpick] at hrun
  exact hrun.symm.trans (hInv.agree_with_model ch₀)

theorem ForViewLiveInv.Phi'_empty_of_all_inactive {n m Δ α β : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {Φ₀ : Finset (Fin m)} {χ_mid : Fin m → Option ℕ}
    {L : ForViewLiveState G Δ α β} (hInv : ForViewLiveInv G Δ α β Φ₀ χ_mid L)
    (hall : ∀ j < L.kPhi, L.act.getD j 0 = 0) :
    L.fSt.Φ' = ∅ := by
  ext e
  simp only [Finset.notMem_empty, iff_false]
  intro hm
  have heΦ : e ∈ Φ₀ := hInv.pufInv.forInv.Phi'_sub hm
  obtain ⟨j, hj, rfl⟩ := hInv.pufInv.phiSurj e heΦ
  have hact1 := (hInv.pufInv.actIff j hj).1.mpr hm
  dsimp only [ForViewLiveState.toForState] at hact1
  have hact0 := hall j hj
  omega

/-! ### Frame helpers for `alg1ForViewLiveMem` -/

/-- Non-step frame of `alg1ForViewLiveMem`: everything untouched by `alg1ForViewStep`. -/
private def forViewStepRest (vNodeBase forScr n m : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {Δ α β : ℕ} (L : ForViewLiveState G Δ α β) : Assn :=
  Assn.list vNodeBase L.vNode *
  alg1PrepABMem forScr m L.kAB L.M.edgeId L.abBits *
  alg1PrepEndsMem forScr m L.eu L.ev *
  Assn.list (forScr + (4 * m + 2)) L.actBuf *
  Assn.free (forScr + (4 * m + 2) + L.actBuf.length) (2 * m - L.actBuf.length) *
  Assn.free (forScr + (6 * m + 2) + L.M.edgeLU.length) (m - L.M.edgeLU.length) *
  Assn.free (forScr + (7 * m + 2) + L.M.edgeLV.length) (m - L.M.edgeLV.length) *
  Assn.free (forScr + (8 * m + 2) + 7 * L.M.V) (14 * m - 7 * L.M.V) *
  Assn.free (forScr + (22 * m + 2) + L.M.K) (m - L.M.K) *
  Assn.free (forScr + (23 * m + 2) + L.kPhi) (m - L.kPhi) *
  Assn.free (forScr + (24 * m + 2) + L.M.V) (2 * m - L.M.V) *
  Assn.list (forScr + (26 * m + 2)) L.out *
  Assn.free (forScr + (26 * m + 2) + L.M.K) (m - L.M.K) *
  Assn.free (forScr + (27 * m + 2)) 2

private theorem alg1ForViewLiveMem_split_step (vNodeBase forScr n m : ℕ)
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} (L : ForViewLiveState G Δ α β) :
    alg1ForViewLiveMem vNodeBase forScr n m L =
      forViewStepRest vNodeBase forScr n m L *
      (forScr ↦ L.M.V) *
      Assn.list (forScr + (6 * m + 2)) L.M.edgeLU *
      Assn.list (forScr + (7 * m + 2)) L.M.edgeLV *
      pathUF (forScr + (8 * m + 2)) L.M.V L.ufSt *
      Assn.list (forScr + (22 * m + 2)) L.eb *
      Assn.list (forScr + (23 * m + 2)) L.act *
      Assn.list (forScr + (24 * m + 2)) L.inc := by
  unfold alg1ForViewLiveMem forViewStepRest alg1ForPrepMem alg1PrepMapMem
  ac_rfl

/-! ### 1. `alg1ForViewStep`: advance one model step of the `for` loop -/

/-- Advance one model step of a copy's `for` loop: scan `act[forIdx .. kPhi - 1]` for the first
active edge `i`, execute `pathUFForStep` on `i`, and return `i` (`< kPhi`), or return `kPhi` when
no active edge remains (`Φ' = ∅`). -/
wram_def alg1ForViewStep (fForStep : ℕ) (m, forScr, kAB, kPhi, forIdx) {
  V := mem[forScr]
  luBase := forScr + (6 * m + 2)
  lvBase := forScr + (7 * m + 2)
  ufA := forScr + (8 * m + 2)
  ebBase := forScr + (22 * m + 2)
  actBase := forScr + (23 * m + 2)
  incBase := forScr + (24 * m + 2)
  i := forIdx
  go := 1
  while go == 1 {
    if i < kPhi {
      a := mem[actBase + i]
      if a == 1 {
        go := 0
      } else {
        i := i + 1
      }
    } else {
      go := 0
    }
  }
  if i < kPhi {
    lu := mem[luBase + (kAB + i)]
    lv := mem[lvBase + (kAB + i)]
    r := fForStep(ufA, V, ebBase, actBase, incBase, kAB, i, lu, lv)
  }
  return i
}

/-- Input data for `alg1ForViewStep`. -/
structure Alg1ForViewStepData where
  n : ℕ
  m : ℕ
  Δ : ℕ
  α : ℕ
  β : ℕ
  G : EdgeGraph (Fin n) (Fin m)
  Φ₀ : Finset (Fin m)
  χ_mid : Fin m → Option ℕ
  vNodeBase : ℕ
  L : ForViewLiveState G Δ α β

/-- Specification of `alg1ForViewStep`: returns `res = firstActiveFrom D.L.act D.L.kPhi D.L.forIdx`,
either executing one `forLoopStep` (if `res < D.L.kPhi`) or certifying `L'.fSt.Φ' = ∅` (if
`res = D.L.kPhi`). -/
def alg1ForViewStepSpec : Spec Alg1ForViewStepData where
  pre D args := ⨆ (forScr : ℕ),
    ⌜args = [D.m, forScr, D.L.kAB, D.L.kPhi, D.L.forIdx] ∧
      ForViewLiveInv D.G D.Δ D.α D.β D.Φ₀ D.χ_mid D.L⌝ *
    alg1ForViewLiveMem D.vNodeBase forScr D.n D.m D.L
  post D args res := ⨆ (forScr : ℕ) (L' : ForViewLiveState D.G D.Δ D.α D.β),
    ⌜args = [D.m, forScr, D.L.kAB, D.L.kPhi, D.L.forIdx] ∧
      res = firstActiveFrom D.L.act D.L.kPhi D.L.forIdx ∧
      L'.M = D.L.M ∧ L'.kAB = D.L.kAB ∧ L'.kPhi = D.L.kPhi ∧
      ForViewLiveInv D.G D.Δ D.α D.β D.Φ₀ D.χ_mid L' ∧
      (res < D.L.kPhi →
        L'.forIdx = res + 1 ∧ L'.fSt.steps = D.L.fSt.steps + 1 ∧
        ∀ hK : D.L.kAB + res < D.L.M.K,
          L'.fSt = forLoopStep D.G D.Δ D.α D.β D.L.fSt (D.L.M.globE (D.L.kAB + res) hK)) ∧
      (res = D.L.kPhi → L'.forIdx = D.L.kPhi ∧ L'.fSt = D.L.fSt ∧ L'.fSt.Φ' = ∅)⌝ *
    alg1ForViewLiveMem D.vNodeBase forScr D.n D.m L'

theorem alg1ForViewStep_meets {w : ℕ} {p : Program} {f fForStep KStep : ℕ}
    (hw : 26 < 2 ^ w)
    (hp : p.procs[f]? = some (alg1ForViewStep fForStep))
    (hStep : ∀ n m : ℕ, Meets w p fForStep (pathUFForStepSpec (n := n) (m := m) |>.withCost
      fun x _ => KStep * (Nat.log 2 x.1.M.V + 1))) :
    Meets w p f (alg1ForViewStepSpec.withCost fun D _ =>
      40 * (firstActiveFrom D.L.act D.L.kPhi D.L.forIdx - D.L.forIdx) +
      KStep * (Nat.log 2 (max D.n 2) + 1) + 220) := by
  sep_enter D with hInv
  have hStep' := hStep D.n D.m
  have hsum : D.L.kAB + D.L.kPhi = D.L.M.K := hInv.pufInv.sum_eq
  have hKle : D.L.M.K ≤ D.m := hInv.K_le
  have hVleN : D.L.M.V ≤ D.n := hInv.vNodeInv.v_le_n
  have hactL : D.L.act.length = D.L.kPhi := hInv.pufInv.act_len
  have hactLt : ∀ t < D.L.kPhi, D.L.act.getD t 0 < 2 := fun t ht => (hInv.pufInv.actIff t ht).2
  have hluL : D.L.M.edgeLU.length = D.L.M.K := D.L.M.edgeLU_len
  have hlvL : D.L.M.edgeLV.length = D.L.M.K := D.L.M.edgeLV_len
  -- Extract word-size bound `forScr + (27 * D.m + 4) ≤ 2 ^ w` from the guard cells at `27 * m + 2`.
  have hguard : Assn.free (forScr + (27 * D.m + 2)) 2 =
      Assn.list (forScr + (27 * D.m + 2)) [0, 0] := rfl
  sep_apply (alg1ForViewLiveMem_split_step D.vNodeBase forScr D.n D.m D.L).le
  have hrest_guard :
      forViewStepRest D.vNodeBase forScr D.n D.m D.L =
      (Assn.list D.vNodeBase D.L.vNode *
       alg1PrepABMem forScr D.m D.L.kAB D.L.M.edgeId D.L.abBits *
       alg1PrepEndsMem forScr D.m D.L.eu D.L.ev *
       Assn.list (forScr + (4 * D.m + 2)) D.L.actBuf *
       Assn.free (forScr + (4 * D.m + 2) + D.L.actBuf.length) (2 * D.m - D.L.actBuf.length) *
       Assn.free (forScr + (6 * D.m + 2) + D.L.M.edgeLU.length) (D.m - D.L.M.edgeLU.length) *
       Assn.free (forScr + (7 * D.m + 2) + D.L.M.edgeLV.length) (D.m - D.L.M.edgeLV.length) *
       Assn.free (forScr + (8 * D.m + 2) + 7 * D.L.M.V) (14 * D.m - 7 * D.L.M.V) *
       Assn.free (forScr + (22 * D.m + 2) + D.L.M.K) (D.m - D.L.M.K) *
       Assn.free (forScr + (23 * D.m + 2) + D.L.kPhi) (D.m - D.L.kPhi) *
       Assn.free (forScr + (24 * D.m + 2) + D.L.M.V) (2 * D.m - D.L.M.V) *
       Assn.list (forScr + (26 * D.m + 2)) D.L.out *
       Assn.free (forScr + (26 * D.m + 2) + D.L.M.K) (D.m - D.L.M.K)) *
      Assn.list (forScr + (27 * D.m + 2)) [0, 0] := by
    unfold forViewStepRest; rw [hguard]
  sep_apply hrest_guard.le
  sep_words
  have hguard_w : forScr + (27 * D.m + 2) + 2 ≤ 2 ^ w := by
    have hne : ([0, 0] : List ℕ) ≠ [] := by simp
    have := ‹([0, 0] : List ℕ) ≠ [] → forScr + (27 * D.m + 2) + ([0, 0] : List ℕ).length ≤ 2 ^ w› hne
    simpa using this
  sep_apply hrest_guard.symm.le
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hV hluBase hlvBase hufA hebBase hactBase hincBase hi
  set target := firstActiveFrom D.L.act D.L.kPhi D.L.forIdx
  have htar_ge : D.L.forIdx ≤ target := firstActiveFrom_ge D.L.act D.L.kPhi D.L.forIdx hInv.forIdx_le
  have htar_le : target ≤ D.L.kPhi := firstActiveFrom_le D.L.act D.L.kPhi D.L.forIdx
  -- Scan `i` forward until `i = target` (`go = 0`).
  sep_while (fun (t : ℕ × ℕ × ℕ) =>
    (⟨[D.m, forScr, D.L.kAB, D.L.kPhi, D.L.forIdx, D.L.M.V,
       forScr + (6 * D.m + 2), forScr + (7 * D.m + 2), forScr + (8 * D.m + 2),
       forScr + (22 * D.m + 2), forScr + (23 * D.m + 2), forScr + (24 * D.m + 2),
       t.1, t.2.1, t.2.2, 0, 0, 0],
      D.L.forIdx ≤ t.1 ∧ t.1 ≤ target ∧ (t.2.1 = 0 → t.1 = target) ∧ (t.2.1 = 0 ∨ t.2.1 = 1),
      40 * (target - t.1) + 25 * t.2.1 + KStep * (Nat.log 2 (max D.n 2) + 1) + 90,
      [forViewStepRest D.vNodeBase forScr D.n D.m D.L, (forScr ↦ D.L.M.V),
       Assn.list (forScr + (6 * D.m + 2)) D.L.M.edgeLU,
       Assn.list (forScr + (7 * D.m + 2)) D.L.M.edgeLV,
       pathUF (forScr + (8 * D.m + 2)) D.L.M.V D.L.ufSt,
       Assn.list (forScr + (22 * D.m + 2)) D.L.eb,
       Assn.list (forScr + (23 * D.m + 2)) D.L.act,
       Assn.list (forScr + (24 * D.m + 2)) D.L.inc]⟩ : SInv))
    (fun t => (target - t.1) + t.2.1) from (D.L.forIdx, 1, 0) with ⟨ic, gc, ac⟩
  · -- Loop body (`gc = 1`)
    sep_step
    · -- `ic < D.L.kPhi`
      have ha_eq : D.L.act[ic]'(by omega) = D.L.act.getD ic 0 :=
        (List.getD_eq_getElem _ _ (by omega)).symm
      sep_step; sep_step
      · -- `a = 1`, so `ic = target`!
        have hic_eq : ic = target := by
          by_contra hne
          have h0 := firstActiveFrom_prefix_zero (i := D.L.forIdx) (j := ic) hactLt hinv (by omega)
          rw [← ha_eq] at h0; omega
        sep_run
      · -- `a ≠ 1`, so `ic < target`!
        have hic_lt : ic < target := by
          by_contra hge
          have hic_eq : ic = target := by omega
          have h1 := firstActiveFrom_active (by omega : target < D.L.kPhi)
          have h1' : D.L.act.getD ic 0 = 1 := hic_eq ▸ h1
          rw [← ha_eq] at h1'; omega
        sep_run
    · -- `¬ ic < D.L.kPhi`, so `ic = target = D.L.kPhi`!
      sep_run
  · -- Loop exit (`gc = 0`, so `ic = target`)
    have hic_eq : ic = target := hinv_2 (by omega)
    subst hic_eq
    have hpre_zero : ∀ j < target, D.L.act.getD j 0 = 0 := fun j hj => by
      by_cases hj1 : j < D.L.forIdx
      · exact hInv.prefix_inactive j hj1
      · exact firstActiveFrom_prefix_zero (i := D.L.forIdx) (j := j) hactLt (by omega) hj
    sep_step
    · -- `target < D.L.kPhi`: execute one `fForStep` on `target`!
      have hact1 : D.L.act.getD target 0 = 1 := firstActiveFrom_active hcond_1
      have hK_lt : D.L.kAB + target < D.L.M.K := by omega
      have hlu_eq : D.L.M.edgeLU[D.L.kAB + target]'(by omega) = D.L.M.edgeLU.getD (D.L.kAB + target) 0 :=
        (List.getD_eq_getElem _ _ (by omega)).symm
      have hlv_eq : D.L.M.edgeLV[D.L.kAB + target]'(by omega) = D.L.M.edgeLV.getD (D.L.kAB + target) 0 :=
        (List.getD_eq_getElem _ _ (by omega)).symm
      sep_step; sep_step; sep_step; sep_step
      have hlog_le : Nat.log 2 D.L.M.V ≤ Nat.log 2 (max D.n 2) :=
        Nat.log_mono_right (le_trans hVleN (le_max_left _ _))
      have hKStep_le : KStep * (Nat.log 2 D.L.M.V + 1) ≤ KStep * (Nat.log 2 (max D.n 2) + 1) :=
        Nat.mul_le_mul_left KStep (by omega)
      have hS0Inv : (⟨D.L.M, D.G, D.Δ, D.α, D.β, D.Φ₀, D.χ_mid, D.L.kAB, D.L.kPhi, D.L.fSt,
          D.L.ufSt, D.L.eb, D.L.act, D.L.inc⟩ : PathUFForState D.n D.m).Inv := hInv.pufInv
      sep_step from ((⟨D.L.M, D.G, D.Δ, D.α, D.β, D.Φ₀, D.χ_mid, D.L.kAB, D.L.kPhi, D.L.fSt,
          D.L.ufSt, D.L.eb, D.L.act, D.L.inc⟩ : PathUFForState D.n D.m), target)
        with _ _ hS'Inv hactMono hactTarget
      set L' : ForViewLiveState D.G D.Δ D.α D.β :=
        { M := D.L.M, kAB := D.L.kAB, kPhi := D.L.kPhi,
          fSt := forLoopStep D.G D.Δ D.α D.β D.L.fSt (D.L.M.globE (D.L.kAB + target) hK_lt),
          ufSt := ufSt', eb := eb', act := act', inc := D.L.inc,
          abBits := D.L.abBits, eu := D.L.eu, ev := D.L.ev,
          vNode := D.L.vNode, actBuf := D.L.actBuf, out := D.L.out,
          forIdx := target + 1 }
      have hS'_eq : L'.toForState D.Φ₀ D.χ_mid =
          { D.L.toForState D.Φ₀ D.χ_mid with
            fSt := forLoopStep D.G D.Δ D.α D.β D.L.fSt (D.L.M.globE (D.L.kAB + target) hK_lt),
            ufSt := ufSt', eb := eb', act := act' } := rfl
      have hpuf' : (L'.toForState D.Φ₀ D.χ_mid).Inv := by rw [hS'_eq]; exact hS'Inv hK_lt
      have he_in : D.L.M.globE (D.L.kAB + target) hK_lt ∈ D.L.fSt.Φ' :=
        (hInv.pufInv.actIff target hcond_1).1.mp hact1
      have hInv' : ForViewLiveInv D.G D.Δ D.α D.β D.Φ₀ D.χ_mid L' :=
        { K_le := hInv.K_le
          abBits_len := hInv.abBits_len
          eu_len := hInv.eu_len
          ev_len := hInv.ev_len
          out_len := hInv.out_len
          vNodeInv := hInv.vNodeInv
          pufInv := hpuf'
          forIdx_le := by dsimp [L']; omega
          prefix_inactive := fun j hj => by
            dsimp [L'] at hj ⊢
            by_cases hjt : j = target
            · subst hjt; exact hactTarget
            · exact hactMono j (by omega) (hpre_zero j (by omega))
          eb_zero_none := hInv.eb_zero_none_after_step hK_lt hpuf'.graphInv
          untracked_eq := hInv.untracked_eq_after_step he_in
          ab_or_phi_tracked := hInv.ab_or_phi_tracked
          agree_with_model := hInv.agree_with_model_after_step hcond_1 hK_lt hact1 hpre_zero }
      have hrest_eq : forViewStepRest D.vNodeBase forScr D.n D.m D.L =
          forViewStepRest D.vNodeBase forScr D.n D.m L' := rfl
      rw [hrest_eq]
      sep_apply (alg1ForViewLiveMem_split_step D.vNodeBase forScr D.n D.m L').symm.le
      sep_run
      · push_cast at hKStep_le ⊢; linarith only [hKStep_le]
      · intro _
        refine ⟨rfl, forLoopStep_steps_succ (hInv.pufInv.forInv.Phi'_popular _ he_in), fun _ => rfl⟩
    · -- `target = D.L.kPhi`: all active edges done (`L.fSt.Φ' = ∅`)!
      have htar_eq : target = D.L.kPhi := by omega
      have hPhi_empty : D.L.fSt.Φ' = ∅ :=
        hInv.Phi'_empty_of_all_inactive (fun j hj => hpre_zero j (by omega))
      set L' : ForViewLiveState D.G D.Δ D.α D.β := { D.L with forIdx := D.L.kPhi }
      have hInv' : ForViewLiveInv D.G D.Δ D.α D.β D.Φ₀ D.χ_mid L' :=
        { K_le := hInv.K_le
          abBits_len := hInv.abBits_len
          eu_len := hInv.eu_len
          ev_len := hInv.ev_len
          out_len := hInv.out_len
          vNodeInv := hInv.vNodeInv
          pufInv := hInv.pufInv
          forIdx_le := le_rfl
          prefix_inactive := fun j hj => by dsimp [L'] at hj ⊢; exact hpre_zero j (by omega)
          eb_zero_none := hInv.eb_zero_none
          untracked_eq := hInv.untracked_eq
          ab_or_phi_tracked := hInv.ab_or_phi_tracked
          agree_with_model := hInv.agree_with_model }
      have hrest_eq : forViewStepRest D.vNodeBase forScr D.n D.m D.L =
          forViewStepRest D.vNodeBase forScr D.n D.m L' := rfl
      rw [hrest_eq]
      sep_apply (alg1ForViewLiveMem_split_step D.vNodeBase forScr D.n D.m L').symm.le
      sep_run
      · intro _; exact ⟨rfl, rfl, hPhi_empty⟩


end Sec3

end Vizing
