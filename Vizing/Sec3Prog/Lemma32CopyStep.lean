module

public import Vizing.Sec3Prog.Lemma32Cleanup
public import Vizing.Sec3Prog.Alg1WhileStep
public import Vizing.Sec3Prog.Sec3RandTape
public import Vizing.Bipartite.Algorithm1

/-!
# Interleaved single-copy step procedures for parallel Lemma 3.2 (`Lemma32CopyStep`)

Implements one virtual-clock step of a single copy `j < r` inside the interleaved parallel
batch of Lemma 3.2 (`bipartite.tex`):

* `CopySlotInv`: exact per-copy invariant across all four phases (`.whilePhase`, `.forSetupPhase`,
  `.forPhase`, `.failedPhase`), keeping the virtual clock synchronized with the exact step count
  `1 + wSteps + abSetup + fSt.steps` of `bipartiteExtensionRun` (`Vizing/Bipartite/Algorithm1.lean`).
* `copySlotPot`: amortized per-copy potential (`O((m / Δ + 1) * (log n + 1))` initially) paying for
  all `tapeDrawNext` scans, all `alg1WhileStep` steps, the one-time `alg1ForViewSetup`, and all
  `alg1ForViewStep` scans and steps, so each `lemma32AdvanceCopy` call has `O(1)` amortized cost.
* Six small non-recursive procedures (each 10–17 registers, zero loops):
  1. `lemma32DrawEdge`: advances copy `j`'s tape cursor via `tapeDrawNext`.
  2. `lemma32WhileFinish`: updates `ctrl[0..1]` after `alg1WhileStep`.
  3. `lemma32StepWhile`: executes one **while** iteration on copy `j`.
  4. `lemma32StepForSetup`: initializes copy `j`'s private `PathUF` **for** loop via `alg1ForViewSetup`.
  5. `lemma32StepFor`: advances copy `j`'s private **for** loop by one `forLoopStep` via `alg1ForViewStep`.
  6. `lemma32AdvanceCopy`: dispatches copy `j` at virtual tick `tick` (immediately falling through
     `.forSetupPhase` → `.forPhase` when `kAB = 0`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

open Bipartite EdgeGraph

namespace Sec3

/-! ### 1. Pure color-count and `for`-loop progress bounds -/

theorem colorCount_ab_eq_card_union {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (χ : E → Option ℕ) {α β : ℕ} (hαβ : α ≠ β) :
    G.colorCount χ α + G.colorCount χ β = (G.colorClass χ α ∪ G.colorClass χ β).card := by
  have hdisj : Disjoint (G.colorClass χ α) (G.colorClass χ β) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_colorClass] at h1 h2
    exact hαβ (Option.some.inj (h1.2.symm.trans h2.2))
  exact (Finset.card_union_of_disjoint hdisj).symm

theorem colorCount_update_ab_le {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (χ : E → Option ℕ) (e : E) (c : Option ℕ) {α β : ℕ} (hαβ : α ≠ β) :
    G.colorCount (Function.update χ e c) α + G.colorCount (Function.update χ e c) β ≤
      G.colorCount χ α + G.colorCount χ β + 1 := by
  rw [colorCount_ab_eq_card_union G _ hαβ, colorCount_ab_eq_card_union G _ hαβ]
  have hsub : G.colorClass (Function.update χ e c) α ∪ G.colorClass (Function.update χ e c) β ⊆
      insert e (G.colorClass χ α ∪ G.colorClass χ β) := by
    intro f hf
    by_cases hfe : f = e
    · subst hfe; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      simp only [Finset.mem_union, mem_colorClass, Function.update_of_ne hfe] at hf ⊢
      exact hf
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

theorem colorCount_flipPath_ab_le {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) {α β : ℕ} (hαβ : α ≠ β) (c1 c2 : ℕ)
    (P : List E) (χ : E → Option ℕ) :
    G.colorCount (flipPath χ c1 c2 P) α + G.colorCount (flipPath χ c1 c2 P) β ≤
      G.colorCount χ α + G.colorCount χ β + P.length := by
  rw [colorCount_ab_eq_card_union G _ hαβ, colorCount_ab_eq_card_union G _ hαβ]
  have hsub : G.colorClass (flipPath χ c1 c2 P) α ∪ G.colorClass (flipPath χ c1 c2 P) β ⊆
      (G.colorClass χ α ∪ G.colorClass χ β) ∪ P.toFinset := by
    intro e he
    by_cases heP : e ∈ P
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr heP)
    · refine Finset.mem_union_left _ ?_
      simp only [Finset.mem_union, mem_colorClass, flipPath, heP, ↓reduceIte] at he ⊢
      exact he
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (List.toFinset_card_le P) _))

theorem whileStep_colorCount_ab_le {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (ch : BipExtChoices G Δ) (st : BipExtState E) (e : E)
    (hαβ : st.α ≠ st.β) :
    let out := whileStep G Δ ch st e
    G.colorCount out.state.χ st.α + G.colorCount out.state.χ st.β ≤
      G.colorCount st.χ st.α + G.colorCount st.χ st.β + out.steps := by
  dsimp only [whileStep]
  split_ifs with h1 h2 h3
  · dsimp only; omega
  · dsimp only; exact colorCount_update_ab_le G st.χ e _ hαβ
  · dsimp only; omega
  · dsimp only
    have hpu := colorCount_flipPath_ab_le G hαβ (orientedAfterSwap G Δ ch st e).2.2.1 st.α
      (charPathU G Δ ch st e) st.χ
    have hpv := colorCount_flipPath_ab_le G hαβ (orientedAfterSwap G Δ ch st e).2.2.2 st.β
      (charPathV G Δ ch st e)
      (flipPath st.χ (orientedAfterSwap G Δ ch st e).2.2.1 st.α (charPathU G Δ ch st e))
    omega

theorem forLoopStep_steps_add_card_le {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ α β : ℕ) (st : ForLoopState E) {e : E} (he : e ∈ st.Φ')
    (hpop : Popular G Δ st.χ α β e) :
    (forLoopStep G Δ α β st e).steps + (forLoopStep G Δ α β st e).Φ'.card ≤
      st.steps + st.Φ'.card := by
  have hcard_er : (st.Φ'.erase e).card + 1 = st.Φ'.card := Finset.card_erase_add_one he
  simp only [forLoopStep, hpop, dite_true]
  split_ifs <;> dsimp only
  · omega
  · omega
  · have hsub : (st.Φ'.erase e).filter (fun e' => G.maxAltPathEnd Δ st.χ α β hpop.choose ∉ G.ends e') ⊆
        st.Φ'.erase e := Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    omega

theorem whileStep_preserves_alpha_beta' {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (ch : BipExtChoices G Δ) (st : BipExtState E) (e : E) :
    (whileStep G Δ ch st e).state.α = st.α ∧ (whileStep G Δ ch st e).state.β = st.β := by
  dsimp only [whileStep]
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem WordFact.alg1CopyMem_nodup {w cs : ℕ} {ccfg : Alg1CopyCfg} {n m : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {phiL cL : List (Fin m)} {remCap trunc : ℕ} :
    WordFact w (alg1CopyMem cs ccfg G phiL cL remCap trunc) (phiL.Nodup ∧ cL.Nodup) := by
  unfold alg1CopyMem
  refine ((((((((WordFact.pure _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _ |>.mono ?_
  rintro ⟨_, _, hp, hc, _⟩; exact ⟨hp, hc⟩

instance AtomWords.alg1CopyMem_nodup {w cs : ℕ} {ccfg : Alg1CopyCfg} {n m : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {phiL cL : List (Fin m)} {remCap trunc : ℕ} :
    AtomWords w (alg1CopyMem cs ccfg G phiL cL remCap trunc) (phiL.Nodup ∧ cL.Nodup) :=
  ⟨WordFact.alg1CopyMem_nodup⟩

def alg1CopyRest (ccfg : Alg1CopyCfg) {n m : ℕ}
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ) : Assn :=
  ⌜ccfg.n = n ∧ ccfg.m = m ∧ phiL.Nodup ∧ cL.Nodup ∧
      Disjoint phiL.toFinset cL.toFinset ∧
      phiL.length + cL.length + remCap ≤ ccfg.capPC ∧
      remCap ≤ ccfg.bufCap ∧ trunc ≤ 1⌝ *
    Assn.list ccfg.vInPhi (vInPhiList G phiL) *
    Assn.list ccfg.inPhiC (inPhiCList m phiL cL) *
    Assn.list ccfg.phiArr (edgeNatList phiL ++ List.replicate (ccfg.capPC - phiL.length) 0) *
    Assn.list ccfg.cArr (edgeNatList cL ++ List.replicate (ccfg.capPC - cL.length) 0) *
    Assn.free ccfg.bufU ccfg.bufCap *
    Assn.free ccfg.bufV ccfg.bufCap *
    Assn.free ccfg.tmp4 4

def alg1CopyRestNoPhi (ccfg : Alg1CopyCfg) {n m : ℕ}
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ) : Assn :=
  ⌜ccfg.n = n ∧ ccfg.m = m ∧ phiL.Nodup ∧ cL.Nodup ∧
      Disjoint phiL.toFinset cL.toFinset ∧
      phiL.length + cL.length + remCap ≤ ccfg.capPC ∧
      remCap ≤ ccfg.bufCap ∧ trunc ≤ 1⌝ *
    Assn.list ccfg.vInPhi (vInPhiList G phiL) *
    Assn.list ccfg.inPhiC (inPhiCList m phiL cL) *
    Assn.list (ccfg.phiArr + (edgeNatList phiL).length) (List.replicate (ccfg.capPC - phiL.length) 0) *
    Assn.list ccfg.cArr (edgeNatList cL ++ List.replicate (ccfg.capPC - cL.length) 0) *
    Assn.free ccfg.bufU ccfg.bufCap *
    Assn.free ccfg.bufV ccfg.bufCap *
    Assn.free ccfg.tmp4 4

theorem alg1CopyMem_hdr_split (cs : ℕ) (ccfg : Alg1CopyCfg) {n m : ℕ}
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ) :
    alg1CopyMem cs ccfg G phiL cL remCap trunc =
      alg1CopyHdr cs ccfg phiL.length cL.length remCap trunc *
      alg1CopyRest ccfg G phiL cL remCap trunc := by
  rw [alg1CopyMem_unfold]; unfold alg1CopyRest; ac_rfl

theorem alg1CopyMem_hdr_phi_split (cs : ℕ) (ccfg : Alg1CopyCfg) {n m : ℕ}
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ) :
    alg1CopyMem cs ccfg G phiL cL remCap trunc =
      alg1CopyHdr cs ccfg phiL.length cL.length remCap trunc *
      Assn.list ccfg.phiArr (edgeNatList phiL) *
      alg1CopyRestNoPhi ccfg G phiL cL remCap trunc := by
  rw [alg1CopyMem_unfold, Assn.list_append]; unfold alg1CopyRestNoPhi; ac_rfl

private theorem m_le_sq (n m : ℕ) : m ≤ (n + m + 2) ^ 2 := by
  have : m ≤ (n + m + 2) * (n + m + 2) := by nlinarith
  simpa only [sq] using this

private theorem ten_m_mul_le_sq (n m : ℕ) : 10 * m * (34 * m + 1) ≤ 1000 * (n + m + 2) ^ 2 := by
  have : 10 * m * (34 * m + 1) ≤ 1000 * ((n + m + 2) * (n + m + 2)) := by nlinarith
  simpa only [sq] using this

/-! ### 2. Per-copy invariant and amortized potential -/

/-- Exact invariant of copy `j` at scheduler tick `tick` (with `1 ≤ tick`), synchronizing its
virtual clock `S.clock` with `1 + wSteps + abSetup + fSt.steps`. -/
structure CopySlotInv {n m Δ α β : ℕ} (G : EdgeGraph (Fin n) (Fin m))
    (U : Finset (Fin m)) (χ_base : Fin m → Option ℕ) (baseABL : List ℕ)
    (j tick : ℕ) (S : CopySlotState G Δ α β) (χ : Fin m → Option ℕ) (ns : ℕ) : Prop where
  draw_lo : j * parMaxDraws m Δ ≤ S.drawPos
  draw_hi : S.drawPos ≤ (j + 1) * parMaxDraws m Δ
  pc_rem_le : S.phiL.length + S.cL.length + S.remCap ≤ parBudget m Δ
  ns_rem_le : ns + 4 * S.remCap ≤ 4 * parBudget m Δ
  phi_sub_U : ∀ e ∈ S.phiL, e ∈ U
  phase_inv : match S.phase with
    | .whilePhase =>
      S.forLive = none ∧ S.trunc = 0 ∧ 1 ≤ S.remCap ∧
      tick ≤ S.clock ∧ S.clock = 1 + (parBudget m Δ - S.remCap) ∧
      WhileInv G Δ U χ_base α β ⟨χ, S.phiL.toFinset, S.cL.toFinset, α, β⟩ ∧
      whileCond U Δ ⟨χ, S.phiL.toFinset, S.cL.toFinset, α, β⟩ ∧
      G.colorCount χ α + G.colorCount χ β ≤ baseABL.length + (parBudget m Δ - S.remCap)
    | .forSetupPhase =>
      S.forLive = none ∧ S.trunc = 0 ∧
      tick ≤ S.clock ∧ S.clock = 1 + (parBudget m Δ - S.remCap) ∧
      WhileInv G Δ U χ_base α β ⟨χ, S.phiL.toFinset, S.cL.toFinset, α, β⟩ ∧
      ¬ whileCond U Δ ⟨χ, S.phiL.toFinset, S.cL.toFinset, α, β⟩ ∧
      G.colorCount χ α + G.colorCount χ β ≤ baseABL.length + (parBudget m Δ - S.remCap)
    | .forPhase =>
      ∃ L, S.forLive = some L ∧ S.trunc = 0 ∧
      tick ≤ S.clock ∧ S.clock = 1 + (parBudget m Δ - S.remCap) + L.kAB + L.fSt.steps ∧
      L.kAB = G.colorCount χ α + G.colorCount χ β ∧ L.kPhi = S.phiL.length ∧
      L.kAB ≤ 2 * parBudget m Δ ∧ L.M.K ≤ 3 * parBudget m Δ ∧
      WhileInv G Δ U χ_base α β ⟨χ, S.phiL.toFinset, S.cL.toFinset, α, β⟩ ∧
      ¬ whileCond U Δ ⟨χ, S.phiL.toFinset, S.cL.toFinset, α, β⟩ ∧
      ForViewLiveInv G Δ α β S.phiL.toFinset χ L ∧
      L.fSt.steps + L.fSt.Φ'.card ≤ L.kPhi
    | .failedPhase =>
      S.forLive = none ∧ S.clock = 0

theorem CopySlotInv.toCleanValid {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {U : Finset (Fin m)} {χ_base : Fin m → Option ℕ} {baseABL : List ℕ}
    {j tick : ℕ} {S : CopySlotState G Δ α β} {χ : Fin m → Option ℕ} {ns : ℕ}
    (h : CopySlotInv G U χ_base baseABL j tick S χ ns) :
    CopySlotCleanValid U S ns := by
  refine ⟨h.phi_sub_U, by have := h.pc_rem_le; omega, ?_, ?_⟩
  · have := h.ns_rem_le; unfold parViewCap; omega
  · have hph := h.phase_inv
    cases hS : S.phase <;> rw [hS] at hph
    · rcases hph with ⟨hfl, _⟩; simp [hfl]
    · rcases hph with ⟨hfl, _⟩; simp [hfl]
    · rcases hph with ⟨L, hfl, _, _, _, _, _, _, hK, _, _, hFLI, _⟩
      simp only [hfl]
      exact ⟨hFLI.toClearValid, by omega⟩
    · rcases hph with ⟨hfl, _⟩; simp [hfl]

theorem CopySlotInv.step_tick {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {U : Finset (Fin m)} {χ_base : Fin m → Option ℕ} {baseABL : List ℕ}
    {j tick : ℕ} {S : CopySlotState G Δ α β} {χ : Fin m → Option ℕ} {ns : ℕ}
    (h : CopySlotInv G U χ_base baseABL j tick S χ ns) (hne : S.clock ≠ tick) :
    CopySlotInv G U χ_base baseABL j (tick + 1) S χ ns := by
  refine ⟨h.draw_lo, h.draw_hi, h.pc_rem_le, h.ns_rem_le, h.phi_sub_U, ?_⟩
  have hph := h.phase_inv
  cases hS : S.phase <;> rw [hS] at hph
  · rcases hph with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, by omega, h5, h6, h7, h8⟩
  · rcases hph with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, by omega, h4, h5, h6, h7⟩
  · rcases hph with ⟨L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨L, h1, h2, by omega, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · exact hph

theorem CopySlotInv.init {n m Δ α β kBaseA : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {U : Finset (Fin m)} {χ_base : Fin m → Option ℕ} {baseABL : List ℕ}
    (hχ_part : G.IsPartialColoring Δ χ_base) (hU_uncol : ∀ e ∈ U, χ_base e = none)
    (hU_pos : 0 < U.card) (hBase : BaseABSpec G χ_base α β kBaseA baseABL)
    (hαβ : α ≠ β) (j : ℕ) :
    CopySlotInv G U χ_base baseABL j 1 (CopySlotState.init G Δ α β j) χ_base 0 := by
  have hB_pos : 1 ≤ parBudget m Δ := parBudget_pos m Δ
  have hcc : G.colorCount χ_base α + G.colorCount χ_base β ≤ baseABL.length := by
    have hlt : ∀ x ∈ baseABL, x < m := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases hia : i < kBaseA
      · have h1 := hBase.alpha_mem i hia; rw [List.getD_eq_getElem _ _ hi] at h1; exact h1.1
      · have h1 := hBase.beta_mem i (by omega) hi; rw [List.getD_eq_getElem _ _ hi] at h1; exact h1.1
    rw [colorCount_ab_eq_card_union G χ_base hαβ]
    let S : Finset (Fin m) := baseABL.attach.toFinset.image fun x => ⟨x.1, hlt x.1 x.2⟩
    have hsub : G.colorClass χ_base α ∪ G.colorClass χ_base β ⊆ S := by
      intro e he
      simp only [Finset.mem_union, mem_colorClass] at he
      have hex : ∃ i < baseABL.length, baseABL.getD i 0 = e.1 := by
        rcases he with ⟨_, hα⟩ | ⟨_, hβ⟩
        · obtain ⟨i, hi, hget⟩ := hBase.alpha_surj e hα
          exact ⟨i, by have := hBase.kBaseA_le; omega, hget⟩
        · obtain ⟨i, _, hi, hget⟩ := hBase.beta_surj e hβ
          exact ⟨i, hi, hget⟩
      obtain ⟨i, hi, hget⟩ := hex
      simp only [S, Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and, Subtype.exists]
      refine ⟨e.1, ?_, Fin.eta e _⟩
      rw [← hget, List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have hcard : S.card ≤ baseABL.length :=
      le_trans Finset.card_image_le
        (le_trans (List.toFinset_card_le _) (by simp))
    exact le_trans (Finset.card_le_card hsub) hcard
  refine ⟨le_rfl, ?_, by simp [CopySlotState.init], by simp [CopySlotState.init],
    by simp [CopySlotState.init], ?_⟩
  · simp only [CopySlotState.init]; rw [Nat.add_mul, Nat.one_mul]; omega
  · simp only [CopySlotState.init, List.toFinset_nil, Nat.sub_self, Nat.add_zero]
    refine ⟨trivial, trivial, hB_pos, le_rfl, trivial, ?_, ?_, by omega⟩
    · exact whileInv_init hχ_part hU_uncol
    · unfold whileCond; simp [hU_pos]

/-- Amortized per-copy potential paying for all remaining tape scans, **while** steps,
`alg1ForViewSetup`, and `alg1ForViewStep` calls of copy `j`. -/
def copySlotPot (stepCred KSetup KStep n m Δ j : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {α β : ℕ}
    (S : CopySlotState G Δ α β) : ℕ :=
  let B := parBudget m Δ
  let endPos := (j + 1) * parMaxDraws m Δ
  let lg := Nat.log 2 (max n 2) + 1
  let tapePot := 45 * (endPos - S.drawPos)
  let setupPot := KSetup * ((6 * B + 1) * lg) + 380
  let forFullPot := 40 * B + (KStep * lg + 380) * (B + 1)
  match S.phase with
  | .whilePhase =>
      tapePot + (stepCred + 420) * S.remCap + setupPot + forFullPot
  | .forSetupPhase =>
      setupPot + forFullPot
  | .forPhase =>
      match S.forLive with
      | some L => 40 * (L.kPhi - L.forIdx) + (KStep * lg + 380) * (L.kPhi - L.fSt.steps + 1)
      | none => 0
  | .failedPhase => 0

theorem copySlotPot_init_le (stepCred KSetup KStep n m Δ j : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} :
    copySlotPot stepCred KSetup KStep n m Δ j (CopySlotState.init G Δ α β j) ≤
      (stepCred + 6 * KSetup + KStep + 1600) * ((parBudget m Δ + 1) * (Nat.log 2 (max n 2) + 1)) := by
  unfold copySlotPot CopySlotState.init
  dsimp only
  set B := parBudget m Δ
  set lg := Nat.log 2 (max n 2) + 1
  have hlg : 1 ≤ lg := by omega
  have hmd : (j + 1) * parMaxDraws m Δ - j * parMaxDraws m Δ = 8 * (B + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    unfold parMaxDraws parHorizon singleWhileHorizon B parBudget; rfl
  rw [hmd]
  have hB_le : B ≤ B + 1 := Nat.le_succ B
  have h1 : 1 ≤ (B + 1) * lg := Nat.mul_pos (by omega) hlg
  have h2 : B + 1 ≤ (B + 1) * lg := Nat.le_mul_of_pos_right _ hlg
  have h3 : 6 * B + 1 ≤ 6 * (B + 1) := by omega
  have h4 : (6 * B + 1) * lg ≤ 6 * ((B + 1) * lg) := by
    calc (6 * B + 1) * lg ≤ (6 * (B + 1)) * lg := Nat.mul_le_mul_right lg h3
      _ = 6 * ((B + 1) * lg) := by ring
  have h5 : KSetup * ((6 * B + 1) * lg) ≤ 6 * KSetup * ((B + 1) * lg) := by
    calc KSetup * ((6 * B + 1) * lg) ≤ KSetup * (6 * ((B + 1) * lg)) := Nat.mul_le_mul_left KSetup h4
      _ = 6 * KSetup * ((B + 1) * lg) := by ring
  have h6 : (stepCred + 420) * B ≤ (stepCred + 420) * ((B + 1) * lg) :=
    Nat.mul_le_mul_left _ (le_trans hB_le h2)
  have h7 : (KStep * lg + 380) * (B + 1) ≤ (KStep + 380) * ((B + 1) * lg) := by
    have h7a : KStep * lg * (B + 1) = KStep * ((B + 1) * lg) := by ring
    have h7b : 380 * (B + 1) ≤ 380 * ((B + 1) * lg) := Nat.mul_le_mul_left 380 h2
    have h7c : (KStep + 380) * ((B + 1) * lg) = KStep * ((B + 1) * lg) + 380 * ((B + 1) * lg) := by ring
    rw [Nat.add_mul, h7a, h7c]
    exact Nat.add_le_add_left h7b _
  have h8 : 45 * (8 * (B + 1)) + 380 + 40 * B ≤ 780 * ((B + 1) * lg) := by
    have h8a : 45 * (8 * (B + 1)) ≤ 360 * ((B + 1) * lg) := by
      rw [show 45 * (8 * (B + 1)) = 360 * (B + 1) by ring]; exact Nat.mul_le_mul_left 360 h2
    have h8b : 40 * B ≤ 40 * ((B + 1) * lg) := Nat.mul_le_mul_left 40 (le_trans hB_le h2)
    have h8c : 380 ≤ 380 * ((B + 1) * lg) := by nlinarith only [h1]
    linarith only [h8a, h8b, h8c]
  have hexp : (stepCred + 6 * KSetup + KStep + 1600) * ((B + 1) * lg) =
      (stepCred + 420) * ((B + 1) * lg) + 6 * KSetup * ((B + 1) * lg) +
      (KStep + 380) * ((B + 1) * lg) + 780 * ((B + 1) * lg) + 20 * ((B + 1) * lg) := by ring
  linarith only [h5, h6, h7, h8, hexp]

/-! ### 3. Procedure 1: `lemma32DrawEdge` (advance copy `j`'s tape cursor) -/

/-- Advance copy `j`'s tape cursor via `fTapeDraw` on slice `[j * maxDraws .. (j + 1) * maxDraws)`.
Returns `0` on success (writing the sampled index `< lenU` to `ctrl[6]` and advancing `ctrl[2]`),
or `1` on exhaustion (marking `ctrl[0] := 3`, `ctrl[1] := 0`). -/
wram_def lemma32DrawEdge (fTapeDraw : ℕ) (hdr, j) {
  maxDraws := mem[hdr + 10]
  lenU := mem[hdr + 11]
  tapeBase := mem[hdr + 13]
  ctrlBase := mem[hdr + 14]
  ctrl := ctrlBase + 8 * j
  pos := mem[ctrl + 2]
  endPos := (j + 1) * maxDraws
  nextPos := fTapeDraw(tapeBase, pos, endPos, lenU, ctrl + 6)
  if endPos < nextPos {
    mem[ctrl] := 3
    mem[ctrl + 1] := 0
    return 1
  } else {
    mem[ctrl + 2] := nextPos
    return 0
  }
}

/-- Input data for `lemma32DrawEdge`. -/
structure Lemma32DrawEdgeData where
  n : ℕ
  m : ℕ
  Δ : ℕ
  lenU : ℕ
  mask : ℕ
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  kBaseAB : ℕ
  xs : List ℕ
  j : ℕ
  ph : ℕ
  clk : ℕ
  drawPos : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  tmpDraw : ℕ

def lemma32DrawEdgeSpec (w : ℕ) : Spec Lemma32DrawEdgeData where
  pre D args := ⨆ (hdr : ℕ),
    ⌜args = [hdr, D.j] ∧
      D.j < parCopies D.n ∧
      D.xs.length = parCopies D.n * parMaxDraws D.m D.Δ ∧
      D.drawPos ≤ (D.j + 1) * parMaxDraws D.m D.Δ ∧
      hdr + lemma32ParScratchSize D.n D.m D.Δ ≤ 2 ^ w ∧
      20 < 2 ^ w⌝ *
    Assn.list hdr (parBatchHdr hdr D.n D.m D.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB) *
    Assn.list (parTapeBase hdr D.m) D.xs *
    Assn.list (parCtrlBase hdr D.n D.m D.Δ + 8 * D.j)
      [D.ph, D.clk, D.drawPos, D.f3, D.f4, D.f5, D.tmpDraw, 0]
  post D args ret := ⨆ (hdr : ℕ),
    let endPos := (D.j + 1) * parMaxDraws D.m D.Δ
    Assn.list hdr (parBatchHdr hdr D.n D.m D.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB) *
    Assn.list (parTapeBase hdr D.m) D.xs *
    match tapeDrawModel D.xs endPos D.lenU D.drawPos with
    | some (val, nextPos) =>
      ⌜args = [hdr, D.j] ∧ ret = 0 ∧ D.drawPos < nextPos ∧ nextPos ≤ endPos ∧ val < D.lenU⌝ *
      Assn.list (parCtrlBase hdr D.n D.m D.Δ + 8 * D.j)
        [D.ph, D.clk, nextPos, D.f3, D.f4, D.f5, val, 0]
    | none =>
      ⌜args = [hdr, D.j] ∧ ret = 1⌝ *
      Assn.list (parCtrlBase hdr D.n D.m D.Δ + 8 * D.j)
        [3, 0, D.drawPos, D.f3, D.f4, D.f5, D.tmpDraw, 0]

theorem lemma32DrawEdge_meets {w : ℕ} {p : Program} {f fTapeDraw : ℕ}
    (hp : p.procs[f]? = some (lemma32DrawEdge fTapeDraw))
    (hTD : Meets w p fTapeDraw ((tapeDrawNextSpec w).withCost fun D _ =>
      45 * tapeDrawSteps D + 25)) :
    Meets w p f ((lemma32DrawEdgeSpec w).withCost fun D _ =>
      45 * tapeDrawSteps ⟨parTapeBase 0 D.m, D.drawPos, (D.j + 1) * parMaxDraws D.m D.Δ,
        D.lenU, 0, D.xs, D.tmpDraw⟩ + 130) := by
  sep_enter D with hj hxs_len hpos_le hscr_end h20w
  sep_words
  set r := parCopies D.n
  set maxDraws := parMaxDraws D.m D.Δ
  set endPos := (D.j + 1) * maxDraws
  set ctrl := parCtrlBase hdr D.n D.m D.Δ + 8 * D.j
  have hhdr_len : (parBatchHdr hdr D.n D.m D.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB).length = 20 := rfl
  have hend_le_xs : endPos ≤ D.xs.length := by
    rw [hxs_len]; exact Nat.mul_le_mul_right _ hj
  have hscr' : hdr + (20 + D.m + r * maxDraws + 8 * r +
      r * copyBlockStride D.n D.m D.Δ +
      bipMultiViewSpace D.n D.m D.Δ (parViewCap D.m D.Δ) r) ≤ 2 ^ w := hscr_end
  have hr_ge : 6 ≤ r := parCopies_ge_six D.n
  have htb_end : parTapeBase hdr D.m + D.xs.length < 2 ^ w := by
    rw [hxs_len]; unfold parTapeBase; omega
  have hend1_w : endPos + 1 < 2 ^ w := by omega
  have hctrl_end : ctrl + 8 ≤ 2 ^ w := by
    have h1 : 8 * (D.j + 1) ≤ 8 * parCopies D.n := Nat.mul_le_mul_left 8 hj
    change hdr + (20 + D.m + parCopies D.n * parMaxDraws D.m D.Δ + 8 * parCopies D.n +
      parCopies D.n * copyBlockStride D.n D.m D.Δ +
      bipMultiViewSpace D.n D.m D.Δ (parViewCap D.m D.Δ) (parCopies D.n)) ≤ 2 ^ w at hscr'
    unfold ctrl parCtrlBase parTapeBase; omega
  have hsplit_ctrl : Assn.list ctrl [D.ph, D.clk, D.drawPos, D.f3, D.f4, D.f5, D.tmpDraw, 0] =
      (ctrl ↦ D.ph) * (ctrl + 1 ↦ D.clk) * (ctrl + 2 ↦ D.drawPos) *
      Assn.list (ctrl + 3) [D.f3, D.f4, D.f5] * (ctrl + 6 ↦ D.tmpDraw) * (ctrl + 7 ↦ 0) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
  sep_apply hsplit_ctrl.le
  sep_step; sep_step; sep_step; sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hmaxDraws_1 hlenU htapeBase hctrlBase
  have hmd_eq : maxDraws_1 = maxDraws := hmaxDraws_1; clear hmaxDraws_1; subst hmd_eq
  subst hlenU htapeBase hctrlBase
  sep_step
  have hctrl_eq : ctrl_1 = ctrl := hctrl_1; clear hctrl_1; subst hctrl_eq
  sep_step
  sep_step
  have hend_eq : endPos_1 = endPos := hendPos_1; clear hendPos_1; subst hend_eq
  set TD : TapeDrawData := ⟨parTapeBase hdr D.m, D.drawPos, endPos, D.lenU, ctrl + 6, D.xs, D.tmpDraw⟩
  have hsteps_eq : tapeDrawSteps TD =
      tapeDrawSteps ⟨parTapeBase 0 D.m, D.drawPos, endPos, D.lenU, 0, D.xs, D.tmpDraw⟩ := rfl
  have hdm := tapeDrawModel_spec D.xs endPos D.lenU D.drawPos
  sep_step from TD
  cases hmod : tapeDrawModel D.xs endPos D.lenU D.drawPos with
  | some vp =>
    rcases vp with ⟨val, nextPos⟩
    rw [hmod] at hdm
    obtain ⟨hgt, hle, _, hval_lt, _⟩ := hdm
    simp only [TD, hmod] at *
    sep_step
    -- `nextPos ≤ endPos` (`sep_step` discharged `endPos < nextPos`)
    sep_step
    have hfold : (ctrl ↦ D.ph) * (ctrl + 1 ↦ D.clk) * (ctrl + 2 ↦ nextPos) *
        Assn.list (ctrl + 3) [D.f3, D.f4, D.f5] * (ctrl + 6 ↦ val) * (ctrl + 7 ↦ 0) =
        Assn.list ctrl [D.ph, D.clk, nextPos, D.f3, D.f4, D.f5, val, 0] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
    sep_apply hfold.le
    sep_run
  | none =>
    simp only [TD, hmod] at *
    sep_step
    sep_step; sep_step
    have hfold : (ctrl ↦ 3) * (ctrl + 1 ↦ 0) * (ctrl + 2 ↦ D.drawPos) *
        Assn.list (ctrl + 3) [D.f3, D.f4, D.f5] * (ctrl + 6 ↦ D.tmpDraw) * (ctrl + 7 ↦ 0) =
        Assn.list ctrl [3, 0, D.drawPos, D.f3, D.f4, D.f5, D.tmpDraw, 0] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
    sep_apply hfold.le
    sep_run

/-! ### 4. Procedure 2: `lemma32WhileFinish` (update `ctrl[0..1]` after `alg1WhileStep`) -/

/-- Update copy `j`'s `phase` (`ctrl[0]`) and `clock` (`ctrl[1]`) after `alg1WhileStep`:
* if `trunc == 1`: mark `.failedPhase` (`ctrl[0] := 3`, `ctrl[1] := 0`);
* else advance `ctrl[1] := tick + (remBefore - remAfter)`; if `lenU ≤ 10 * Δ * (lenPhi + lenC)`,
  mark `.forSetupPhase` (`ctrl[0] := 1`); else if `remAfter == 0`, mark `.failedPhase`. -/
wram_def lemma32WhileFinish (hdr, ctrl, cb, tick, remBefore, trunc) {
  if trunc == 1 {
    mem[ctrl] := 3
    mem[ctrl + 1] := 0
    return 0
  } else {
    Δ := mem[hdr + 7]
    lenU := mem[hdr + 11]
    lenPhi := mem[cb + 7]
    lenC := mem[cb + 8]
    remAfter := mem[cb + 9]
    mem[ctrl + 1] := tick + (remBefore - remAfter)
    if 10 * Δ * (lenPhi + lenC) < lenU {
      if remAfter == 0 {
        mem[ctrl] := 3
        mem[ctrl + 1] := 0
        return 0
      } else {
        return 0
      }
    } else {
      mem[ctrl] := 1
      return 0
    }
  }
}

/-- Input data for `lemma32WhileFinish`. -/
structure Lemma32WhileFinishData where
  n : ℕ
  m : ℕ
  Δ : ℕ
  G : EdgeGraph (Fin n) (Fin m)
  lenU : ℕ
  mask : ℕ
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  kBaseAB : ℕ
  tick : ℕ
  remBefore : ℕ
  trunc : ℕ
  phiL : List (Fin m)
  cL : List (Fin m)
  remAfter : ℕ
  oldClk : ℕ

def lemma32WhileFinishPhase (D : Lemma32WhileFinishData) : CopyPhase :=
  if D.trunc = 1 then .failedPhase
  else if D.lenU ≤ 10 * D.Δ * (D.phiL.length + D.cL.length) then .forSetupPhase
  else if D.remAfter = 0 then .failedPhase
  else .whilePhase

def lemma32WhileFinishClock (D : Lemma32WhileFinishData) : ℕ :=
  if D.trunc = 1 then 0
  else if D.lenU ≤ 10 * D.Δ * (D.phiL.length + D.cL.length) then
    D.tick + (D.remBefore - D.remAfter)
  else if D.remAfter = 0 then 0
  else D.tick + (D.remBefore - D.remAfter)

def lemma32WhileFinishSpec (w : ℕ) : Spec Lemma32WhileFinishData where
  pre D args := ⨆ (hdr : ℕ) (ctrl : ℕ) (cb : ℕ),
    ⌜args = [hdr, ctrl, cb, D.tick, D.remBefore, D.trunc] ∧
      D.remAfter < D.remBefore ∧
      D.tick + (D.remBefore - D.remAfter) < 2 ^ w ∧
      10 * D.Δ < 2 ^ w ∧
      D.phiL.length + D.cL.length < 2 ^ w ∧
      10 * D.Δ * (D.phiL.length + D.cL.length) < 2 ^ w ∧
      20 < 2 ^ w⌝ *
    Assn.list hdr (parBatchHdr hdr D.n D.m D.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB) *
    (ctrl ↦ 0) * (ctrl + 1 ↦ D.oldClk) *
    alg1CopyMem cb (copyBlockCfg cb D.n D.m D.Δ) D.G D.phiL D.cL D.remAfter D.trunc
  post D args ret := ⨆ (hdr : ℕ) (ctrl : ℕ) (cb : ℕ),
    ⌜args = [hdr, ctrl, cb, D.tick, D.remBefore, D.trunc] ∧ ret = 0⌝ *
    Assn.list hdr (parBatchHdr hdr D.n D.m D.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB) *
    (ctrl ↦ (lemma32WhileFinishPhase D).code) * (ctrl + 1 ↦ lemma32WhileFinishClock D) *
    alg1CopyMem cb (copyBlockCfg cb D.n D.m D.Δ) D.G D.phiL D.cL D.remAfter D.trunc

theorem lemma32WhileFinish_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some lemma32WhileFinish) :
    Meets w p f ((lemma32WhileFinishSpec w).withCost fun _ _ => 110) := by
  sep_enter D with hlt hclk_w h10Δ_w hpc_w hprod_w h20w
  sep_words
  have hhdr_len : (parBatchHdr hdr D.n D.m D.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB).length = 20 := rfl
  sep_step
  · -- `D.trunc = 1`
    have hph : (lemma32WhileFinishPhase D).code = 3 := by
      simp [lemma32WhileFinishPhase, hcond, CopyPhase.code]
    have hcl : lemma32WhileFinishClock D = 0 := by simp [lemma32WhileFinishClock, hcond]
    rw [hph, hcl]
    sep_run
  · -- `D.trunc ≠ 1`
    have hcopy_hdr := alg1CopyMem_hdr_split cb (copyBlockCfg cb D.n D.m D.Δ) D.G D.phiL D.cL D.remAfter D.trunc
    unfold alg1CopyHdr at hcopy_hdr
    sep_apply hcopy_hdr.le
    sep_step; sep_step
    simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hΔ hlenU
    subst hΔ hlenU
    sep_step; sep_step; sep_step
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlenPhi hlenC hremAfter
    subst hlenPhi hlenC hremAfter
    sep_apply hcopy_hdr.symm.le
    sep_step
    sep_step
    · -- `10 * D.Δ * (D.phiL.length + D.cL.length) < D.lenU`
      have hnot : ¬ D.lenU ≤ 10 * D.Δ * (D.phiL.length + D.cL.length) := by omega
      sep_step
      · -- `D.remAfter = 0`
        have hph : (lemma32WhileFinishPhase D).code = 3 := by
          simp [lemma32WhileFinishPhase, hcond, hnot, hcond_2, CopyPhase.code]
        have hcl : lemma32WhileFinishClock D = 0 := by
          simp [lemma32WhileFinishClock, hcond, hnot, hcond_2]
        rw [hph, hcl]
        sep_run
      · -- `D.remAfter ≠ 0`
        have hph : (lemma32WhileFinishPhase D).code = 0 := by
          simp [lemma32WhileFinishPhase, hcond, hnot, hcond_2, CopyPhase.code]
        have hcl : lemma32WhileFinishClock D = D.tick + (D.remBefore - D.remAfter) := by
          simp [lemma32WhileFinishClock, hcond, hnot, hcond_2]
        rw [hph, hcl]
        sep_run
    · -- `D.lenU ≤ 10 * D.Δ * (D.phiL.length + D.cL.length)`
      have hle_u : D.lenU ≤ 10 * D.Δ * (D.phiL.length + D.cL.length) := by omega
      have hph : (lemma32WhileFinishPhase D).code = 1 := by
        simp [lemma32WhileFinishPhase, hcond, hle_u, CopyPhase.code]
      have hcl : lemma32WhileFinishClock D = D.tick + (D.remBefore - D.remAfter) := by
        simp [lemma32WhileFinishClock, hcond, hle_u]
      rw [hph, hcl]
      sep_run

/-! ### 5. Procedure 3: `lemma32StepWhile` (one **while** tick on copy `j`) -/

/-- Execute one **while** iteration on copy `j` at tick `tick`: draw the next index from slice `j`
via `fDrawEdge`, load `e := uArr[idx]`, run `fWhileStep`, and update `ctrl[0..1]` via `fWhileFinish`. -/
wram_def lemma32StepWhile (fDrawEdge fWhileStep fWhileFinish : ℕ) (bh, hdr, uArr, j, tick) {
  exh := fDrawEdge(hdr, j)
  if exh == 1 {
    return 0
  } else {
    α := mem[hdr]
    β := mem[hdr + 1]
    ctrlBase := mem[hdr + 14]
    copyBase := mem[hdr + 15]
    copyStride := mem[hdr + 16]
    baseV := mem[hdr + 17]
    viewStride := mem[hdr + 18]
    ctrl := ctrlBase + 8 * j
    idx := mem[ctrl + 6]
    e := mem[uArr + idx]
    cb := copyBase + j * copyStride
    vh := baseV + j * viewStride
    remBefore := mem[cb + 9]
    trunc := fWhileStep(bh, vh, cb, e, α, β)
    r0 := fWhileFinish(hdr, ctrl, cb, tick, remBefore, trunc)
    return 0
  }
}

/-- Bundled context for single-copy stepping on copy `j` at tick `tick`. -/
structure Lemma32CopyStepData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  U : Finset (Fin cfg.m)
  uList : List (Fin cfg.m)
  mask : ℕ
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  baseABL : List ℕ
  xs : List ℕ
  j : ℕ
  tick : ℕ
  S : CopySlotState G cfg.Δ α β
  χ : Fin cfg.m → Option ℕ
  ns : ℕ

/-- Common batch-level preconditions shared by all copy-step procedures. -/
structure Lemma32BatchCtxValid (w : ℕ) (D : Lemma32CopyStepData) (hdr : ℕ) : Prop where
  bip : D.G.toSimpleGraph.IsBipartite
  Δ_ge : 2 ≤ D.cfg.Δ
  Δ_le_m : D.cfg.Δ ≤ D.cfg.m
  u_match : D.G.IsMatching D.U
  u_nodup : D.uList.Nodup
  u_finset : D.uList.toFinset = D.U
  u_pos : 1 ≤ D.uList.length
  u_le_m : D.uList.length ≤ D.cfg.m
  α_in : D.α ∈ Finset.Icc 1 D.cfg.Δ
  β_in : D.β ∈ Finset.Icc 1 D.cfg.Δ
  αβ : D.α ≠ D.β
  baseAB : BaseABSpec D.G D.χ_base D.α D.β D.kBaseA D.baseABL
  baseAB_le_B : D.baseABL.length ≤ parBudget D.cfg.m D.cfg.Δ
  xs_len : D.xs.length = parCopies D.cfg.n * parMaxDraws D.cfg.m D.cfg.Δ
  j_lt : D.j < parCopies D.cfg.n
  tick_ge : 1 ≤ D.tick
  tick_lt : D.tick < parMaxTick D.cfg.m D.cfg.Δ
  wb : lemma32ParWordBound D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w
  scr_end : hdr + lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w

def lemma32StepWhileSpec (w stepCred KSetup KStep : ℕ) : Spec Lemma32CopyStepData where
  pre D args := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ),
    ⌜args = [bh, hdr, uArr, D.j, D.tick] ∧
      Lemma32BatchCtxValid w D hdr ∧
      D.S.phase = .whilePhase ∧ D.S.clock = D.tick ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick D.S D.χ D.ns⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S) *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j D.S *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base D.χ D.missL0 D.ns
  post D args ret := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ)
      (S' : CopySlotState D.G D.cfg.Δ D.α D.β) (χ' : Fin D.cfg.m → Option ℕ) (ns' : ℕ),
    ⌜args = [bh, hdr, uArr, D.j, D.tick] ∧ ret = 0 ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) S' χ' ns'⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S') *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j S' *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base χ' D.missL0 ns'

theorem lemma32StepWhile_meets {w : ℕ} {p : Program}
    {f fDrawEdge fWhileStep fWhileFinish stepCred KSetup KStep : ℕ}
    (hp : p.procs[f]? = some (lemma32StepWhile fDrawEdge fWhileStep fWhileFinish))
    (hDE : Meets w p fDrawEdge ((lemma32DrawEdgeSpec w).withCost fun D _ =>
      45 * tapeDrawSteps ⟨parTapeBase 0 D.m, D.drawPos, (D.j + 1) * parMaxDraws D.m D.Δ,
        D.lenU, 0, D.xs, D.tmpDraw⟩ + 130))
    (hWS : Meets w p fWhileStep ((alg1WhileStepSpec stepCred).withCost fun _ _ => 0))
    (hWF : Meets w p fWhileFinish ((lemma32WhileFinishSpec w).withCost fun _ _ => 110)) :
    Meets w p f ((lemma32StepWhileSpec w stepCred KSetup KStep).withCost fun _ _ => 0) := by
  sep_enter D with hCtx hph hclk hInv
  sep_words
  set r := parCopies D.cfg.n
  set B := parBudget D.cfg.m D.cfg.Δ
  set cap := parViewCap D.cfg.m D.cfg.Δ
  set maxDraws := parMaxDraws D.cfg.m D.cfg.Δ
  set endPos := (D.j + 1) * maxDraws
  set ctrlBase := parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyBase := parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyStride := copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ
  set baseV := parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ
  set viewStride := bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap
  set cb := copyBlockAddr copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j
  set vh := bipViewAddr baseV D.cfg.n D.cfg.m D.cfg.Δ cap D.j
  have hph_inv := hInv.phase_inv
  rw [hph] at hph_inv
  obtain ⟨hfl, htr0, hrem1, _, hclk_eq, hWInv, hwc, hcc_le⟩ := hph_inv
  have h256 : 256 < 2 ^ w := by have := hCtx.wb; unfold lemma32ParWordBound at this; omega
  have hhdr_len : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length).length = 20 := rfl
  have hslot_unfold : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j D.S =
      Assn.list (ctrlBase + 8 * D.j) [0, D.S.clock, D.S.drawPos, 0, 0, 0, D.S.tmpDraw, 0] *
      alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap 0 *
      copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
        (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m
        (none : Option (ForViewLiveState D.G D.cfg.Δ D.α D.β)) := by
    unfold copySlotMem copySlotCtrlList; rw [hph, hfl, htr0]; rfl
  sep_apply hslot_unfold.le
  set DE : Lemma32DrawEdgeData :=
    ⟨D.cfg.n, D.cfg.m, D.cfg.Δ, D.uList.length, D.mask, D.α, D.β, D.kBaseA, D.baseABL.length,
     D.xs, D.j, 0, D.S.clock, D.S.drawPos, 0, 0, 0, D.S.tmpDraw⟩
  have hDE_scr : hdr + lemma32ParScratchSize DE.n DE.m DE.Δ ≤ 2 ^ w := hCtx.scr_end
  have hDE_j : DE.j < parCopies DE.n := hCtx.j_lt
  have hDE_xs : DE.xs.length = parCopies DE.n * parMaxDraws DE.m DE.Δ := hCtx.xs_len
  have hDE_lo : DE.j * parMaxDraws DE.m DE.Δ ≤ DE.drawPos := hInv.draw_lo
  have hDE_hi : DE.drawPos ≤ (DE.j + 1) * parMaxDraws DE.m DE.Δ := hInv.draw_hi
  have hDE_lenU : 1 ≤ DE.lenU := hCtx.u_pos
  sep_step from DE
  cases hmod : tapeDrawModel D.xs endPos D.uList.length D.S.drawPos with
  | none =>
    have hds : tapeDrawSteps ⟨parTapeBase 0 D.cfg.m, D.S.drawPos, endPos, D.uList.length, 0, D.xs, D.S.tmpDraw⟩ =
        endPos - D.S.drawPos := by unfold tapeDrawSteps; dsimp only; rw [hmod]
    simp only [DE] at *
    rw [hmod] at *
    sep_step
    -- `exh = 1`: exhausted → `.failedPhase`!
    set S' : CopySlotState D.G D.cfg.Δ D.α D.β :=
      { D.S with phase := .failedPhase, clock := 0 }
    have hslot_repack :
        Assn.list (ctrlBase + 8 * D.j) [3, 0, D.S.drawPos, 0, 0, 0, D.S.tmpDraw, 0] *
        alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap 0 *
        copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
          (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m
          (none : Option (ForViewLiveState D.G D.cfg.Δ D.α D.β)) =
        copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j S' := by
      unfold copySlotMem copySlotCtrlList S'; dsimp only; rw [hfl, htr0]; rfl
    have hInv' : CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) S' D.χ D.ns :=
      ⟨hInv.draw_lo, hInv.draw_hi, hInv.pc_rem_le, hInv.ns_rem_le, hInv.phi_sub_U, ⟨hfl, rfl⟩⟩
    sep_apply hslot_repack.le
    sep_run
    have hpotS : 45 * (endPos - D.S.drawPos) + 420 ≤
        copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S := by
      unfold copySlotPot; rw [hph]; dsimp only
      have h1 : 420 ≤ (stepCred + 420) * D.S.remCap :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ hrem1)
      change 45 * ((D.j + 1) * parMaxDraws D.cfg.m D.cfg.Δ - D.S.drawPos) + 420 ≤ _
      omega
    have hpot' : copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S' = 0 := by
      unfold copySlotPot S'; rfl
    rw [hpot', hds]
    push_cast at hpotS ⊢
    linarith only [hpotS]
  | some vp =>
    rcases vp with ⟨idxVal, nextPos⟩
    have hdm := tapeDrawModel_spec D.xs endPos D.uList.length D.S.drawPos
    rw [hmod] at hdm
    obtain ⟨hgt, hle, _, hidx_lt, _⟩ := hdm
    have hds : tapeDrawSteps ⟨parTapeBase 0 D.cfg.m, D.S.drawPos, endPos, D.uList.length, 0, D.xs, D.S.tmpDraw⟩ =
        nextPos - D.S.drawPos := by unfold tapeDrawSteps; dsimp only; rw [hmod]
    simp only [DE] at *
    rw [hmod] at *
    sep_step
    -- `exh = 0`: read `e = uList[idxVal]`, run `fWhileStep` and `fWhileFinish`!
    have hscr' := hCtx.scr_end
    have hctrl_w : ctrlBase + 8 * D.j + 8 ≤ 2 ^ w := by
      have h1 : 8 * (D.j + 1) ≤ 8 * parCopies D.cfg.n := Nat.mul_le_mul_left 8 hCtx.j_lt
      unfold lemma32ParScratchSize at hscr'; dsimp only at hscr'
      unfold ctrlBase parCtrlBase parTapeBase; omega
    have hcb_end : cb + copyStride ≤ 2 ^ w := by
      have h1 : D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤
          parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by
        have hle' := Nat.mul_le_mul_right (copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ) hCtx.j_lt
        simpa only [Nat.succ_mul] using hle'
      unfold lemma32ParScratchSize at hscr'; dsimp only at hscr'
      change parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ +
        D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w
      unfold parCopyBase parCtrlBase parTapeBase; omega
    have hj_cs_w : D.j * copyStride < 2 ^ w := by
      have hpos : 0 < copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by unfold copyBlockStride; dsimp only; omega
      change D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w
      unfold cb copyBlockAddr at hcb_end; omega
    have hcb_w : copyBase + D.j * copyStride < 2 ^ w := by
      have hpos : 0 < copyStride := by unfold copyStride copyBlockStride; dsimp only; omega
      change cb < 2 ^ w; omega
    have hvh_w : baseV + D.j * viewStride < 2 ^ w := by
      have h1 : D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) +
          bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) ≤
          parCopies D.cfg.n * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) := by
        have hle' := Nat.mul_le_mul_right (bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ)) hCtx.j_lt
        simpa only [Nat.succ_mul] using hle'
      have hvs_pos : 0 < bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) := by unfold bipViewSpace; omega
      unfold lemma32ParScratchSize bipMultiViewSpace at hscr'; dsimp only at hscr'
      change parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ +
        D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) < 2 ^ w
      unfold parBaseV parCopyBase parCtrlBase parTapeBase; omega
    have hj_vs_w : D.j * viewStride < 2 ^ w := by
      change D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap < 2 ^ w
      change parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ + D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap < 2 ^ w at hvh_w
      omega
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hα hβ hctrlBase_1 hcopyBase_1 hcopyStride_1 hbaseV_1 hviewStride_1
    subst hα hβ hctrlBase_1 hcopyBase_1 hcopyStride_1 hbaseV_1 hviewStride_1
    sep_step; subst hctrl
    sep_step
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hidx
    subst idx
    have hu_len : (edgeNatList D.uList).length = D.uList.length := by simp [edgeNatList]
    sep_step
    set eEdge : Fin D.cfg.m := D.uList[idxVal]'hidx_lt
    have he_eq : e = eEdge.1 := by
      rw [he]; unfold edgeNatList; simp [eEdge]
    clear he; subst he_eq
    have he_mem_U : eEdge ∈ D.U := by
      rw [← hCtx.u_finset, List.mem_toFinset]; exact List.getElem_mem hidx_lt
    sep_step
    have hcb_eq : cb_1 = cb := hcb_1; clear hcb_1; subst hcb_eq
    sep_step
    have hvh_eq : vh_1 = vh := hvh_1; clear hvh_1; subst hvh_eq
    -- Read `remBefore := mem[cb + 9]` from `alg1CopyMem`
    have hcopy_hdr := alg1CopyMem_hdr_split cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap 0
    unfold alg1CopyHdr at hcopy_hdr
    sep_apply hcopy_hdr.le
    sep_step
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hremBefore
    subst hremBefore
    sep_apply hcopy_hdr.symm.le
    -- Split `stepCred * D.S.remCap` out of the current credit budget for `fWhileStep`!
    have hbv_wd :
        bipView vh (BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap) D.G D.χ_base D.χ D.missL0 D.ns =
        bipView vh ((BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap).withDims D.cfg.n D.cfg.m D.cfg.Δ)
          D.G D.χ_base D.χ D.missL0 D.ns := rfl
    sep_apply hbv_wd.le
    have hns_cap : D.ns + 4 * D.S.remCap ≤ (BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap).cap := by
      have := hInv.ns_rem_le
      change D.ns + 4 * D.S.remCap ≤ 32 * B; omega
    have hα_in := hCtx.α_in; have hβ_in := hCtx.β_in; have hαβ := hCtx.αβ
    have hU_m := hCtx.u_match
    sep_step from (⟨D.cfg, BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap,
        copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ, D.G, D.χ_base, D.χ, D.missL0, D.ns,
        D.U, D.S.phiL, D.S.cL, D.S.remCap, eEdge, D.α, D.β⟩ : Alg1WhileStepData)
      with hrem_lt hns_rem' hpc_rem' hwit
    sep_words
    have hphi'_nd : phiL'.Nodup := by assumption
    have hc'_nd : cL'.Nodup := by assumption
    -- Split `ctrl[0..1]` from `ctrl[2..7]` to call `fWhileFinish`!
    have hctrl_s2 : Assn.list (ctrlBase + 8 * D.j) [0, D.S.clock, nextPos, 0, 0, 0, idxVal, 0] =
        (ctrlBase + 8 * D.j ↦ 0) * (ctrlBase + 8 * D.j + 1 ↦ D.S.clock) *
        Assn.list (ctrlBase + 8 * D.j + 2) [nextPos, 0, 0, 0, idxVal, 0] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
    sep_apply hctrl_s2.le
    have hclk'_w : D.tick + (D.S.remCap - remCap') < 2 ^ w := by
      have h1 : D.tick < parMaxTick D.cfg.m D.cfg.Δ := hCtx.tick_lt
      have h2 : D.S.remCap ≤ parBudget D.cfg.m D.cfg.Δ := by have := hInv.pc_rem_le; omega
      have h3 : parBudget D.cfg.m D.cfg.Δ ≤ 34 * D.cfg.m + 1 := parBudget_le D.cfg.m D.cfg.Δ hCtx.Δ_ge
      have hwb := hCtx.wb; unfold lemma32ParWordBound at hwb
      have hm_sq := m_le_sq D.cfg.n D.cfg.m
      unfold parMaxTick at h1; omega
    have hprod_w : 10 * D.cfg.Δ * (phiL'.length + cL'.length) < 2 ^ w := by
      have h1 : phiL'.length + cL'.length ≤ parBudget D.cfg.m D.cfg.Δ := by have := hInv.pc_rem_le; omega
      have h2 : parBudget D.cfg.m D.cfg.Δ ≤ 34 * D.cfg.m + 1 := parBudget_le D.cfg.m D.cfg.Δ hCtx.Δ_ge
      have h3 : D.cfg.Δ ≤ D.cfg.m := hCtx.Δ_le_m
      have hwb := hCtx.wb; unfold lemma32ParWordBound at hwb
      have hmul : 10 * D.cfg.Δ * (phiL'.length + cL'.length) ≤ 10 * D.cfg.m * (34 * D.cfg.m + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 10 h3) (le_trans h1 h2)
      have hsq := ten_m_mul_le_sq D.cfg.n D.cfg.m
      omega
    have h10Δ_w : 10 * D.cfg.Δ < 2 ^ w := by
      have h3 : D.cfg.Δ ≤ D.cfg.m := hCtx.Δ_le_m
      have hwb := hCtx.wb; unfold lemma32ParWordBound at hwb
      have hm_sq := m_le_sq D.cfg.n D.cfg.m; omega
    have hpc_w : phiL'.length + cL'.length < 2 ^ w := by
      have h1 : phiL'.length + cL'.length ≤ parBudget D.cfg.m D.cfg.Δ := by have := hInv.pc_rem_le; omega
      have h2 : parBudget D.cfg.m D.cfg.Δ ≤ 34 * D.cfg.m + 1 := parBudget_le D.cfg.m D.cfg.Δ hCtx.Δ_ge
      have hwb := hCtx.wb; unfold lemma32ParWordBound at hwb
      have hm_sq := m_le_sq D.cfg.n D.cfg.m; omega
    set WF : Lemma32WhileFinishData :=
      ⟨D.cfg.n, D.cfg.m, D.cfg.Δ, D.G, D.uList.length, D.mask, D.α, D.β, D.kBaseA, D.baseABL.length,
       D.tick, D.S.remCap, trunc, phiL', cL', remCap', D.S.clock⟩
    sep_step from WF
    -- Construct updated `S'` and verify `CopySlotInv` at `D.tick + 1`!
    set S' : CopySlotState D.G D.cfg.Δ D.α D.β :=
      ⟨lemma32WhileFinishPhase WF, lemma32WhileFinishClock WF, nextPos,
       phiL', cL', remCap', trunc, idxVal, none⟩
    have hctrl_rejoin :
        (ctrlBase + 8 * D.j ↦ (lemma32WhileFinishPhase WF).code) *
        (ctrlBase + 8 * D.j + 1 ↦ lemma32WhileFinishClock WF) *
        Assn.list (ctrlBase + 8 * D.j + 2) [nextPos, 0, 0, 0, idxVal, 0] =
        Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList S') := by
      unfold copySlotCtrlList S'
      simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
    have hslot_rejoin :
        Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList S') *
        alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G phiL' cL' remCap' trunc *
        copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
          (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m
          (none : Option (ForViewLiveState D.G D.cfg.Δ D.α D.β)) =
        copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j S' := rfl
    have hbv_back :
        bipView vh ((BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap).withDims D.cfg.n D.cfg.m D.cfg.Δ)
          D.G D.χ_base χ_view' D.missL0 numSets' =
        bipView vh (BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap)
          D.G D.χ_base χ_view' D.missL0 numSets' := rfl
    sep_apply hctrl_rejoin.le
    sep_apply hslot_rejoin.le
    sep_apply hbv_back.le
    -- Build a `BipExtChoices` matching `hwit` to apply `whileStep_preserves_inv` and `whileStep_colorCount_ab_le`!
    obtain ⟨u0, v0, cu0, cv0, hv0, hforall⟩ := hwit
    have hch_ex : ∃ ch : BipExtChoices D.G D.cfg.Δ,
        eEdge ∉ D.S.phiL.toFinset ∪ D.S.cL.toFinset →
          (ch.orient eEdge).1.1 = u0 ∧ (ch.orient eEdge).2.1 = v0 ∧
          ch.pickMiss D.χ (ch.orient eEdge).1 = cu0 ∧
          ch.pickMiss D.χ (ch.orient eEdge).2 = cv0 := by
      classical
      obtain ⟨ch₀⟩ := exists_bipExtChoices D.G D.cfg.Δ
      by_cases hnot : eEdge ∉ D.S.phiL.toFinset ∪ D.S.cL.toFinset
      · obtain ⟨hu0, hv0', hends, hcu0, hcv0⟩ := hv0 hnot
        have hu_ne_v : (⟨u0, hu0⟩ : Fin D.cfg.n) ≠ ⟨v0, hv0'⟩ := by
          have hdiag := D.G.loopless eEdge (hCtx.u_match.1 he_mem_U)
          rw [hends, Sym2.mk_isDiag_iff] at hdiag; exact hdiag
        let orientFn : Fin D.cfg.m → Fin D.cfg.n × Fin D.cfg.n :=
          Function.update ch₀.orient eEdge (⟨u0, hu0⟩, ⟨v0, hv0'⟩)
        have hor_spec : ∀ f ∈ D.G.edges, D.G.ends f = s((orientFn f).1, (orientFn f).2) := by
          intro f hf; by_cases hfe : f = eEdge
          · subst hfe; simp [orientFn, hends]
          · simp [orientFn, Function.update_of_ne hfe]; exact ch₀.orient_spec f hf
        let pickFn : (Fin D.cfg.m → Option ℕ) → Fin D.cfg.n → ℕ := fun χ' x =>
          if χ' = D.χ ∧ x = ⟨u0, hu0⟩ then cu0
          else if χ' = D.χ ∧ x = ⟨v0, hv0'⟩ then cv0
          else ch₀.pickMiss χ' x
        have hpm_mem : ∀ χ' x, (D.G.miss D.cfg.Δ χ' x).Nonempty → pickFn χ' x ∈ D.G.miss D.cfg.Δ χ' x := by
          intro χ' x hne; dsimp only [pickFn]
          split_ifs with h1 h2
          · rw [h1.1, h1.2]; exact hcu0
          · rw [h2.1, h2.2]; exact hcv0
          · exact ch₀.pickMiss_mem χ' x hne
        refine ⟨⟨orientFn, hor_spec, pickFn, hpm_mem, ch₀.pickPhi, ch₀.pickPhi_mem⟩, fun _ => ?_⟩
        simp [orientFn, pickFn, Ne.symm hu_ne_v]
      · exact ⟨ch₀, fun h => absurd h hnot⟩
    obtain ⟨ch, hch⟩ := hch_ex
    have hws_res := hforall ch hch
    dsimp only [Alg1WhileStepData.toState] at hws_res
    set out := whileStep D.G D.cfg.Δ ch ⟨D.χ, D.S.phiL.toFinset, D.S.cL.toFinset, D.α, D.β⟩ eEdge
    -- Derive `CopySlotInv` for `S'` at `D.tick + 1`!
    have hInv' : CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) S' χ_view' numSets' := by
      have hpc' : phiL'.length + cL'.length + remCap' ≤ B := le_trans hpc_rem' hInv.pc_rem_le
      have hns' : numSets' + 4 * remCap' ≤ 4 * B := le_trans hns_rem' hInv.ns_rem_le
      have hphi_sub' : ∀ e ∈ phiL', e ∈ D.U := by
        by_cases hle_out : out.steps ≤ D.S.remCap
        · obtain ⟨_, _, _, hp_fin, _⟩ := hws_res.1 hle_out
          have hstep_inv := (whileStep_preserves_inv (ch := ch) (by omega) ‹D.G.maxDeg ≤ D.cfg.Δ›
            hCtx.u_match hCtx.α_in hCtx.β_in hCtx.αβ hWInv hwc he_mem_U).1
          intro e he
          have : e ∈ out.state.Φ := by rw [← hp_fin, List.mem_toFinset]; exact he
          exact hstep_inv.Phi_sub this
        · obtain ⟨_, _, _, hp_eq, _⟩ := hws_res.2 (by omega)
          rw [hp_eq]; exact hInv.phi_sub_U
      refine ⟨le_trans hInv.draw_lo (Nat.le_of_lt hgt), hle, hpc', hns', hphi_sub', ?_⟩
      by_cases hle_out : out.steps ≤ D.S.remCap
      · obtain ⟨htr_z, hrc'_eq, hχ'_eq, hp_fin, hc_fin⟩ := hws_res.1 hle_out
        have hstep_inv := (whileStep_preserves_inv (ch := ch) (by omega) ‹D.G.maxDeg ≤ D.cfg.Δ›
          hCtx.u_match hCtx.α_in hCtx.β_in hCtx.αβ hWInv hwc he_mem_U).1
        have hcc_step := whileStep_colorCount_ab_le D.G D.cfg.Δ ch
          ⟨D.χ, D.S.phiL.toFinset, D.S.cL.toFinset, D.α, D.β⟩ eEdge hCtx.αβ
        have hst'_eq : (⟨χ_view', phiL'.toFinset, cL'.toFinset, D.α, D.β⟩ : BipExtState (Fin D.cfg.m)) =
            out.state := by
          cases out_s : out.state with
          | mk χo Φo Co αo βo =>
            have hαo : αo = D.α := by
              have := whileStep_preserves_alpha_beta' D.G D.cfg.Δ ch
                ⟨D.χ, D.S.phiL.toFinset, D.S.cL.toFinset, D.α, D.β⟩ eEdge
              rw [out_s] at this; exact this.1
            have hβo : βo = D.β := by
              have := whileStep_preserves_alpha_beta' D.G D.cfg.Δ ch
                ⟨D.χ, D.S.phiL.toFinset, D.S.cL.toFinset, D.α, D.β⟩ eEdge
              rw [out_s] at this; exact this.2
            simp only [out_s] at hχ'_eq hp_fin hc_fin
            simp [hχ'_eq, hp_fin, hc_fin, hαo, hβo]
        have hWInv' : WhileInv D.G D.cfg.Δ D.U D.χ_base D.α D.β
            ⟨χ_view', phiL'.toFinset, cL'.toFinset, D.α, D.β⟩ := by
          rw [hst'_eq]; exact hstep_inv
        have hcc' : D.G.colorCount χ_view' D.α + D.G.colorCount χ_view' D.β ≤
            D.baseABL.length + (B - remCap') := by
          rw [hχ'_eq]
          have hcc_s : D.G.colorCount out.state.χ D.α + D.G.colorCount out.state.χ D.β ≤
              D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β + out.steps := hcc_step
          have hrem_le_B : D.S.remCap ≤ B := by have := hInv.pc_rem_le; omega
          have h1 : B - D.S.remCap + out.steps = B - remCap' := by omega
          omega
        have hU_card : D.U.card = D.uList.length := by
          rw [← hCtx.u_finset, List.toFinset_card_of_nodup hCtx.u_nodup]
        have hphi_card : phiL'.toFinset.card = phiL'.length := List.toFinset_card_of_nodup hphi'_nd
        have hc_card : cL'.toFinset.card = cL'.length := List.toFinset_card_of_nodup hc'_nd
        have hrem_le_B : D.S.remCap ≤ B := by have := hInv.pc_rem_le; omega
        have hclk_new : D.tick + (D.S.remCap - remCap') = 1 + (B - remCap') := by omega
        by_cases hdone_w : D.uList.length ≤ 10 * D.cfg.Δ * (phiL'.length + cL'.length)
        · have hph' : S'.phase = .forSetupPhase := by
            simp [S', lemma32WhileFinishPhase, WF, htr_z, hdone_w]
          have hcl' : S'.clock = 1 + (B - remCap') := by
            simp [S', lemma32WhileFinishClock, WF, htr_z, hdone_w, hclk_new]
          have hnot_wc : ¬ whileCond D.U D.cfg.Δ ⟨χ_view', phiL'.toFinset, cL'.toFinset, D.α, D.β⟩ := by
            unfold whileCond; dsimp only; rw [hU_card, hphi_card, hc_card]; omega
          rw [hph']
          exact ⟨rfl, htr_z, by rw [hcl']; omega, hcl', hWInv', hnot_wc, hcc'⟩
        · by_cases hrc0 : remCap' = 0
          · have hph' : S'.phase = .failedPhase := by
              simp [S', lemma32WhileFinishPhase, WF, htr_z, hdone_w, hrc0]
            have hcl' : S'.clock = 0 := by
              simp [S', lemma32WhileFinishClock, WF, htr_z, hdone_w, hrc0]
            rw [hph']; exact ⟨rfl, hcl'⟩
          · have hph' : S'.phase = .whilePhase := by
              simp [S', lemma32WhileFinishPhase, WF, htr_z, hdone_w, hrc0]
            have hcl' : S'.clock = 1 + (B - remCap') := by
              simp [S', lemma32WhileFinishClock, WF, htr_z, hdone_w, hrc0, hclk_new]
            have hwc' : whileCond D.U D.cfg.Δ ⟨χ_view', phiL'.toFinset, cL'.toFinset, D.α, D.β⟩ := by
              unfold whileCond; dsimp only; rw [hU_card, hphi_card, hc_card]; omega
            rw [hph']
            exact ⟨rfl, htr_z, show 1 ≤ remCap' by omega, by rw [hcl']; omega, hcl', hWInv', hwc', hcc'⟩
      · obtain ⟨htr_one, _, _, _, _⟩ := hws_res.2 (by omega)
        have hph' : S'.phase = .failedPhase := by
          simp [S', lemma32WhileFinishPhase, WF, htr_one]
        have hcl' : S'.clock = 0 := by
          simp [S', lemma32WhileFinishClock, WF, htr_one]
        rw [hph']; exact ⟨rfl, hcl'⟩
    -- Credit accounting: `stepCred * (D.S.remCap - remCap') + 420 + 45 * (nextPos - D.S.drawPos)` pays everything!
    have hpot_diff :
        45 * tapeDrawSteps ⟨parTapeBase 0 D.cfg.m, D.S.drawPos, endPos, D.uList.length, 0, D.xs, D.S.tmpDraw⟩ +
        stepCred * D.S.remCap + 400 +
        copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S' ≤
        copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S +
        stepCred * remCap' := by
      rw [hds]
      unfold copySlotPot
      rw [hph]
      have hrem_diff : 1 ≤ D.S.remCap - remCap' := by omega
      have hmul_sub : (stepCred + 420) * D.S.remCap =
          (stepCred + 420) * remCap' + (stepCred + 420) * (D.S.remCap - remCap') := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      have hmul_step : stepCred * D.S.remCap =
          stepCred * remCap' + stepCred * (D.S.remCap - remCap') := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      have h420 : 420 ≤ 420 * (D.S.remCap - remCap') := Nat.le_mul_of_pos_right 420 hrem_diff
      have hdist : (stepCred + 420) * (D.S.remCap - remCap') =
          stepCred * (D.S.remCap - remCap') + 420 * (D.S.remCap - remCap') := Nat.add_mul ..
      dsimp only [S', endPos, maxDraws] at *
      have htp_split : 45 * ((D.j + 1) * parMaxDraws D.cfg.m D.cfg.Δ - D.S.drawPos) =
          45 * (nextPos - D.S.drawPos) + 45 * ((D.j + 1) * parMaxDraws D.cfg.m D.cfg.Δ - nextPos) := by omega
      have htp_nn := Nat.zero_le (45 * ((D.j + 1) * parMaxDraws D.cfg.m D.cfg.Δ - nextPos))
      have hrem_nn := Nat.zero_le ((stepCred + 420) * remCap')
      have hsu_nn := Nat.zero_le (KSetup * ((6 * parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 380)
      have hfor_nn := Nat.zero_le (40 * parBudget D.cfg.m D.cfg.Δ +
        (KStep * (Nat.log 2 (max D.cfg.n 2) + 1) + 380) * (parBudget D.cfg.m D.cfg.Δ + 1))
      cases hS'p : lemma32WhileFinishPhase WF <;> dsimp only
      · linarith only [hmul_sub, hmul_step, h420, hdist, htp_split]
      · linarith only [hmul_sub, hmul_step, h420, hdist, htp_split, htp_nn, hrem_nn]
      · linarith only [hmul_sub, hmul_step, h420, hdist, htp_split, htp_nn, hrem_nn, hsu_nn, hfor_nn]
      · linarith only [hmul_sub, hmul_step, h420, hdist, htp_split, htp_nn, hrem_nn, hsu_nn, hfor_nn]
    sep_run
    push_cast at hpot_diff ⊢
    linarith only [hpot_diff]

/-! ### 6. Procedure 4: `lemma32StepForSetup` (initialize copy `j`'s private `PathUF` **for** loop) -/

/-- Initialize copy `j`'s private `PathUF` **for** loop via `fForViewSetup`, transitioning copy `j`
from `.forSetupPhase` to `.forPhase` and advancing `ctrl[1]` by `kAB` (`abSetup` model steps). -/
wram_def lemma32StepForSetup (fForViewSetup : ℕ) (bh, hdr, j, tick) {
  n := mem[hdr + 5]
  m := mem[hdr + 6]
  B := mem[hdr + 9]
  ctrlBase := mem[hdr + 14]
  copyBase := mem[hdr + 15]
  copyStride := mem[hdr + 16]
  baseV := mem[hdr + 17]
  viewStride := mem[hdr + 18]
  ctrl := ctrlBase + 8 * j
  cb := copyBase + j * copyStride
  vh := baseV + j * viewStride
  phiArr := mem[cb + 2]
  lenPhi := mem[cb + 7]
  vNode := cb + 16 + n + m + 4 * B
  forScr := vNode + n
  kAB := fForViewSetup(bh, vh, hdr, phiArr, lenPhi, vNode, forScr)
  mem[ctrl] := 2
  mem[ctrl + 1] := tick + kAB
  mem[ctrl + 3] := kAB
  mem[ctrl + 4] := lenPhi
  mem[ctrl + 5] := 0
  return 0
}

def lemma32StepForSetupSpec (w stepCred KSetup KStep : ℕ) : Spec Lemma32CopyStepData where
  pre D args := ⨆ (bh : ℕ) (hdr : ℕ),
    ⌜args = [bh, hdr, D.j, D.tick] ∧
      Lemma32BatchCtxValid w D hdr ∧
      D.S.phase = .forSetupPhase ∧ D.S.clock = D.tick ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick D.S D.χ D.ns⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S) *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j D.S *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base D.χ D.missL0 D.ns
  post D args ret := ⨆ (bh : ℕ) (hdr : ℕ) (S' : CopySlotState D.G D.cfg.Δ D.α D.β),
    ⌜args = [bh, hdr, D.j, D.tick] ∧ ret = 0 ∧
      S'.phase = .forPhase ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick S' D.χ D.ns⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S') *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j S' *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base D.χ D.missL0 D.ns

theorem lemma32StepForSetup_meets {w : ℕ} {p : Program}
    {f fForViewSetup stepCred KSetup KStep KPrep KInit : ℕ}
    (hKS : 2 * KPrep + KInit + 80 ≤ KSetup)
    (hp : p.procs[f]? = some (lemma32StepForSetup fForViewSetup))
    (hFVS : Meets w p fForViewSetup (alg1ForViewSetupSpec.withCost fun D _ =>
      KPrep * (D.baseABL.length + D.numSets +
        D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β + D.phiL.length + 1) +
      KInit * ((D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β +
        D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 80)) :
    Meets w p f ((lemma32StepForSetupSpec w stepCred KSetup KStep).withCost fun _ _ => 0) := by
  sep_enter D with hCtx hph hclk hInv
  set r := parCopies D.cfg.n
  set B := parBudget D.cfg.m D.cfg.Δ
  set cap := parViewCap D.cfg.m D.cfg.Δ
  set ctrlBase := parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyBase := parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyStride := copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ
  set baseV := parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ
  set viewStride := bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap
  set cb := copyBlockAddr copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j
  set vh := bipViewAddr baseV D.cfg.n D.cfg.m D.cfg.Δ cap D.j
  have hph_inv := hInv.phase_inv
  rw [hph] at hph_inv
  obtain ⟨hfl, htr0, _, hclk_eq, hWInv, hnot_wc, hcc_le⟩ := hph_inv
  have hslot_unfold : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j D.S =
      Assn.list (ctrlBase + 8 * D.j) [1, D.S.clock, D.S.drawPos, 0, 0, 0, D.S.tmpDraw, 0] *
      alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap 0 *
      Assn.free (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n *
      Assn.free (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) (alg1ForScratchSize D.cfg.m) := by
    unfold copySlotMem copySlotCtrlList copySlotForMem; rw [hph, hfl, htr0]; dsimp only [CopyPhase.code]; ac_rfl
  sep_apply hslot_unfold.le
  sep_words
  have hphi_nd : D.S.phiL.Nodup := by assumption
  have hhdr_len : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length).length = 20 := rfl
  have hscr' := hCtx.scr_end
  have hctrl_w : ctrlBase + 8 * D.j + 8 ≤ 2 ^ w := by
    have h1 : 8 * (D.j + 1) ≤ 8 * parCopies D.cfg.n := Nat.mul_le_mul_left 8 hCtx.j_lt
    unfold lemma32ParScratchSize at hscr'; dsimp only at hscr'
    unfold ctrlBase parCtrlBase parTapeBase; omega
  have hcb_end : cb + copyStride ≤ 2 ^ w := by
    have h1 : D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤
        parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by
      have hle' := Nat.mul_le_mul_right (copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ) hCtx.j_lt
      simpa only [Nat.succ_mul] using hle'
    unfold lemma32ParScratchSize at hscr'; dsimp only at hscr'
    change parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ +
      D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w
    unfold parCopyBase parCtrlBase parTapeBase; omega
  have hj_cs_w : D.j * copyStride < 2 ^ w := by
    have hpos : 0 < copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by unfold copyBlockStride; dsimp only; omega
    change D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w
    unfold cb copyBlockAddr at hcb_end; omega
  have hcb_w : copyBase + D.j * copyStride < 2 ^ w := by
    have hpos : 0 < copyStride := by unfold copyStride copyBlockStride; dsimp only; omega
    change cb < 2 ^ w; omega
  have hvh_w : baseV + D.j * viewStride < 2 ^ w := by
    have h1 : D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) +
        bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) ≤
        parCopies D.cfg.n * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) := by
      have hle' := Nat.mul_le_mul_right (bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ)) hCtx.j_lt
      simpa only [Nat.succ_mul] using hle'
    have hvs_pos : 0 < bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) := by unfold bipViewSpace; omega
    unfold lemma32ParScratchSize bipMultiViewSpace at hscr'; dsimp only at hscr'
    change parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ +
      D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) < 2 ^ w
    unfold parBaseV parCopyBase parCtrlBase parTapeBase; omega
  have hj_vs_w : D.j * viewStride < 2 ^ w := by
    change D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap < 2 ^ w
    change parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ + D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap < 2 ^ w at hvh_w
    omega
  have hvNode_w : cb + 16 + D.cfg.n + D.cfg.m + 4 * B < 2 ^ w := by
    have hcs : copyStride = 2 * D.cfg.n + 28 * D.cfg.m + 4 * B + 20 := rfl; omega
  have hforScr_w : copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ + D.cfg.n < 2 ^ w := by
    have hcs : copyStride = 2 * D.cfg.n + 28 * D.cfg.m + 4 * B + 20 := rfl
    unfold copyBlockVNode; omega
  -- Read header fields
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hn hm hB_1 hctrlBase_1 hcopyBase_1 hcopyStride_1 hbaseV_1 hviewStride_1
  subst hn hm hB_1 hctrlBase_1 hcopyBase_1 hcopyStride_1 hbaseV_1 hviewStride_1
  sep_step; subst hctrl
  sep_step; have hcb_eq : cb_1 = cb := hcb_1; clear hcb_1; subst hcb_eq
  sep_step; have hvh_eq : vh_1 = vh := hvh_1; clear hvh_1; subst hvh_eq
  -- Split `alg1CopyMem` into header + `phiArr` prefix + opaque tail `alg1CopyRestNoPhi`!
  have hcopy_split :=
    alg1CopyMem_hdr_phi_split cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap 0
  unfold alg1CopyHdr at hcopy_split
  sep_apply hcopy_split.le
  sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hphiArr hlenPhi
  subst hphiArr hlenPhi
  sep_step; have hvN_eq : vNode = copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ := hvNode; clear hvNode; subst hvN_eq
  sep_step
  have hfS_eq : forScr = copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ := by
    rw [hforScr]; unfold copyBlockForScr copyBlockVNode; omega
  clear hforScr; subst hfS_eq
  -- Split `parBatchHdr` into `abInfo = hdr[0..4]` + `hdr[5..19]`!
  sep_apply (parBatchHdr_split_abInfo hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length).le
  have hbv_wd :
      bipView vh (BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap) D.G D.χ_base D.χ D.missL0 D.ns =
      bipView vh ((BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap).withDims D.cfg.n D.cfg.m D.cfg.Δ)
        D.G D.χ_base D.χ D.missL0 D.ns := rfl
  sep_apply hbv_wd.le
  set stMid : BipExtState (Fin D.cfg.m) := ⟨D.χ, D.S.phiL.toFinset, D.S.cL.toFinset, D.α, D.β⟩
  have henl_len : (edgeNatList D.S.phiL).length = D.S.phiL.length := by simp [edgeNatList]
  have henl_nd : (edgeNatList D.S.phiL).Nodup :=
    List.Nodup.map (fun _ _ h => Fin.ext h) hphi_nd
  have henl_mem : ∀ e ∈ edgeNatList D.S.phiL, ∃ he : e < D.cfg.m, ⟨e, he⟩ ∈ stMid.Φ ∧ stMid.χ ⟨e, he⟩ = none := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have hf_phi : f ∈ stMid.Φ := List.mem_toFinset.mpr hf
    have hf_U : f ∈ D.U := hWInv.Phi_sub hf_phi
    have hf_notC : f ∉ stMid.C := Finset.disjoint_left.mp hWInv.disjoint hf_phi
    have hf_none : stMid.χ f = none := by
      by_contra hne; exact hf_notC ((hWInv.C_eq f hf_U).mp hne)
    exact ⟨f.2, hf_phi, hf_none⟩
  have henl_surj : ∀ e ∈ stMid.Φ, e.1 ∈ edgeNatList D.S.phiL := by
    intro e he; exact List.mem_map.mpr ⟨e, List.mem_toFinset.mp he, rfl⟩
  have hbip := hCtx.bip; have hU_m := hCtx.u_match
  have hα_in := hCtx.α_in; have hβ_in := hCtx.β_in; have hαβ := hCtx.αβ
  have hBase := hCtx.baseAB
  sep_step from (⟨D.cfg, BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap, D.G, D.χ_base,
      D.missL0, D.ns, stMid, D.U, parBaseAB hdr, D.kBaseA, D.baseABL, edgeNatList D.S.phiL⟩ :
      Alg1ForViewSetupData)
    with _ hLkPhi hLfSt hLidx hFLI hLkAB
  -- Rejoin `parBatchHdr`, `alg1CopyMem`, and `bipView`!
  sep_apply (parBatchHdr_split_abInfo hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length).symm.le
  sep_apply hcopy_split.symm.le
  sep_apply hbv_wd.symm.le
  -- Bound `kAB ≤ 2 * B` and `tick + kAB < 2 ^ w`!
  have hkAB_eq : kAB = D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β := hkAB
  have hLkAB_eq : L.kAB = kAB := by rw [hLkAB, hkAB]
  have hkAB_le : kAB ≤ 2 * B := by
    have hbaseB := hCtx.baseAB_le_B
    have hsub_le : B - D.S.remCap ≤ B := Nat.sub_le B D.S.remCap
    omega
  have hclk'_w : D.tick + kAB < 2 ^ w := by
    have h1 : D.tick < parMaxTick D.cfg.m D.cfg.Δ := hCtx.tick_lt
    have h2 : parBudget D.cfg.m D.cfg.Δ ≤ 34 * D.cfg.m + 1 := parBudget_le D.cfg.m D.cfg.Δ hCtx.Δ_ge
    have hwb := hCtx.wb; unfold lemma32ParWordBound at hwb
    have hm_sq := m_le_sq D.cfg.n D.cfg.m
    unfold parMaxTick at h1; omega
  -- Split `ctrl` into 8 cells, write `ctrl[0, 1, 3, 4, 5]`, and fold into `copySlotMem` for `S'`!
  have hctrl_cells : Assn.list (ctrlBase + 8 * D.j) [1, D.S.clock, D.S.drawPos, 0, 0, 0, D.S.tmpDraw, 0] =
      (ctrlBase + 8 * D.j ↦ 1) * (ctrlBase + 8 * D.j + 1 ↦ D.S.clock) *
      (ctrlBase + 8 * D.j + 2 ↦ D.S.drawPos) * (ctrlBase + 8 * D.j + 3 ↦ 0) *
      (ctrlBase + 8 * D.j + 4 ↦ 0) * (ctrlBase + 8 * D.j + 5 ↦ 0) *
      (ctrlBase + 8 * D.j + 6 ↦ D.S.tmpDraw) * (ctrlBase + 8 * D.j + 7 ↦ 0) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
  sep_apply hctrl_cells.le
  sep_step; sep_step; sep_step; sep_step; sep_step
  set S' : CopySlotState D.G D.cfg.Δ D.α D.β :=
    { D.S with phase := .forPhase, clock := D.tick + kAB, forLive := some L }
  have hctrl_fold :
      (ctrlBase + 8 * D.j ↦ 2) * (ctrlBase + 8 * D.j + 1 ↦ D.tick + kAB) *
      (ctrlBase + 8 * D.j + 2 ↦ D.S.drawPos) * (ctrlBase + 8 * D.j + 3 ↦ kAB) *
      (ctrlBase + 8 * D.j + 4 ↦ D.S.phiL.length) * (ctrlBase + 8 * D.j + 5 ↦ 0) *
      (ctrlBase + 8 * D.j + 6 ↦ D.S.tmpDraw) * (ctrlBase + 8 * D.j + 7 ↦ 0) =
      Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList S') := by
    unfold copySlotCtrlList S'; dsimp only
    rw [hLkAB_eq, hLkPhi, henl_len, hLidx]
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc, CopyPhase.code]
  have hslot_repack :
      Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList S') *
      alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap 0 *
      alg1ForViewLiveMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
        (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m L =
      copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j S' := by
    unfold copySlotMem copySlotForMem S'; dsimp only; rw [htr0]
  sep_apply hctrl_fold.le
  sep_apply hslot_repack.le
  have hInv' : CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick S' D.χ D.ns := by
    refine ⟨hInv.draw_lo, hInv.draw_hi, hInv.pc_rem_le, hInv.ns_rem_le, hInv.phi_sub_U, ?_⟩
    dsimp only [S']
    refine ⟨L, rfl, htr0, by omega, ?_, ?_, ?_, ?_, ?_, hWInv, hnot_wc, hFLI, ?_⟩
    · rw [hLfSt, hLkAB_eq]; dsimp [initForLoopState]; omega
    · rw [hLkAB_eq]; exact hkAB_eq
    · rw [hLkPhi, henl_len]
    · rw [hLkAB_eq]; exact hkAB_le
    · have hsum : L.kAB + L.kPhi = L.M.K := hFLI.pufInv.sum_eq
      have hphi_B : D.S.phiL.length ≤ B := by have := hInv.pc_rem_le; omega
      rw [hLkAB_eq, hLkPhi, henl_len] at hsum; omega
    · rw [hLfSt, hLkPhi, henl_len]; dsimp [initForLoopState, stMid]
      rw [List.toFinset_card_of_nodup hphi_nd]; omega
  -- Credit accounting: `setupPot` pays `fForViewSetup` + overhead, `forFullPot` ≥ new `forPhase` pot!
  have hpot_ok :
      KPrep * (D.baseABL.length + D.ns +
        D.G.colorCount stMid.χ stMid.α + D.G.colorCount stMid.χ stMid.β + (edgeNatList D.S.phiL).length + 1) +
      KInit * ((D.G.colorCount stMid.χ stMid.α + D.G.colorCount stMid.χ stMid.β +
        (edgeNatList D.S.phiL).length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 80 + 280 +
      copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S' ≤
      copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S := by
    set lg := Nat.log 2 (max D.cfg.n 2) + 1
    have hlg : 1 ≤ lg := by omega
    have hphi_B : D.S.phiL.length ≤ B := by have := hInv.pc_rem_le; omega
    have hns_B : D.ns ≤ 4 * B := by have := hInv.ns_rem_le; omega
    have hbase_B : D.baseABL.length ≤ B := hCtx.baseAB_le_B
    have h1 : D.baseABL.length + D.ns + kAB + D.S.phiL.length + 1 ≤ 2 * ((6 * B + 1) * lg) := by
      have h1a : D.baseABL.length + D.ns + kAB + D.S.phiL.length + 1 ≤ 2 * (6 * B + 1) := by omega
      have h1b : 2 * (6 * B + 1) ≤ 2 * ((6 * B + 1) * lg) :=
        Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hlg)
      omega
    have h2 : (kAB + D.S.phiL.length + 1) * lg ≤ (6 * B + 1) * lg :=
      Nat.mul_le_mul_right lg (by omega)
    have hK1 : KPrep * (D.baseABL.length + D.ns + kAB + D.S.phiL.length + 1) ≤
        2 * KPrep * ((6 * B + 1) * lg) := by
      calc KPrep * (D.baseABL.length + D.ns + kAB + D.S.phiL.length + 1)
          ≤ KPrep * (2 * ((6 * B + 1) * lg)) := Nat.mul_le_mul_left KPrep h1
        _ = 2 * KPrep * ((6 * B + 1) * lg) := by ring
    have hK2 : KInit * ((kAB + D.S.phiL.length + 1) * lg) ≤ KInit * ((6 * B + 1) * lg) :=
      Nat.mul_le_mul_left KInit h2
    have h80_le : 80 ≤ 80 * ((6 * B + 1) * lg) := Nat.le_mul_of_pos_right 80 (Nat.mul_pos (by omega) hlg)
    have hKS_mul : 2 * KPrep * ((6 * B + 1) * lg) + KInit * ((6 * B + 1) * lg) +
        80 * ((6 * B + 1) * lg) ≤ KSetup * ((6 * B + 1) * lg) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ hKS
    have hfor_le : 40 * (L.kPhi - L.forIdx) + (KStep * lg + 380) * (L.kPhi - L.fSt.steps + 1) ≤
        40 * B + (KStep * lg + 380) * (B + 1) := by
      have ha : 40 * (L.kPhi - L.forIdx) ≤ 40 * B := by rw [hLkPhi, henl_len]; omega
      have hb : (KStep * lg + 380) * (L.kPhi - L.fSt.steps + 1) ≤ (KStep * lg + 380) * (B + 1) :=
        Nat.mul_le_mul_left _ (by rw [hLkPhi, henl_len]; omega)
      linarith only [ha, hb]
    unfold copySlotPot
    rw [hph]
    dsimp only [S']
    have hcc_eq : D.G.colorCount stMid.χ stMid.α + D.G.colorCount stMid.χ stMid.β = kAB := hkAB_eq.symm
    have hcc_eq' : D.baseABL.length + D.ns + D.G.colorCount stMid.χ stMid.α + D.G.colorCount stMid.χ stMid.β +
        D.S.phiL.length + 1 = D.baseABL.length + D.ns + kAB + D.S.phiL.length + 1 := by omega
    rw [henl_len, hcc_eq', hcc_eq]
    change KPrep * (D.baseABL.length + D.ns + kAB + D.S.phiL.length + 1) +
      KInit * ((kAB + D.S.phiL.length + 1) * lg) + 80 + 280 +
      (40 * (L.kPhi - L.forIdx) + (KStep * lg + 380) * (L.kPhi - L.fSt.steps + 1)) ≤
      KSetup * ((6 * B + 1) * lg) + 380 + (40 * B + (KStep * lg + 380) * (B + 1))
    linarith only [hK1, hK2, h80_le, hKS_mul, hfor_le]
  sep_run

/-! ### 7. Procedure 5: `lemma32StepFor` (one **for** tick on copy `j`) -/

/-- Advance copy `j`'s private `PathUF` **for** loop by one `forLoopStep` via `fForViewStep`.
Returns `1` iff copy `j` finished (`Φ' = ∅` at `tick = totalSteps`), else advances `ctrl[1]` to
`tick + 1` and returns `0`. -/
wram_def lemma32StepFor (fForViewStep : ℕ) (hdr, j, tick) {
  n := mem[hdr + 5]
  m := mem[hdr + 6]
  B := mem[hdr + 9]
  ctrlBase := mem[hdr + 14]
  copyBase := mem[hdr + 15]
  copyStride := mem[hdr + 16]
  ctrl := ctrlBase + 8 * j
  kAB := mem[ctrl + 3]
  kPhi := mem[ctrl + 4]
  forIdx := mem[ctrl + 5]
  cb := copyBase + j * copyStride
  forScr := cb + 16 + 2 * n + m + 4 * B
  res := fForViewStep(m, forScr, kAB, kPhi, forIdx)
  if res == kPhi {
    mem[ctrl + 5] := kPhi
    return 1
  } else {
    mem[ctrl + 5] := res + 1
    mem[ctrl + 1] := tick + 1
    return 0
  }
}

def lemma32StepForSpec (w stepCred KSetup KStep : ℕ) : Spec Lemma32CopyStepData where
  pre D args := ⨆ (hdr : ℕ),
    ⌜args = [hdr, D.j, D.tick] ∧
      Lemma32BatchCtxValid w D hdr ∧
      D.S.phase = .forPhase ∧ D.S.clock = D.tick ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick D.S D.χ D.ns⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S) *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j D.S
  post D args ret := ⨆ (hdr : ℕ) (S' : CopySlotState D.G D.cfg.Δ D.α D.β),
    ⌜args = [hdr, D.j, D.tick] ∧ (ret = 0 ∨ ret = 1) ∧
      S'.phase = .forPhase ∧
      (ret = 0 → CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) S' D.χ D.ns) ∧
      (ret = 1 → CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick S' D.χ D.ns ∧
        S'.clock = D.tick ∧
        ∃ L', S'.forLive = some L' ∧ L'.fSt.Φ' = ∅ ∧
          ForViewLiveInv D.G D.cfg.Δ D.α D.β S'.phiL.toFinset D.χ L' ∧
          D.ns + 4 * L'.M.K ≤ parViewCap D.cfg.m D.cfg.Δ)⌝ *
    $ (if ret = 1 then 0 else copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S') *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j S'

theorem lemma32StepFor_meets {w : ℕ} {p : Program}
    {f fForViewStep stepCred KSetup KStep : ℕ}
    (hp : p.procs[f]? = some (lemma32StepFor fForViewStep))
    (hFVS : Meets w p fForViewStep (alg1ForViewStepSpec.withCost fun D _ =>
      40 * (firstActiveFrom D.L.act D.L.kPhi D.L.forIdx - D.L.forIdx) +
      KStep * (Nat.log 2 (max D.n 2) + 1) + 220)) :
    Meets w p f ((lemma32StepForSpec w stepCred KSetup KStep).withCost fun _ _ => 0) := by
  sep_enter D with hCtx hph hclk hInv
  set r := parCopies D.cfg.n
  set B := parBudget D.cfg.m D.cfg.Δ
  set ctrlBase := parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyBase := parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyStride := copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ
  set cb := copyBlockAddr copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j
  have hph_inv := hInv.phase_inv
  rw [hph] at hph_inv
  obtain ⟨L, hfl, htr0, _, hclk_eq, hkAB_eq, hkPhi_eq, hkAB_le, hK_le, hWInv, hnot_wc, hFLI, hsteps_card⟩ := hph_inv
  have hslot_unfold : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j D.S =
      Assn.list (ctrlBase + 8 * D.j) [2, D.S.clock, D.S.drawPos, L.kAB, L.kPhi, L.forIdx, D.S.tmpDraw, 0] *
      alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap 0 *
      alg1ForViewLiveMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
        (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m L := by
    unfold copySlotMem copySlotCtrlList copySlotForMem; rw [hph, hfl, htr0]; rfl
  sep_apply hslot_unfold.le
  sep_words
  have hhdr_len : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length).length = 20 := rfl
  have hscr' := hCtx.scr_end
  have hctrl_w : ctrlBase + 8 * D.j + 8 ≤ 2 ^ w := by
    have h1 : 8 * (D.j + 1) ≤ 8 * r := Nat.mul_le_mul_left 8 hCtx.j_lt
    unfold lemma32ParScratchSize at hscr'; dsimp only at hscr'
    unfold ctrlBase parCtrlBase parTapeBase; omega
  have hcb_end : cb + copyStride ≤ 2 ^ w := by
    have h1 : D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤
        parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by
      have hle' := Nat.mul_le_mul_right (copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ) hCtx.j_lt
      simpa only [Nat.succ_mul] using hle'
    unfold lemma32ParScratchSize at hscr'; dsimp only at hscr'
    change parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ +
      D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w
    unfold parCopyBase parCtrlBase parTapeBase; omega
  have hj_cs_w : D.j * copyStride < 2 ^ w := by
    have hpos : 0 < copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by unfold copyBlockStride; dsimp only; omega
    change D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w
    unfold cb copyBlockAddr at hcb_end; omega
  have hcb_w : copyBase + D.j * copyStride < 2 ^ w := by
    have hpos : 0 < copyStride := by unfold copyStride copyBlockStride; dsimp only; omega
    change cb < 2 ^ w; omega
  have hforScr_w : cb + 16 + 2 * D.cfg.n + D.cfg.m + 4 * B < 2 ^ w := by
    have hcs : copyStride = 2 * D.cfg.n + 28 * D.cfg.m + 4 * B + 20 := rfl; omega
  have hctrl_cells :
      Assn.list (ctrlBase + 8 * D.j) [2, D.S.clock, D.S.drawPos, L.kAB, L.kPhi, L.forIdx, D.S.tmpDraw, 0] =
      (ctrlBase + 8 * D.j ↦ 2) * (ctrlBase + 8 * D.j + 1 ↦ D.S.clock) *
      (ctrlBase + 8 * D.j + 2 ↦ D.S.drawPos) * (ctrlBase + 8 * D.j + 3 ↦ L.kAB) *
      (ctrlBase + 8 * D.j + 4 ↦ L.kPhi) * (ctrlBase + 8 * D.j + 5 ↦ L.forIdx) *
      (ctrlBase + 8 * D.j + 6 ↦ D.S.tmpDraw) * (ctrlBase + 8 * D.j + 7 ↦ 0) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
  sep_apply hctrl_cells.le
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hn hm hB_1 hctrlBase_1 hcopyBase_1 hcopyStride_1
  subst hn hm hB_1 hctrlBase_1 hcopyBase_1 hcopyStride_1
  sep_step; subst hctrl
  sep_step; subst hkAB
  sep_step; subst hkPhi
  sep_step; subst hforIdx
  sep_step; have hcb_eq : cb_1 = cb := hcb_1; clear hcb_1; subst hcb_eq
  sep_step; have hfS_eq : forScr = copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ := hforScr; clear hforScr; subst hfS_eq
  sep_step from (⟨D.cfg.n, D.cfg.m, D.cfg.Δ, D.α, D.β, D.G, D.S.phiL.toFinset, D.χ,
      copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ, L⟩ : Alg1ForViewStepData)
    with hLM' hLkAB' hLkPhi' hFLI' hlt_case heq_case hres_eq
  subst hres_eq
  have hres_le : firstActiveFrom L.act L.kPhi L.forIdx ≤ L.kPhi := firstActiveFrom_le ..
  have hres_ge : L.forIdx ≤ firstActiveFrom L.act L.kPhi L.forIdx := firstActiveFrom_ge _ _ _ hFLI.forIdx_le
  sep_step
  · -- `res == L.kPhi`: finished (`done = 1`)!
    obtain ⟨hidx', hfSt', hPhi_empty⟩ := heq_case hcond
    sep_step
    set S' : CopySlotState D.G D.cfg.Δ D.α D.β := { D.S with forLive := some L' }
    have hctrl_fold :
        (ctrlBase + 8 * D.j ↦ 2) * (ctrlBase + 8 * D.j + 1 ↦ D.S.clock) *
        (ctrlBase + 8 * D.j + 2 ↦ D.S.drawPos) * (ctrlBase + 8 * D.j + 3 ↦ L.kAB) *
        (ctrlBase + 8 * D.j + 4 ↦ L.kPhi) * (ctrlBase + 8 * D.j + 5 ↦ L.kPhi) *
        (ctrlBase + 8 * D.j + 6 ↦ D.S.tmpDraw) * (ctrlBase + 8 * D.j + 7 ↦ 0) =
        Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList S') := by
      unfold copySlotCtrlList S'; dsimp only
      rw [hph, hLkAB', hLkPhi', hidx']
      simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc, CopyPhase.code]
    have hslot_repack :
        Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList S') *
        alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap 0 *
        alg1ForViewLiveMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
          (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m L' =
        copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j S' := by
      unfold copySlotMem copySlotForMem S'; dsimp only; rw [htr0]
    sep_apply hctrl_fold.le
    sep_apply hslot_repack.le
    have hInv' : CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick S' D.χ D.ns := by
      refine ⟨hInv.draw_lo, hInv.draw_hi, hInv.pc_rem_le, hInv.ns_rem_le, hInv.phi_sub_U, ?_⟩
      dsimp only [S']; rw [hph]
      exact ⟨L', rfl, htr0, by omega, by rw [hLkAB', hfSt']; exact hclk_eq,
        by rw [hLkAB']; exact hkAB_eq, by rw [hLkPhi']; exact hkPhi_eq,
        by rw [hLkAB']; exact hkAB_le, by rw [hLM']; exact hK_le,
        hWInv, hnot_wc, hFLI', by rw [hfSt', hLkPhi']; exact hsteps_card⟩
    have hns_cap : D.ns + 4 * L'.M.K ≤ parViewCap D.cfg.m D.cfg.Δ := by
      have := hInv.ns_rem_le; rw [hLM']; unfold parViewCap; omega
    sep_run
    · have hpot_pay :
          40 * (firstActiveFrom L.act L.kPhi L.forIdx - L.forIdx) +
          KStep * (Nat.log 2 (max D.cfg.n 2) + 1) + 220 + 140 ≤
          copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S := by
        unfold copySlotPot; rw [hph, hfl]; dsimp only
        have h1 : 1 ≤ L.kPhi - L.fSt.steps + 1 := by omega
        have h2 := Nat.le_mul_of_pos_right (KStep * (Nat.log 2 (max D.cfg.n 2) + 1) + 380) h1
        have h3 : firstActiveFrom L.act L.kPhi L.forIdx - L.forIdx ≤ L.kPhi - L.forIdx := by omega
        omega
      simp only [ite_true]
      push_cast at hpot_pay ⊢
      linarith only [hpot_pay]
    · intro _; exact ⟨hInv', hclk, L', rfl, hPhi_empty, hFLI', hns_cap⟩
  · -- `res < L.kPhi`: executed 1 `forLoopStep`, advance `clock := tick + 1`, return `0`!
    have hres_lt : firstActiveFrom L.act L.kPhi L.forIdx < L.kPhi := by omega
    obtain ⟨hidx', hsteps', hfSt_step⟩ := hlt_case hres_lt
    have htick1_w : D.tick + 1 < 2 ^ w := by
      have h1 : D.tick < parMaxTick D.cfg.m D.cfg.Δ := hCtx.tick_lt
      have h2 : parBudget D.cfg.m D.cfg.Δ ≤ 34 * D.cfg.m + 1 := parBudget_le D.cfg.m D.cfg.Δ hCtx.Δ_ge
      have hwb := hCtx.wb; unfold lemma32ParWordBound at hwb
      have hm_sq := m_le_sq D.cfg.n D.cfg.m
      unfold parMaxTick at h1; omega
    have hsum_K : L.kAB + L.kPhi = L.M.K := hFLI.pufInv.sum_eq
    have hres1_w : firstActiveFrom L.act L.kPhi L.forIdx + 1 < 2 ^ w := by
      have hphi_m : L.kPhi ≤ D.cfg.m := by have := hFLI.K_le; omega
      have hwb := hCtx.wb; unfold lemma32ParWordBound at hwb
      have hm_sq := m_le_sq D.cfg.n D.cfg.m
      omega
    sep_step; sep_step
    set S' : CopySlotState D.G D.cfg.Δ D.α D.β :=
      { D.S with clock := D.tick + 1, forLive := some L' }
    have hctrl_fold :
        (ctrlBase + 8 * D.j ↦ 2) * (ctrlBase + 8 * D.j + 1 ↦ D.tick + 1) *
        (ctrlBase + 8 * D.j + 2 ↦ D.S.drawPos) * (ctrlBase + 8 * D.j + 3 ↦ L.kAB) *
        (ctrlBase + 8 * D.j + 4 ↦ L.kPhi) * (ctrlBase + 8 * D.j + 5 ↦ firstActiveFrom L.act L.kPhi L.forIdx + 1) *
        (ctrlBase + 8 * D.j + 6 ↦ D.S.tmpDraw) * (ctrlBase + 8 * D.j + 7 ↦ 0) =
        Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList S') := by
      unfold copySlotCtrlList S'; dsimp only
      rw [hph, hLkAB', hLkPhi', hidx']
      simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc, CopyPhase.code]
    have hslot_repack :
        Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList S') *
        alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap 0 *
        alg1ForViewLiveMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
          (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m L' =
        copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j S' := by
      unfold copySlotMem copySlotForMem S'; dsimp only; rw [htr0]
    sep_apply hctrl_fold.le
    sep_apply hslot_repack.le
    -- Prove `L.fSt.steps < L.kPhi` and `L'.fSt.steps + L'.fSt.Φ'.card ≤ L'.kPhi`!
    have hK_lt : L.kAB + firstActiveFrom L.act L.kPhi L.forIdx < L.M.K := by omega
    have hact1 : L.act.getD (firstActiveFrom L.act L.kPhi L.forIdx) 0 = 1 :=
      firstActiveFrom_active hres_lt
    have he_in : L.M.globE (L.kAB + firstActiveFrom L.act L.kPhi L.forIdx) hK_lt ∈ L.fSt.Φ' :=
      (hFLI.pufInv.actIff (firstActiveFrom L.act L.kPhi L.forIdx) hres_lt).1.mp hact1
    have hcard_pos : 1 ≤ L.fSt.Φ'.card := Finset.card_pos.mpr ⟨_, he_in⟩
    have hsteps_lt : L.fSt.steps < L.kPhi := by omega
    have hsteps_card' : L'.fSt.steps + L'.fSt.Φ'.card ≤ L'.kPhi := by
      rw [hfSt_step hK_lt, hLkPhi']
      have hpop := hFLI.pufInv.forInv.Phi'_popular _ he_in
      exact le_trans (forLoopStep_steps_add_card_le D.G D.cfg.Δ D.α D.β L.fSt he_in hpop) hsteps_card
    have hInv' : CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) S' D.χ D.ns := by
      refine ⟨hInv.draw_lo, hInv.draw_hi, hInv.pc_rem_le, hInv.ns_rem_le, hInv.phi_sub_U, ?_⟩
      dsimp only [S']; rw [hph]
      exact ⟨L', rfl, htr0, le_rfl, by rw [hLkAB', hsteps']; omega,
        by rw [hLkAB']; exact hkAB_eq, by rw [hLkPhi']; exact hkPhi_eq,
        by rw [hLkAB']; exact hkAB_le, by rw [hLM']; exact hK_le,
        hWInv, hnot_wc, hFLI', hsteps_card'⟩
    sep_run
    have hpot_pay :
        40 * (firstActiveFrom L.act L.kPhi L.forIdx - L.forIdx) +
        KStep * (Nat.log 2 (max D.cfg.n 2) + 1) + 220 + 140 +
        copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S' ≤
        copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S := by
      unfold copySlotPot; rw [hph, hfl]; dsimp only [S']
      rw [hLkPhi', hidx', hsteps']
      have h1 : L.kPhi - L.fSt.steps + 1 = (L.kPhi - (L.fSt.steps + 1) + 1) + 1 := by omega
      have hmul : (KStep * (Nat.log 2 (max D.cfg.n 2) + 1) + 380) * (L.kPhi - L.fSt.steps + 1) =
          (KStep * (Nat.log 2 (max D.cfg.n 2) + 1) + 380) * (L.kPhi - (L.fSt.steps + 1) + 1) +
          (KStep * (Nat.log 2 (max D.cfg.n 2) + 1) + 380) := by
        rw [h1, Nat.mul_add, Nat.mul_one]
      have h40 : 40 * (firstActiveFrom L.act L.kPhi L.forIdx - L.forIdx) +
          40 * (L.kPhi - (firstActiveFrom L.act L.kPhi L.forIdx + 1)) ≤
          40 * (L.kPhi - L.forIdx) := by omega
      omega
    push_cast at hpot_pay ⊢
    linarith only [hpot_pay]

/-! ### 8. Procedure 6: `lemma32AdvanceCopy` (unified single-tick dispatch for copy `j`) -/

/-- Advance copy `j` at virtual clock tick `tick`.
* If `ctrl[1] ≠ tick`: `O(1)` no-op returning `0`.
* If `ctrl[1] == tick`: dispatches to `fStepWhile` (phase 0), `fStepForSetup` (phase 1, falling
  through immediately to `fStepFor` if `kAB == 0`), or `fStepFor` (phase 2).
Returns `1` iff copy `j` completed its entire Algorithm 1 run at `tick = totalSteps`. -/
wram_def lemma32AdvanceCopy (fStepWhile fStepForSetup fStepFor : ℕ) (bh, hdr, uArr, j, tick) {
  ctrlBase := mem[hdr + 14]
  ctrl := ctrlBase + 8 * j
  clk := mem[ctrl + 1]
  if clk == tick {
    ph := mem[ctrl]
    if ph == 0 {
      r0 := fStepWhile(bh, hdr, uArr, j, tick)
      return 0
    } else {
      if ph == 1 {
        r0 := fStepForSetup(bh, hdr, j, tick)
        clk2 := mem[ctrl + 1]
        if clk2 == tick {
          done := fStepFor(hdr, j, tick)
          return done
        } else {
          return 0
        }
      } else {
        if ph == 2 {
          done := fStepFor(hdr, j, tick)
          return done
        } else {
          return 0
        }
      }
    }
  } else {
    return 0
  }
}

def lemma32AdvanceCopySpec (w stepCred KSetup KStep : ℕ) : Spec Lemma32CopyStepData where
  pre D args := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ),
    ⌜args = [bh, hdr, uArr, D.j, D.tick] ∧
      Lemma32BatchCtxValid w D hdr ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick D.S D.χ D.ns⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S) *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j D.S *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base D.χ D.missL0 D.ns
  post D args ret := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ)
      (S' : CopySlotState D.G D.cfg.Δ D.α D.β) (χ' : Fin D.cfg.m → Option ℕ) (ns' : ℕ),
    ⌜args = [bh, hdr, uArr, D.j, D.tick] ∧ (ret = 0 ∨ ret = 1) ∧
      (ret = 0 → CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) S' χ' ns') ∧
      (ret = 1 → CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick S' χ' ns' ∧
        S'.phase = .forPhase ∧ S'.clock = D.tick ∧
        ∃ L', S'.forLive = some L' ∧ L'.fSt.Φ' = ∅ ∧
          ForViewLiveInv D.G D.cfg.Δ D.α D.β S'.phiL.toFinset χ' L' ∧
          WhileInv D.G D.cfg.Δ D.U D.χ_base D.α D.β ⟨χ', S'.phiL.toFinset, S'.cL.toFinset, D.α, D.β⟩ ∧
          ¬ whileCond D.U D.cfg.Δ ⟨χ', S'.phiL.toFinset, S'.cL.toFinset, D.α, D.β⟩ ∧
          ns' + 4 * L'.M.K ≤ parViewCap D.cfg.m D.cfg.Δ)⌝ *
    $ (if ret = 1 then 0 else copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S') *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j S' *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base χ' D.missL0 ns'

theorem copySlotCtrlList_one {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    (S : CopySlotState G Δ α β) :
    (copySlotCtrlList S)[1]'(by rw [length_copySlotCtrlList]; omega) = S.clock := by
  rcases S with ⟨ph, cl, dp, phiL, cL, rc, tr, td, fl⟩
  cases fl <;> rfl

theorem lemma32AdvanceCopy_meets {w : ℕ} {p : Program}
    {f fStepWhile fStepForSetup fStepFor stepCred KSetup KStep : ℕ}
    (hp : p.procs[f]? = some (lemma32AdvanceCopy fStepWhile fStepForSetup fStepFor))
    (hSW : Meets w p fStepWhile ((lemma32StepWhileSpec w stepCred KSetup KStep).withCost fun _ _ => 0))
    (hFS : Meets w p fStepForSetup ((lemma32StepForSetupSpec w stepCred KSetup KStep).withCost fun _ _ => 0))
    (hSF : Meets w p fStepFor ((lemma32StepForSpec w stepCred KSetup KStep).withCost fun _ _ => 0)) :
    Meets w p f ((lemma32AdvanceCopySpec w stepCred KSetup KStep).withCost fun _ _ => 140) := by
  sep_enter D with hCtx hInv
  sep_words
  set ctrlBase := parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyBase := parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set cb := copyBlockAddr copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j
  have hhdr_len : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length).length = 20 := rfl
  have hctrl_len : (copySlotCtrlList D.S).length = 8 := length_copySlotCtrlList D.S
  have hctrl_w : ctrlBase + 8 * D.j + 8 ≤ 2 ^ w := by
    have hscr' := hCtx.scr_end
    have h1 : 8 * (D.j + 1) ≤ 8 * parCopies D.cfg.n := Nat.mul_le_mul_left 8 hCtx.j_lt
    unfold lemma32ParScratchSize at hscr'; dsimp only at hscr'
    unfold ctrlBase parCtrlBase parTapeBase; omega
  have hslot_unfold : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j D.S =
      Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList D.S) *
      alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap D.S.trunc *
      copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
        (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.S.forLive := rfl
  sep_apply hslot_unfold.le
  sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hctrlBase_1
  subst hctrlBase_1
  sep_step; subst hctrl
  sep_step
  rw [copySlotCtrlList_one] at hclk
  subst hclk
  sep_step
  · -- `D.S.clock = D.tick`
    sep_step
    rw [copySlotCtrlList_zero] at hph
    subst hph
    sep_apply hslot_unfold.symm.le
    sep_step
    · -- `ph == 0` (`.whilePhase`)
      have hph0 : D.S.phase = .whilePhase := by
        cases h : D.S.phase <;> simp [h, CopyPhase.code] at hcond_1; rfl
      sep_step from D with hInv'
      sep_run
    · sep_step
      · -- `ph == 1` (`.forSetupPhase`)
        have hph1 : D.S.phase = .forSetupPhase := by
          cases h : D.S.phase <;> simp [h, CopyPhase.code] at hcond_2; rfl
        sep_step from D with hph' hInv'
        have hslot_u' : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j S' =
            Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList S') *
            alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G S'.phiL S'.cL S'.remCap S'.trunc *
            copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
              (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m S'.forLive := rfl
        have hctrl_len' : (copySlotCtrlList S').length = 8 := length_copySlotCtrlList S'
        sep_apply hslot_u'.le
        sep_step
        rw [copySlotCtrlList_one] at hclk2
        subst hclk2
        sep_apply hslot_u'.symm.le
        sep_step
        · -- `S'.clock = D.tick` (`kAB = 0`): immediately run `fStepFor`!
          set D' : Lemma32CopyStepData := { D with S := S' }
          have hCtx' : Lemma32BatchCtxValid w D' hdr :=
            ⟨hCtx.bip, hCtx.Δ_ge, hCtx.Δ_le_m, hCtx.u_match, hCtx.u_nodup, hCtx.u_finset,
             hCtx.u_pos, hCtx.u_le_m, hCtx.α_in, hCtx.β_in, hCtx.αβ, hCtx.baseAB,
             hCtx.baseAB_le_B, hCtx.xs_len, hCtx.j_lt, hCtx.tick_ge, hCtx.tick_lt,
             hCtx.wb, hCtx.scr_end⟩
          sep_step from D' with hret01 hph'' hret0 hret1
          have hD'S : D'.S = S' := rfl
          have hD'p : copySlotPot stepCred KSetup KStep D'.cfg.n D'.cfg.m D'.cfg.Δ D'.j D'.S =
              copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S' := rfl
          have hD'p1 : copySlotPot stepCred KSetup KStep D'.cfg.n D'.cfg.m D'.cfg.Δ D'.j S'_1 =
              copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S'_1 := rfl
          sep_run
          intro hr1
          obtain ⟨hInv1, hcl1, L', hfl', hPhi0, hFLI', hns'⟩ := hret1 hr1
          have hpi := hInv1.phase_inv
          rw [hph''] at hpi
          obtain ⟨L0, hfl0, _, _, _, _, _, _, _, hWInv0, hnot0, _, _⟩ := hpi
          exact ⟨hInv1, hph'', hcl1, L', hfl', hPhi0, hFLI', hWInv0, hnot0, hns'⟩
        · -- `S'.clock ≠ D.tick` (`kAB > 0`): wait for future tick!
          have hInv_next : CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) S' D.χ D.ns :=
            hInv'.step_tick hcond_3
          sep_run
      · sep_step
        · -- `ph == 2` (`.forPhase`)
          have hph2 : D.S.phase = .forPhase := by
            cases h : D.S.phase <;> simp [h, CopyPhase.code] at hcond_3; rfl
          sep_step from D with hret01 hph'' hret0 hret1
          sep_run
          intro hr1
          obtain ⟨hInv1, hcl1, L', hfl', hPhi0, hFLI', hns'⟩ := hret1 hr1
          have hpi := hInv1.phase_inv
          rw [hph''] at hpi
          obtain ⟨L0, hfl0, _, _, _, _, _, _, _, hWInv0, hnot0, _, _⟩ := hpi
          exact ⟨hInv1, hph'', hcl1, L', hfl', hPhi0, hFLI', hWInv0, hnot0, hns'⟩
        · -- `ph == 3` (`.failedPhase`): impossible since `clock = 0 ≠ tick ≥ 1`, still returns 0!
          have hph3 : D.S.phase = .failedPhase := by
            cases h : D.S.phase <;> simp [h, CopyPhase.code] at hcond_1 hcond_2 hcond_3; rfl
          have hpi := hInv.phase_inv
          rw [hph3] at hpi
          have h0 : D.S.clock = 0 := hpi.2
          have hge := hCtx.tick_ge
          omega
  · -- `D.S.clock ≠ D.tick`: `O(1)` no-op returning `0`!
    sep_apply hslot_unfold.symm.le
    have hInv_next : CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) D.S D.χ D.ns :=
      hInv.step_tick hcond
    sep_run

end Sec3

end Vizing
