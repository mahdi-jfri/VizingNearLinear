module

public import Vizing.Sec3Prog.Alg1ForViewAB
public import Vizing.Sec3Prog.Alg1ForLoop
public import Vizing.Sec3Prog.PathUFForLoop
import Mathlib.Tactic.Linarith

/-!
# Live `PathUF` state and `alg1ForViewPrep` on a `BipView` (`Alg1ForViewPrep`)

Provides the live state representation (`ForViewLiveState`, `ForViewLiveInv`, `alg1ForViewLiveMem`)
and the preparation procedure `alg1ForViewPrep`, which extracts `{α, β}` and `Φ` edges from a
frozen base coloring `bipBaseFrozen` and view `bipView`, fills their endpoints, and maps active
vertices into `PathUF` indices without scanning `0 .. n - 1` or `0 .. m - 1`.

The `PathUF` structure realizes the `Õ(m / Δ)` `for` loop of Lemma 3.8 (`bipartite.tex:219`) on a
`bipView`, where naive alternating-path traversal takes `Θ((m / Δ)²)` time. See
`corrections/paper.md`, "Lemma 3.8, the for loop".
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Live `PathUF` state and assertion for an in-progress `for` loop on a `bipView` -/

/-- Full logical snapshot of a copy's live `PathUF` `for`-loop instance. -/
structure ForViewLiveState {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (Δ α β : ℕ) where
  M : PathUFMap n m
  kAB : ℕ
  kPhi : ℕ
  fSt : ForLoopState (Fin m)
  ufSt : PathUFState
  eb : List ℕ
  act : List ℕ
  inc : List ℕ
  abBits : List ℕ
  eu : List ℕ
  ev : List ℕ
  vNode : List ℕ
  actBuf : List ℕ
  out : List ℕ
  forIdx : ℕ

/-- Projection of `ForViewLiveState` to `PathUFForState` (for calling `pathUFForStep`). -/
def ForViewLiveState.toForState {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ}
    (Φ₀ : Finset (Fin m)) (χ_mid : Fin m → Option ℕ) (L : ForViewLiveState G Δ α β) :
    PathUFForState n m where
  G := G
  Δ := Δ
  α := α
  β := β
  Φ₀ := Φ₀
  χ_mid := χ_mid
  M := L.M
  kAB := L.kAB
  kPhi := L.kPhi
  fSt := L.fSt
  ufSt := L.ufSt
  eb := L.eb
  act := L.act
  inc := L.inc

/-- Pure invariant of a live `PathUF` `for`-loop instance starting from `(χ_mid, Φ₀)`. -/
structure ForViewLiveInv {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (Δ α β : ℕ)
    (Φ₀ : Finset (Fin m)) (χ_mid : Fin m → Option ℕ) (L : ForViewLiveState G Δ α β) : Prop where
  K_le : L.M.K ≤ m
  abBits_len : L.abBits.length = L.kAB
  eu_len : L.eu.length = L.M.K
  ev_len : L.ev.length = L.M.K
  out_len : L.out.length = L.M.K
  vNodeInv : VNodeInv n (2 * L.M.K) L.M.V L.vNode L.actBuf
  pufInv : (L.toForState Φ₀ χ_mid).Inv
  forIdx_le : L.forIdx ≤ L.kPhi
  prefix_inactive : ∀ j < L.forIdx, L.act.getD j 0 = 0
  eb_zero_none : ∀ i (hi : i < L.M.K), L.eb.getD i 0 = 0 → L.fSt.χ (L.M.globE i hi) = none
  untracked_eq : ∀ e : Fin m, (∀ i (hi : i < L.M.K), L.M.globE i hi ≠ e) → L.fSt.χ e = χ_mid e
  ab_or_phi_tracked : ∀ e : Fin m, χ_mid e = some α ∨ χ_mid e = some β ∨ e ∈ Φ₀ →
    ∃ i, ∃ hi : i < L.M.K, L.M.globE i hi = e
  agree_with_model : ∀ ch₀ : BipExtChoices G Δ,
    let ch := withFirstActivePickPhi ch₀ L.M L.kAB L.kPhi pufInv.sum_eq
    forLoopRun G Δ ch α β L.fSt = forLoopRun G Δ ch α β (initForLoopState ⟨χ_mid, Φ₀, ∅, α, β⟩)

/-- Compact separation-logic ownership of a copy's live `vNode` + `forScr` (`27 * m + 4` words). -/
def alg1ForViewLiveMem (vNodeBase forScr n m : ℕ) {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ}
    (L : ForViewLiveState G Δ α β) : Assn :=
  (forScr ↦ L.M.V) *
  Assn.list vNodeBase L.vNode *
  alg1ForPrepMem forScr m L.kAB L.M.edgeId L.abBits L.eu L.ev L.actBuf L.M.edgeLU L.M.edgeLV *
  pathUF (forScr + (8 * m + 2)) L.M.V L.ufSt *
  Assn.free (forScr + (8 * m + 2) + 7 * L.M.V) (14 * m - 7 * L.M.V) *
  Assn.list (forScr + (22 * m + 2)) L.eb *
  Assn.free (forScr + (22 * m + 2) + L.M.K) (m - L.M.K) *
  Assn.list (forScr + (23 * m + 2)) L.act *
  Assn.free (forScr + (23 * m + 2) + L.kPhi) (m - L.kPhi) *
  Assn.list (forScr + (24 * m + 2)) L.inc *
  Assn.free (forScr + (24 * m + 2) + L.M.V) (2 * m - L.M.V) *
  Assn.list (forScr + (26 * m + 2)) L.out *
  Assn.free (forScr + (26 * m + 2) + L.M.K) (m - L.M.K) *
  Assn.free (forScr + (27 * m + 2)) 2

theorem noDebt_alg1ForViewLiveMem (vNodeBase forScr n m : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {Δ α β : ℕ} (L : ForViewLiveState G Δ α β) :
    Assn.NoDebt (alg1ForViewLiveMem vNodeBase forScr n m L) := by
  unfold alg1ForViewLiveMem alg1ForPrepMem alg1PrepABMem alg1PrepEndsMem alg1PrepMapMem
  repeat (first | apply Assn.NoDebt.mul | exact Assn.noDebt_pointsTo _ _ |
    exact Assn.noDebt_list _ _ | exact noDebt_pathUF _ _ _)

instance Affine.alg1ForViewLiveMem {vNodeBase forScr n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {Δ α β : ℕ} {L : ForViewLiveState G Δ α β} :
    Affine (alg1ForViewLiveMem vNodeBase forScr n m L) :=
  ⟨noDebt_alg1ForViewLiveMem vNodeBase forScr n m L⟩

/-! ### Scratch split helper -/

private theorem free_forScr_prep_blocks' (base m : ℕ) :
    Assn.free base (8 * m + 3) =
      (base ↦ 0) *
      Assn.free (base + 1) (2 * m + 1) *
      Assn.free (base + (2 * m + 2)) (2 * m) *
      Assn.free (base + (4 * m + 2)) (4 * m) *
      Assn.free (base + (8 * m + 2)) 1 := by
  have h0 : Assn.free base (8 * m + 3) =
      Assn.free base (8 * m + 2) * Assn.free (base + (8 * m + 2)) 1 := by
    simpa [show 8 * m + 3 - (8 * m + 2) = 1 by omega] using
      free_split (a := base) (k := 8 * m + 2) (n := 8 * m + 3) (by omega)
  have h1 : Assn.free base (8 * m + 2) = (base ↦ 0) * Assn.free (base + 1) (8 * m + 1) := by
    have hs := free_split (a := base) (k := 1) (n := 8 * m + 2) (by omega)
    have h1' : Assn.free base 1 = (base ↦ 0) := by simp [Assn.free, Assn.list]
    rw [h1'] at hs
    simpa [show 8 * m + 2 - 1 = 8 * m + 1 by omega] using hs
  have h2 : Assn.free (base + 1) (8 * m + 1) =
      Assn.free (base + 1) (2 * m + 1) * Assn.free (base + (2 * m + 2)) (6 * m) := by
    simpa [show base + 1 + (2 * m + 1) = base + (2 * m + 2) by omega,
      show 8 * m + 1 - (2 * m + 1) = 6 * m by omega] using
      free_split (a := base + 1) (k := 2 * m + 1) (n := 8 * m + 1) (by omega)
  have h3 : Assn.free (base + (2 * m + 2)) (6 * m) =
      Assn.free (base + (2 * m + 2)) (2 * m) * Assn.free (base + (4 * m + 2)) (4 * m) := by
    simpa [show base + (2 * m + 2) + 2 * m = base + (4 * m + 2) by omega,
      show 6 * m - 2 * m = 4 * m by omega] using
      free_split (a := base + (2 * m + 2)) (k := 2 * m) (n := 6 * m) (by omega)
  rw [h0, h1, h2, h3]; simp only [mul_assoc]

/-! ### 1. `alg1ForViewPrep`: extract `{α, β}` + `Φ`, fill ends, and map active vertices -/

/-- Prepare `eIds, bitBase, euBase, evBase, vNodeBase, actVertBase, luBase, lvBase` on a `bipView`.
Reads `[α, β, baseAB, kBaseA, kBaseAB]` from the 5-word read-only array `abInfo`. -/
wram_def alg1ForViewPrep (fExtractAB fCopyPhi fFillEnds fMapVerts : ℕ)
    (bh, vh, abInfo, phiBase, kPhi, vNodeBase, forScr) {
  m := mem[bh + 1]
  α := mem[abInfo]
  β := mem[abInfo + 1]
  baseAB := mem[abInfo + 2]
  kBaseA := mem[abInfo + 3]
  kBaseAB := mem[abInfo + 4]
  eIds := forScr + 1
  bitBase := forScr + (m + 2)
  euBase := forScr + (2 * m + 2)
  evBase := forScr + (3 * m + 2)
  actVertBase := forScr + (4 * m + 2)
  luBase := forScr + (6 * m + 2)
  lvBase := forScr + (7 * m + 2)
  kAB := fExtractAB(vh, baseAB, kBaseA, kBaseAB, α, β, eIds, bitBase)
  r := fCopyPhi(phiBase, kPhi, eIds, kAB)
  K := kAB + kPhi
  r := fFillEnds(bh, eIds, K, euBase, evBase)
  V := fMapVerts(euBase, evBase, K, vNodeBase, actVertBase, luBase, lvBase)
  mem[forScr] := V
  return kAB
}

/-- Input data for `alg1ForViewPrep`. -/
structure Alg1ForViewPrepData where
  cfg : BipBaseCfg
  vcfg : BipViewCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  χ_view : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  numSets : ℕ
  α : ℕ
  β : ℕ
  baseAB : ℕ
  kBaseA : ℕ
  baseABL : List ℕ
  Φ : Finset (Fin cfg.m)
  phiL : List ℕ

/-- Pure postcondition bundle of `alg1ForViewPrep` (matching `Alg1ForPrepPost`). -/
def Alg1ForViewPrepData.toPrepAB (D : Alg1ForViewPrepData) : Alg1ForPrepABData where
  cfg := D.cfg
  G := D.G
  χ := D.χ_view
  α := D.α
  β := D.β
  Φ := D.Φ
  phiL := D.phiL

def alg1ForViewPrepSpec : Spec Alg1ForViewPrepData where
  pre D args := ⨆ (bh : ℕ) (vh : ℕ) (abInfo : ℕ) (phiBase : ℕ)
      (vNodeBase : ℕ) (forScr : ℕ),
    ⌜args = [bh, vh, abInfo, phiBase, D.phiL.length, vNodeBase, forScr] ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧ D.α ≠ D.β ∧
      BaseABSpec D.G D.χ_base D.α D.β D.kBaseA D.baseABL ∧
      D.phiL.Nodup ∧
      (∀ e ∈ D.phiL, ∃ he : e < D.cfg.m, ⟨e, he⟩ ∈ D.Φ ∧ D.χ_view ⟨e, he⟩ = none) ∧
      (∀ e ∈ D.Φ, e.1 ∈ D.phiL)⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    Assn.list abInfo [D.α, D.β, D.baseAB, D.kBaseA, D.baseABL.length] *
    Assn.list D.baseAB D.baseABL *
    Assn.list phiBase D.phiL *
    Assn.free vNodeBase D.cfg.n *
    Assn.free forScr (8 * D.cfg.m + 3)
  post D args kAB := ⨆ (bh : ℕ) (vh : ℕ) (abInfo : ℕ) (phiBase : ℕ)
      (vNodeBase : ℕ) (forScr : ℕ) (V : ℕ) (eList : List ℕ) (abBits : List ℕ)
      (eu : List ℕ) (ev : List ℕ) (vNode : List ℕ) (actBuf : List ℕ) (lu : List ℕ) (lv : List ℕ),
    ⌜args = [bh, vh, abInfo, phiBase, D.phiL.length, vNodeBase, forScr] ∧
      Alg1ForPrepPost D.toPrepAB kAB V eList abBits eu ev vNode actBuf lu lv⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    Assn.list abInfo [D.α, D.β, D.baseAB, D.kBaseA, D.baseABL.length] *
    Assn.list D.baseAB D.baseABL *
    Assn.list phiBase D.phiL *
    (forScr ↦ V) *
    Assn.list vNodeBase vNode *
    alg1ForPrepMem forScr D.cfg.m kAB eList abBits eu ev actBuf lu lv *
    Assn.free (forScr + (8 * D.cfg.m + 2)) 1

/-- Pure helper: reading `vh + 1` (`m`) without opening `bipView` across loops. -/
private theorem bipView_read_m_helper {w : ℕ} {vh : ℕ} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)} {χ_base χ_view : Fin vcfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {numSets : ℕ} :
    WordFact w (bipView vh vcfg G χ_base χ_view missL0 numSets) (vcfg.m < 2 ^ w) :=
  (WordFact.bipView vh vcfg G χ_base χ_view missL0 numSets).mono fun h => h.2.2.2.2.2.2.1

theorem alg1ForViewPrep_meets {w : ℕ} {p : Program}
    {f fExtractAB fCopyPhi fFillEnds fMapVerts K1 K2 K3 K4 : ℕ}
    (hp : p.procs[f]? = some (alg1ForViewPrep fExtractAB fCopyPhi fFillEnds fMapVerts))
    (h1 : Meets w p fExtractAB (alg1ForViewExtractABSpec.withCost fun D _ =>
      K1 * (D.baseABL.length + D.numSets + 1)))
    (h2 : Meets w p fCopyPhi (alg1ForCopyPhiSpec.withCost fun x _ => K2 * (x.1.length + 1)))
    (h3 : Meets w p fFillEnds (alg1ForFillEndsFrozenSpec.withCost fun x _ => K3 * (x.2.2.2.2.length + 1)))
    (h4 : Meets w p fMapVerts (pathUFMapVertsSpec.withCost fun x _ => K4 * (x.2.1 + 1))) :
    Meets w p f (alg1ForViewPrepSpec.withCost fun D _ =>
      K1 * (D.baseABL.length + D.numSets + 1) +
      (K2 + K3 + K4 + 20) * (D.G.colorCount D.χ_view D.α + D.G.colorCount D.χ_view D.β +
        D.phiL.length + 1) + 200) := by
  sep_enter D with hα hβ hαβ hBase hphiNd hphiMem hphiSurj
  have hfs_list : Assn.free forScr (8 * D.cfg.m + 3) =
      Assn.list forScr (List.replicate (8 * D.cfg.m + 3) 0) := rfl
  sep_apply hfs_list.le
  sep_words
  have huniv : D.G.edges = Finset.univ := ‹D.G.edges = Finset.univ›
  have hfs_bound : forScr + (8 * D.cfg.m + 3) ≤ 2 ^ w := by
    have hne : List.replicate (8 * D.cfg.m + 3) 0 ≠ [] := by simp
    simpa only [List.length_replicate] using
      ‹List.replicate (8 * D.cfg.m + 3) 0 ≠ [] →
        forScr + (List.replicate (8 * D.cfg.m + 3) 0).length ≤ 2 ^ w› hne
  sep_apply hfs_list.symm.le
  -- Read `m := mem[bh + 1]` by briefly opening `bipBaseFrozen`.
  sep_apply (bipBaseFrozen_eq bh D.cfg D.G D.χ_base D.missL0).le
  have hB := ‹BipBaseInv D.cfg D.G D.χ_base _ _ _ _ _ _ _ _›
  sep_step
  have hm_eq : m = D.cfg.m := hm
  subst hm_eq
  sep_apply (bipBaseFrozen_intro (h := bh) (missL0 := D.missL0) hB)
  -- Read `α, β, baseAB, kBaseA, kBaseAB` from `abInfo` and compute scratch pointers.
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hα_1 hβ_1 hbaseAB hkBaseA hkBaseAB
  subst hα_1 hβ_1 hbaseAB hkBaseA hkBaseAB
  sep_apply (free_forScr_prep_blocks' forScr D.cfg.m).le
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Block 1: `eIds (m + 1)` and `bitBase (m)` for `fExtractAB` + `fCopyPhi`
  have hb1 : Assn.free (forScr + 1) (2 * D.cfg.m + 1) =
      Assn.free (forScr + 1) (D.cfg.m + 1) * Assn.free (forScr + (D.cfg.m + 2)) D.cfg.m := by
    simpa [show forScr + 1 + (D.cfg.m + 1) = forScr + (D.cfg.m + 2) by omega,
      show 2 * D.cfg.m + 1 - (D.cfg.m + 1) = D.cfg.m by omega] using
      free_split (a := forScr + 1) (k := D.cfg.m + 1) (n := 2 * D.cfg.m + 1) (by omega)
  sep_apply hb1.le
  sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
      D.α, D.β, D.kBaseA, D.baseABL⟩ : Alg1ViewExtractData)
    with heAB_nd heAB_lt hkAB_le heAB_len habBits_len habSpec habSurj hkAB_eq
  -- Show `eAB` and `D.phiL` are disjoint so `kAB + D.phiL.length ≤ D.cfg.m` and `(eAB ++ D.phiL).Nodup`!
  have hdisj : ∀ x ∈ eAB, x ∉ D.phiL := by
    intro x hxe hxp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxe
    obtain ⟨_, he1, hcol⟩ := habSpec i (by omega)
    obtain ⟨he2, _, hnone⟩ := hphiMem _ hxp
    have hget := List.getD_eq_getElem eAB (n := i) 0 hi
    have hfin : (⟨eAB.getD i 0, he1⟩ : Fin D.cfg.m) = ⟨eAB[i]'hi, he2⟩ := Fin.ext hget
    rw [hfin, hnone] at hcol
    simp at hcol
  have hcomb_nd : (eAB ++ D.phiL).Nodup :=
    List.nodup_append.mpr ⟨heAB_nd, hphiNd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hcomb_lt : ∀ x ∈ eAB ++ D.phiL, x < D.cfg.m := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact heAB_lt x h1
    · exact (hphiMem x h2).1
  have hK_le : kAB + D.phiL.length ≤ D.cfg.m := by
    have hsub : (eAB ++ D.phiL).toFinset ⊆ Finset.range D.cfg.m := fun x hx =>
      Finset.mem_range.mpr (hcomb_lt x (List.mem_toFinset.mp hx))
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hcomb_nd, List.length_append, Finset.card_range] at hc
    omega
  -- Split `Assn.free (forScr + 1 + kAB) (D.cfg.m + 1 - kAB)` for `fCopyPhi`!
  have hsplitPhi : Assn.free (forScr + 1 + kAB) (D.cfg.m + 1 - kAB) =
      Assn.free (forScr + 1 + kAB) D.phiL.length *
      Assn.free (forScr + 1 + (kAB + D.phiL.length)) (D.cfg.m + 1 - (kAB + D.phiL.length)) := by
    simpa [show forScr + 1 + kAB + D.phiL.length = forScr + 1 + (kAB + D.phiL.length) by omega,
      show D.cfg.m + 1 - kAB - D.phiL.length = D.cfg.m + 1 - (kAB + D.phiL.length) by omega] using
      free_split (a := forScr + 1 + kAB) (k := D.phiL.length) (n := D.cfg.m + 1 - kAB) (by omega)
  sep_apply hsplitPhi.le
  sep_step from (D.phiL, kAB)
  set eList := eAB ++ D.phiL
  have heList_len : eList.length = kAB + D.phiL.length := by simp [eList, heAB_len, hkAB_eq]
  have hjoinE : Assn.list (forScr + 1) eAB * Assn.list (forScr + 1 + kAB) D.phiL =
      Assn.list (forScr + 1) eList := by
    rw [Assn.list_append, heAB_len, hkAB_eq]
  sep_apply hjoinE.le
  sep_step; subst hK
  -- Block 2: split `[2m + 2 .. 4m + 1]` for `fFillEnds`
  have hb2 : Assn.free (forScr + (2 * D.cfg.m + 2)) (2 * D.cfg.m) =
      Assn.free (forScr + (2 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (2 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.free (forScr + (3 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (3 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) := by
    have h1 := free_split (a := forScr + (2 * D.cfg.m + 2)) (k := D.cfg.m) (n := 2 * D.cfg.m) (by omega)
    rw [show forScr + (2 * D.cfg.m + 2) + D.cfg.m = forScr + (3 * D.cfg.m + 2) by omega,
      show 2 * D.cfg.m - D.cfg.m = D.cfg.m by omega] at h1
    rw [h1, free_split (a := forScr + (2 * D.cfg.m + 2)) (by omega : eList.length ≤ D.cfg.m),
      free_split (a := forScr + (3 * D.cfg.m + 2)) (by omega : eList.length ≤ D.cfg.m)]
    simp only [mul_assoc]
  sep_apply hb2.le
  sep_step from (⟨D.cfg, D.G, D.χ_base, D.missL0, eList⟩ :
    Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × List ℕ)
    with _ heuL hevL hendsSpec
  -- Fold Block 1 (`alg1PrepABMem`)!
  have hfold1 :
      Assn.list (forScr + 1) eList *
      Assn.free (forScr + 1 + (kAB + D.phiL.length)) (D.cfg.m + 1 - (kAB + D.phiL.length)) *
      Assn.list (forScr + (D.cfg.m + 2)) abBits *
      Assn.free (forScr + (D.cfg.m + 2) + kAB) (D.cfg.m - kAB) =
      alg1PrepABMem forScr D.cfg.m kAB eList abBits := by
    unfold alg1PrepABMem; rw [heList_len]
  sep_apply hfold1.le
  -- Block 3: split `[4m + 2 .. 8m + 1]` for `fMapVerts`
  have hb3 : Assn.free (forScr + (4 * D.cfg.m + 2)) (4 * D.cfg.m) =
      Assn.free (forScr + (4 * D.cfg.m + 2)) (2 * eList.length) *
      Assn.free (forScr + (4 * D.cfg.m + 2) + 2 * eList.length) (2 * D.cfg.m - 2 * eList.length) *
      Assn.free (forScr + (6 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (6 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.free (forScr + (7 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (7 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) := by
    have h1 := free_split (a := forScr + (4 * D.cfg.m + 2)) (k := 2 * D.cfg.m) (n := 4 * D.cfg.m) (by omega)
    rw [show forScr + (4 * D.cfg.m + 2) + 2 * D.cfg.m = forScr + (6 * D.cfg.m + 2) by omega,
      show 4 * D.cfg.m - 2 * D.cfg.m = 2 * D.cfg.m by omega] at h1
    have h2 := free_split (a := forScr + (6 * D.cfg.m + 2)) (k := D.cfg.m) (n := 2 * D.cfg.m) (by omega)
    rw [show forScr + (6 * D.cfg.m + 2) + D.cfg.m = forScr + (7 * D.cfg.m + 2) by omega,
      show 2 * D.cfg.m - D.cfg.m = D.cfg.m by omega] at h2
    rw [h1, h2, free_split (a := forScr + (4 * D.cfg.m + 2)) (by omega : 2 * eList.length ≤ 2 * D.cfg.m),
      free_split (a := forScr + (6 * D.cfg.m + 2)) (by omega : eList.length ≤ D.cfg.m),
      free_split (a := forScr + (7 * D.cfg.m + 2)) (by omega : eList.length ≤ D.cfg.m)]
    simp only [mul_assoc]
  sep_apply hb3.le
  have hends_lt : ∀ i < eList.length, eu.getD i 0 < D.cfg.n ∧ ev.getD i 0 < D.cfg.n := fun i hi => by
    obtain ⟨hu, hv, _, _⟩ := hendsSpec i hi; exact ⟨hu, hv⟩
  sep_step from (D.cfg.n, eList.length, eu, ev) with _ hVN hluL hlvL hmapSpec
  -- Fold Blocks 2 and 3 into `alg1ForPrepMem`!
  have hfoldAll :
      alg1PrepABMem forScr D.cfg.m kAB eList abBits *
      Assn.list (forScr + (2 * D.cfg.m + 2)) eu *
      Assn.free (forScr + (2 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.list (forScr + (3 * D.cfg.m + 2)) ev *
      Assn.free (forScr + (3 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.list (forScr + (4 * D.cfg.m + 2)) actBuf *
      Assn.free (forScr + (4 * D.cfg.m + 2) + 2 * eList.length) (2 * D.cfg.m - 2 * eList.length) *
      Assn.list (forScr + (6 * D.cfg.m + 2)) lu *
      Assn.free (forScr + (6 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.list (forScr + (7 * D.cfg.m + 2)) lv *
      Assn.free (forScr + (7 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) =
      alg1ForPrepMem forScr D.cfg.m kAB eList abBits eu ev actBuf lu lv := by
    unfold alg1ForPrepMem alg1PrepEndsMem alg1PrepMapMem
    rw [heuL, hevL, hVN.actBuf_len, hluL, hlvL]
    simp only [mul_assoc]
  sep_apply hfoldAll.le
  sep_run
  · -- Credit goal
    have hK2 : K2 * (D.phiL.length + 1) ≤
        K2 * (D.G.colorCount D.χ_view D.α + D.G.colorCount D.χ_view D.β + D.phiL.length + 1) :=
      Nat.mul_le_mul_left K2 (by omega)
    simp only [eList, List.length_append, heAB_len]
    push_cast at hK2 ⊢
    linarith only [hK2]
  · -- Prove `Alg1ForPrepPost D.toPrepAB kAB V eList abBits eu ev vNode actBuf lu lv`
    refine ⟨hkAB_eq, hK_le, heList_len, hcomb_nd, hcomb_lt, by omega, ?_, ?_, ?_, ?_,
      heuL, hevL, hendsSpec, hVN, hluL, hlvL, hmapSpec⟩
    · intro i hi
      have hget : eList.getD i 0 = eAB.getD i 0 := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ _ (by omega)]
      simp only [hget]; exact habSpec i (by omega)
    · intro e hcol
      obtain ⟨i, hi, hge⟩ := habSurj e hcol
      refine ⟨i, by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega),
        ← List.getD_eq_getElem _ _ (by omega)]
      exact hge
    · intro j hj
      dsimp only [Alg1ForViewPrepData.toPrepAB] at hj ⊢
      have hget : eList.getD (kAB + j) 0 = D.phiL[j]'hj := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
        simp only [heAB_len, hkAB_eq, Nat.add_sub_cancel_left]
      simp only [hget]
      obtain ⟨he, hmem, _⟩ := hphiMem _ (List.getElem_mem hj)
      exact ⟨he, hmem⟩
    · intro e heΦ
      dsimp only [Alg1ForViewPrepData.toPrepAB] at heΦ ⊢
      obtain ⟨j, hj, hge⟩ := List.mem_iff_getElem.mp (hphiSurj e heΦ)
      refine ⟨j, hj, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
      simpa only [heAB_len, hkAB_eq, Nat.add_sub_cancel_left] using hge


end Sec3

end Vizing
