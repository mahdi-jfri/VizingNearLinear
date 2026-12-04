module

public import Vizing.Sec3Prog.Alg1ForViewStep

/-!
# View-based Algorithm 1 `for` loop: write-back to `bipView`, cleanup, and module bundle

Re-exports `Alg1ForViewStep` (`alg1ForViewStep`) and completes the per-copy `for`-loop interface
on a `bipView`:

* `alg1ForViewWriteBack`: decodes `PathUF` final colors via `pathUFReadout` and writes them back
  into the winning copy's `bipView` via two-pass `bipViewSetColor` (`writeBackPass1` then
  `writeBackPass2`), advancing `numSets` by at most `4 * K`.
* `alg1ForViewClear`: clears a copy's live `PathUF` and auxiliary `forScr` buffers at any point of
  the `for` loop (partial or complete, readout or not) in `O(K + 1)` steps, returning
  `Assn.free vNodeBase n * Assn.free forScr (alg1ForScratchSize m)`.
* `alg1ForViewMod`: non-recursive `NoRand` module bundling all view-based `for`-loop procedures.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-- Non-write-back frame of `alg1ForViewLiveMem`: everything untouched by `alg1ForViewWriteBack`. -/
private def forViewWBRest (vNodeBase forScr n m : ℕ) {G : EdgeGraph (Fin n) (Fin m)}
    {Δ α β : ℕ} (L : ForViewLiveState G Δ α β) : Assn :=
  Assn.list vNodeBase L.vNode *
  Assn.free (forScr + 1 + L.M.edgeId.length) (m + 1 - L.M.edgeId.length) *
  Assn.list (forScr + (m + 2)) L.abBits *
  Assn.free (forScr + (m + 2) + L.kAB) (m - L.kAB) *
  alg1PrepEndsMem forScr m L.eu L.ev *
  Assn.list (forScr + (4 * m + 2)) L.actBuf *
  Assn.free (forScr + (4 * m + 2) + L.actBuf.length) (2 * m - L.actBuf.length) *
  Assn.free (forScr + (6 * m + 2) + L.M.edgeLU.length) (m - L.M.edgeLU.length) *
  Assn.list (forScr + (7 * m + 2)) L.M.edgeLV *
  Assn.free (forScr + (7 * m + 2) + L.M.edgeLV.length) (m - L.M.edgeLV.length) *
  Assn.free (forScr + (8 * m + 2) + 7 * L.M.V) (14 * m - 7 * L.M.V) *
  Assn.free (forScr + (22 * m + 2) + L.M.K) (m - L.M.K) *
  Assn.list (forScr + (23 * m + 2)) L.act *
  Assn.free (forScr + (23 * m + 2) + L.kPhi) (m - L.kPhi) *
  Assn.list (forScr + (24 * m + 2)) L.inc *
  Assn.free (forScr + (24 * m + 2) + L.M.V) (2 * m - L.M.V) *
  Assn.free (forScr + (26 * m + 2) + L.M.K) (m - L.M.K)

private theorem alg1ForViewLiveMem_split_wb (vNodeBase forScr n m : ℕ)
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} (L : ForViewLiveState G Δ α β) :
    alg1ForViewLiveMem vNodeBase forScr n m L =
      forViewWBRest vNodeBase forScr n m L *
      (forScr ↦ L.M.V) *
      Assn.list (forScr + 1) L.M.edgeId *
      Assn.list (forScr + (6 * m + 2)) L.M.edgeLU *
      pathUF (forScr + (8 * m + 2)) L.M.V L.ufSt *
      Assn.list (forScr + (22 * m + 2)) L.eb *
      Assn.list (forScr + (26 * m + 2)) L.out *
      Assn.free (forScr + (27 * m + 2)) 2 := by
  unfold alg1ForViewLiveMem forViewWBRest alg1ForPrepMem alg1PrepABMem alg1PrepMapMem
  ac_rfl

/-! ### 2. `alg1ForViewWriteBack`: readout and two-pass write-back to `bipView` -/

/-- Decode final colors from `PathUF` into `outBase` via `pathUFReadout`, then write them back to
the copy's `bipView` in two passes (uncolor all `K` tracked edges, then set each colored edge),
reusing `forScr + (27 * m + 2)` as the 2-word `tmp2` buffer for `bipViewSetColor`. -/
wram_def alg1ForViewWriteBack (fReadout fViewSet : ℕ) (bh, vh, m, α, β, kAB, kPhi, forScr) {
  V := mem[forScr]
  K := kAB + kPhi
  eIds := forScr + 1
  luBase := forScr + (6 * m + 2)
  ufA := forScr + (8 * m + 2)
  ebBase := forScr + (22 * m + 2)
  outBase := forScr + (26 * m + 2)
  tmp2 := forScr + (27 * m + 2)
  r := fReadout(ufA, V, ebBase, luBase, outBase, K, α, β)
  for i in 0 .. K {
    e := mem[eIds + i]
    r := fViewSet(bh, vh, e, 0, tmp2)
  }
  for i in 0 .. K {
    c := mem[outBase + i]
    if 0 < c {
      e := mem[eIds + i]
      r := fViewSet(bh, vh, e, c, tmp2)
    }
  }
  return 0
}

/-- Input data for `alg1ForViewWriteBack`. -/
structure Alg1ForViewWBData where
  cfg : BipBaseCfg
  vcfg : BipViewCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  χ_mid : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  numSets : ℕ
  α : ℕ
  β : ℕ
  Φ₀ : Finset (Fin cfg.m)
  vNodeBase : ℕ
  L : ForViewLiveState G cfg.Δ α β

/-- Specification of `alg1ForViewWriteBack`: updates `bipView` from `χ_mid` to `D.L.fSt.χ` in
`O((K + 1) * (log (max n 2) + 1))` steps, advancing `numSets` by at most `4 * K`. -/
def alg1ForViewWriteBackSpec : Spec Alg1ForViewWBData where
  pre D args := ⨆ (bh : ℕ) (vh : ℕ) (forScr : ℕ),
    ⌜args = [bh, vh, D.cfg.m, D.α, D.β, D.L.kAB, D.L.kPhi, forScr] ∧
      D.numSets + 4 * D.L.M.K ≤ D.vcfg.cap ∧
      ForViewLiveInv D.G D.cfg.Δ D.α D.β D.Φ₀ D.χ_mid D.L⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_mid D.missL0 D.numSets *
    alg1ForViewLiveMem D.vNodeBase forScr D.cfg.n D.cfg.m D.L
  post D args ret := ⨆ (bh : ℕ) (vh : ℕ) (forScr : ℕ)
      (numSets' : ℕ) (L' : ForViewLiveState D.G D.cfg.Δ D.α D.β),
    ⌜args = [bh, vh, D.cfg.m, D.α, D.β, D.L.kAB, D.L.kPhi, forScr] ∧ ret = 0 ∧
      numSets' ≤ D.numSets + 4 * D.L.M.K ∧
      L'.M = D.L.M ∧ L'.kAB = D.L.kAB ∧ L'.kPhi = D.L.kPhi ∧ L'.forIdx = D.L.forIdx ∧
      ForViewLiveInv D.G D.cfg.Δ D.α D.β D.Φ₀ D.χ_mid L'⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.L.fSt.χ D.missL0 numSets' *
    alg1ForViewLiveMem D.vNodeBase forScr D.cfg.n D.cfg.m L'

private theorem writeBackPass1_min_succ {n m : ℕ} (M : PathUFMap n m) (χ : Fin m → Option ℕ)
    {i : ℕ} (hi : i < M.K) :
    writeBackPass1 M χ (min (i + 1) M.K) (Nat.min_le_right _ _) =
      Function.update (writeBackPass1 M χ (min i M.K) (Nat.min_le_right _ _)) (M.globE i hi) none := by
  have h1 : min i M.K = i := Nat.min_eq_left (by omega)
  have h2 : min (i + 1) M.K = i + 1 := Nat.min_eq_left (by omega)
  funext e
  by_cases he : e = M.globE i hi
  · subst he
    rw [Function.update_self, writeBackPass1_apply]
    exact ite_eq_left ⟨i, by omega, rfl⟩
  · rw [Function.update_of_ne he, writeBackPass1_apply, writeBackPass1_apply]
    have hiff : (∃ j, ∃ hj : j < min (i + 1) M.K, M.globE j (by omega) = e) ↔
        (∃ j, ∃ hj : j < min i M.K, M.globE j (by omega) = e) := by
      constructor
      · rintro ⟨j, hj, hje⟩
        by_cases hji : j = i
        · subst hji; exact absurd hje.symm he
        · exact ⟨j, by omega, hje⟩
      · rintro ⟨j, hj, hje⟩; exact ⟨j, by omega, hje⟩
    by_cases hx : ∃ j, ∃ hj : j < min i M.K, M.globE j (by omega) = e
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]

private theorem writeBackPass2_min_succ_some {n m : ℕ} (M : PathUFMap n m)
    (χ_cleared χ_final : Fin m → Option ℕ)
    (hcleared : ∀ j (hj : j < M.K), χ_cleared (M.globE j hj) = none)
    {i c : ℕ} (hi : i < M.K) (hc : χ_final (M.globE i hi) = some c) :
    writeBackPass2 M χ_cleared χ_final (min (i + 1) M.K) (Nat.min_le_right _ _) =
      Function.update (writeBackPass2 M χ_cleared χ_final (min i M.K) (Nat.min_le_right _ _))
        (M.globE i hi) (some c) := by
  have h1 : min i M.K = i := Nat.min_eq_left (by omega)
  have h2 : min (i + 1) M.K = i + 1 := Nat.min_eq_left (by omega)
  funext e
  by_cases he : e = M.globE i hi
  · subst he
    rw [Function.update_self, writeBackPass2_apply M χ_cleared χ_final hcleared,
      ite_eq_left ⟨i, by omega, rfl⟩, hc]
  · rw [Function.update_of_ne he, writeBackPass2_apply M χ_cleared χ_final hcleared,
      writeBackPass2_apply M χ_cleared χ_final hcleared]
    have hiff : (∃ j, ∃ hj : j < min (i + 1) M.K, M.globE j (by omega) = e) ↔
        (∃ j, ∃ hj : j < min i M.K, M.globE j (by omega) = e) := by
      constructor
      · rintro ⟨j, hj, hje⟩
        by_cases hji : j = i
        · subst hji; exact absurd hje.symm he
        · exact ⟨j, by omega, hje⟩
      · rintro ⟨j, hj, hje⟩; exact ⟨j, by omega, hje⟩
    by_cases hx : ∃ j, ∃ hj : j < min i M.K, M.globE j (by omega) = e
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]

private theorem writeBackPass2_min_succ_none {n m : ℕ} (M : PathUFMap n m)
    (χ_cleared χ_final : Fin m → Option ℕ)
    (hcleared : ∀ j (hj : j < M.K), χ_cleared (M.globE j hj) = none)
    {i : ℕ} (hi : i < M.K) (hnone : χ_final (M.globE i hi) = none) :
    writeBackPass2 M χ_cleared χ_final (min (i + 1) M.K) (Nat.min_le_right _ _) =
      writeBackPass2 M χ_cleared χ_final (min i M.K) (Nat.min_le_right _ _) := by
  have h1 : min i M.K = i := Nat.min_eq_left (by omega)
  have h2 : min (i + 1) M.K = i + 1 := Nat.min_eq_left (by omega)
  funext e
  rw [writeBackPass2_apply M χ_cleared χ_final hcleared,
    writeBackPass2_apply M χ_cleared χ_final hcleared]
  by_cases he : e = M.globE i hi
  · subst he
    have hnot : ¬ ∃ j, ∃ hj : j < min i M.K, M.globE j (by omega) = M.globE i hi := by
      rintro ⟨j, hj, hje⟩; have := M.globE_inj (by omega) hi hje; omega
    rw [ite_eq_left ⟨i, by omega, rfl⟩, ite_eq_right hnot, hnone, hcleared i hi]
  · have hiff : (∃ j, ∃ hj : j < min (i + 1) M.K, M.globE j (by omega) = e) ↔
        (∃ j, ∃ hj : j < min i M.K, M.globE j (by omega) = e) := by
      constructor
      · rintro ⟨j, hj, hje⟩
        by_cases hji : j = i
        · subst hji; exact absurd hje.symm he
        · exact ⟨j, by omega, hje⟩
      · rintro ⟨j, hj, hje⟩; exact ⟨j, by omega, hje⟩
    by_cases hx : ∃ j, ∃ hj : j < min i M.K, M.globE j (by omega) = e
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]

private theorem writeBackPass2_min_self {n m : ℕ} (M : PathUFMap n m)
    (χ_cleared χ_final : Fin m → Option ℕ)
    (hcleared : ∀ j (hj : j < M.K), χ_cleared (M.globE j hj) = none)
    (hfull : writeBackPass2 M χ_cleared χ_final M.K le_rfl = χ_final) :
    writeBackPass2 M χ_cleared χ_final (min M.K M.K) (Nat.min_le_right _ _) = χ_final := by
  conv_rhs => rw [← hfull]
  funext e
  rw [writeBackPass2_apply M χ_cleared χ_final hcleared,
    writeBackPass2_apply M χ_cleared χ_final hcleared]
  simp only [Nat.min_self]

theorem alg1ForViewWriteBack_meets {w : ℕ} {p : Program} {f fReadout fViewSet KRead KSet : ℕ}
    (hw : 27 < 2 ^ w)
    (hp : p.procs[f]? = some (alg1ForViewWriteBack fReadout fViewSet))
    (hRead : ∀ n m : ℕ, Meets w p fReadout (pathUFReadoutSpec (n := n) (m := m) |>.withCost
      fun x _ => KRead * ((x.1.K + 1) * (Nat.log 2 x.1.V + 1))))
    (hSet : Meets w p fViewSet (bipViewSetColorSpec.withCost fun _ _ => KSet)) :
    Meets w p f (alg1ForViewWriteBackSpec.withCost fun D _ =>
      KRead * ((D.L.M.K + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) +
      (2 * KSet + 140) * (D.L.M.K + 1) + 260) := by
  sep_enter D with hcap hInv
  have hRead' := hRead D.cfg.n D.cfg.m
  have hsum : D.L.kAB + D.L.kPhi = D.L.M.K := hInv.pufInv.sum_eq
  have hKle : D.L.M.K ≤ D.cfg.m := hInv.K_le
  have hVleN : D.L.M.V ≤ D.cfg.n := hInv.vNodeInv.v_le_n
  have heIdL : D.L.M.edgeId.length = D.L.M.K := D.L.M.edgeId_len
  have hebL : D.L.eb.length = D.L.M.K := hInv.pufInv.graphInv.edgeBase_len
  have hebLt : ∀ i < D.L.M.K, D.L.eb.getD i 0 < 3 := hInv.pufInv.graphInv.edgeBase_lt
  have houtL : D.L.out.length = D.L.M.K := hInv.out_len
  have hfinalPart : D.G.IsPartialColoring D.cfg.Δ D.L.fSt.χ := hInv.pufInv.graphInv.isPartial
  have hguard : Assn.free (forScr + (27 * D.cfg.m + 2)) 2 =
      Assn.list (forScr + (27 * D.cfg.m + 2)) [0, 0] := rfl
  sep_apply (alg1ForViewLiveMem_split_wb D.vNodeBase forScr D.cfg.n D.cfg.m D.L).le
  sep_apply hguard.le
  sep_words
  have huniv : D.G.edges = Finset.univ := ‹D.G.edges = Finset.univ›
  have hguard_w : forScr + (27 * D.cfg.m + 2) + 2 ≤ 2 ^ w := by
    have hne : ([0, 0] : List ℕ) ≠ [] := by simp
    have := ‹([0, 0] : List ℕ) ≠ [] → forScr + (27 * D.cfg.m + 2) + ([0, 0] : List ℕ).length ≤ 2 ^ w› hne
    simpa using this
  sep_apply hguard.symm.le
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hK' : K = D.L.M.K := hK.trans hsum
  clear hK
  subst hV hK' hluBase hufA hebBase houtBase htmp2
  -- Call `fReadout`
  have hlog_le : Nat.log 2 D.L.M.V ≤ Nat.log 2 (max D.cfg.n 2) :=
    Nat.log_mono_right (le_trans hVleN (le_max_left _ _))
  have hKRead_le : KRead * ((D.L.M.K + 1) * (Nat.log 2 D.L.M.V + 1)) ≤
      KRead * ((D.L.M.K + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) :=
    Nat.mul_le_mul_left KRead (Nat.mul_le_mul_left _ (by omega))
  sep_step from (D.L.M, D.α, D.β, D.L.ufSt, D.L.eb, D.L.out)
  set outNew := pathUFDecodedColors D.L.M D.α D.β D.L.ufSt D.L.eb
  have houtNewL : outNew.length = D.L.M.K := length_pathUFDecodedColors _ _ _ _ _
  have houtNew_spec : ∀ i (hi : i < D.L.M.K),
      outNew[i]'(by omega) = optColorWord (D.L.fSt.χ (D.L.M.globE i hi)) :=
    fun i hi => pathUFDecodedColors_eq_chi hInv.pufInv.graphInv hInv.eb_zero_none hi
  -- Pass 1: uncolor all `K` tracked edges in `bipView`!
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
    let ns := t.1
    let eCur := t.2.1
    let rCur := t.2.2
    ⟨[bh, vh, D.cfg.m, D.α, D.β, D.L.kAB, D.L.kPhi, forScr, D.L.M.V, D.L.M.K,
      forScr + 1, forScr + (6 * D.cfg.m + 2), forScr + (8 * D.cfg.m + 2),
      forScr + (22 * D.cfg.m + 2), forScr + (26 * D.cfg.m + 2), forScr + (27 * D.cfg.m + 2),
      rCur, i, eCur, 0],
     i ≤ D.L.M.K ∧ ns ≤ D.numSets + 2 * i,
     (D.L.M.K - i) * (KSet + 40) + D.L.M.K * (KSet + 65) + 100,
     [bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0,
      bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base
        (writeBackPass1 D.L.M D.χ_mid (min i D.L.M.K) (Nat.min_le_right _ _)) D.missL0 ns,
      forViewWBRest D.vNodeBase forScr D.cfg.n D.cfg.m D.L,
      (forScr ↦ D.L.M.V),
      Assn.list (forScr + 1) D.L.M.edgeId,
      Assn.list (forScr + (6 * D.cfg.m + 2)) D.L.M.edgeLU,
      pathUF (forScr + (8 * D.cfg.m + 2)) D.L.M.V D.L.ufSt,
      Assn.list (forScr + (22 * D.cfg.m + 2)) D.L.eb,
      Assn.list (forScr + (26 * D.cfg.m + 2)) outNew,
      Assn.free (forScr + (27 * D.cfg.m + 2)) 2]⟩)
    with ⟨ns1, eCur1, rCur1⟩
  · -- Pass 1 body
    have he_lt : D.L.M.edgeId[i]'(by omega) < D.cfg.m := D.L.M.edgeId_lt _ (List.getElem_mem _)
    sep_step
    subst he
    have hpre1 : ∃ he : D.L.M.edgeId[i]'(by omega) < D.cfg.m,
        0 < 0 → ∀ v ∈ D.G.ends ⟨D.L.M.edgeId[i]'(by omega), he⟩,
          0 ∈ D.G.miss D.cfg.Δ (Function.update
            (writeBackPass1 D.L.M D.χ_mid (min i D.L.M.K) (Nat.min_le_right _ _))
            ⟨D.L.M.edgeId[i]'(by omega), he⟩ none) v :=
      ⟨he_lt, fun h0 => absurd h0 (Nat.not_lt_zero _)⟩
    sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base,
        writeBackPass1 D.L.M D.χ_mid (min i D.L.M.K) (Nat.min_le_right _ _), D.missL0, ns1⟩ :
        Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
          (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ)
    rw [‹∀ he : D.L.M.edgeId[i]'(by omega) < D.cfg.m, χ_view' = _› he_lt]
    simp only [↓reduceIte]
    have hge : (⟨D.L.M.edgeId[i]'(by omega), he_lt⟩ : Fin D.cfg.m) = D.L.M.globE i hhi := rfl
    rw [hge]; exact (writeBackPass1_min_succ D.L.M D.χ_mid hhi).symm
  · -- Pass 1 exit: `bipView` holds `χ_cleared = writeBackPass1 D.L.M D.χ_mid D.L.M.K le_rfl`
    set χ_cleared := writeBackPass1 D.L.M D.χ_mid D.L.M.K le_rfl
    have hcleared_eq : writeBackPass1 D.L.M D.χ_mid (min D.L.M.K D.L.M.K) (Nat.min_le_right _ _) =
        χ_cleared := by
      dsimp only [χ_cleared]; funext e; rw [writeBackPass1_apply, writeBackPass1_apply]; simp
    have hbv_cl : bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base
        (writeBackPass1 D.L.M D.χ_mid (min D.L.M.K D.L.M.K) (Nat.min_le_right _ _)) D.missL0 ns1 =
        bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ_cleared D.missL0 ns1 :=
      congrArg (fun χ => bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ D.missL0 ns1)
        hcleared_eq
    sep_apply hbv_cl.le
    have hagree_untracked : ∀ e : Fin D.cfg.m,
        (¬ ∃ j : ℕ, ∃ hj : j < D.L.M.K, D.L.M.globE j hj = e) → D.χ_mid e = D.L.fSt.χ e := by
      intro e hnot
      exact (hInv.untracked_eq e (fun j hj hje => hnot ⟨j, hj, hje⟩)).symm
    obtain ⟨_, hP2_full⟩ := writeBackPass2_isPartial_and_full D.L.M hfinalPart hagree_untracked
    have hcleared_zero : ∀ j (hj : j < D.L.M.K), χ_cleared (D.L.M.globE j hj) = none := fun j hj => by
      dsimp only [χ_cleared]; rw [writeBackPass1_apply]; exact ite_eq_left ⟨j, hj, rfl⟩
    -- Pass 2: write each non-zero decoded color `outNew[i]` into `bipView`!
    sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ) =>
      let ns := t.1
      let eCur := t.2.1
      let rCur := t.2.2.1
      let cCur := t.2.2.2
      ⟨[bh, vh, D.cfg.m, D.α, D.β, D.L.kAB, D.L.kPhi, forScr, D.L.M.V, D.L.M.K,
        forScr + 1, forScr + (6 * D.cfg.m + 2), forScr + (8 * D.cfg.m + 2),
        forScr + (22 * D.cfg.m + 2), forScr + (26 * D.cfg.m + 2), forScr + (27 * D.cfg.m + 2),
        rCur, i, eCur, cCur],
       i ≤ D.L.M.K ∧ ns ≤ ns1 + 2 * i,
       (D.L.M.K - i) * (KSet + 50) + 55,
       [bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0,
        bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base
          (writeBackPass2 D.L.M χ_cleared D.L.fSt.χ (min i D.L.M.K) (Nat.min_le_right _ _)) D.missL0 ns,
        forViewWBRest D.vNodeBase forScr D.cfg.n D.cfg.m D.L,
        (forScr ↦ D.L.M.V),
        Assn.list (forScr + 1) D.L.M.edgeId,
        Assn.list (forScr + (6 * D.cfg.m + 2)) D.L.M.edgeLU,
        pathUF (forScr + (8 * D.cfg.m + 2)) D.L.M.V D.L.ufSt,
        Assn.list (forScr + (22 * D.cfg.m + 2)) D.L.eb,
        Assn.list (forScr + (26 * D.cfg.m + 2)) outNew,
        Assn.free (forScr + (27 * D.cfg.m + 2)) 2]⟩)
      with ⟨ns2, eCur2, rCur2, cCur2⟩
    · -- Pass 2 body
      have hdec_i := houtNew_spec i hhi
      sep_step
      sep_step
      · -- `0 < outNew[i]`: `D.L.fSt.χ (D.L.M.globE i hhi) = some c`
        have hcol_some : D.L.fSt.χ (D.L.M.globE i hhi) = some (outNew[i]'(by omega)) := by
          cases hval : D.L.fSt.χ (D.L.M.globE i hhi) with
          | none => rw [hval, optColorWord_none] at hdec_i; omega
          | some c => rw [hval, optColorWord_some] at hdec_i; rw [hdec_i]
        have hc_le : outNew[i]'(by omega) ≤ D.cfg.Δ :=
          (hfinalPart.1 _ (by rw [huniv]; exact Finset.mem_univ _) _ hcol_some).2
        have hc_ge : 1 ≤ outNew[i]'(by omega) :=
          (hfinalPart.1 _ (by rw [huniv]; exact Finset.mem_univ _) _ hcol_some).1
        have he_lt : D.L.M.edgeId[i]'(by omega) < D.cfg.m := D.L.M.edgeId_lt _ (List.getElem_mem _)
        have hge : (⟨D.L.M.edgeId[i]'(by omega), he_lt⟩ : Fin D.cfg.m) = D.L.M.globE i hhi := rfl
        have hmiss_both : ∀ v ∈ D.G.ends (D.L.M.globE i hhi),
            outNew[i]'(by omega) ∈ D.G.miss D.cfg.Δ
              (Function.update (writeBackPass2 D.L.M χ_cleared D.L.fSt.χ (min i D.L.M.K) (Nat.min_le_right _ _))
                (D.L.M.globE i hhi) none) v := by
          intro v hv
          rw [EdgeGraph.mem_miss]
          refine ⟨⟨hc_ge, hc_le⟩, fun f hfE hvf hfc => ?_⟩
          by_cases hfe : f = D.L.M.globE i hhi
          · subst hfe; rw [Function.update_self] at hfc; simp at hfc
          · rw [Function.update_of_ne hfe] at hfc
            have hsub : D.L.fSt.χ f = some (outNew[i]'(by omega)) := by
              rw [writeBackPass2_apply D.L.M χ_cleared D.L.fSt.χ hcleared_zero _ _ f] at hfc
              by_cases h1 : ∃ j : ℕ, ∃ hj : j < min i D.L.M.K, D.L.M.globE j (by omega) = f
              · rwa [ite_eq_left h1] at hfc
              · rw [ite_eq_right h1] at hfc
                dsimp only [χ_cleared] at hfc
                rw [writeBackPass1_apply] at hfc
                by_cases h2 : ∃ j : ℕ, ∃ hj : j < D.L.M.K, D.L.M.globE j hj = f
                · rw [ite_eq_left h2] at hfc; simp at hfc
                · rw [ite_eq_right h2] at hfc; rw [← hagree_untracked f h2]; exact hfc
            exact hfinalPart.2 f hfE (D.L.M.globE i hhi)
              (by rw [huniv]; exact Finset.mem_univ _) hfe ⟨v, hvf, hv⟩ _ hsub hcol_some
        sep_step
        subst he
        have hpre2 : ∃ he : D.L.M.edgeId[i]'(by omega) < D.cfg.m,
            0 < outNew[i]'(by omega) → ∀ v ∈ D.G.ends ⟨D.L.M.edgeId[i]'(by omega), he⟩,
              outNew[i]'(by omega) ∈ D.G.miss D.cfg.Δ (Function.update
                (writeBackPass2 D.L.M χ_cleared D.L.fSt.χ (min i D.L.M.K) (Nat.min_le_right _ _))
                ⟨D.L.M.edgeId[i]'(by omega), he⟩ none) v :=
          ⟨he_lt, fun _ => by rw [hge]; exact hmiss_both⟩
        sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base,
            writeBackPass2 D.L.M χ_cleared D.L.fSt.χ (min i D.L.M.K) (Nat.min_le_right _ _),
            D.missL0, ns2⟩ :
            Σ cfg : BipBaseCfg, BipViewCfg × EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
              (Fin cfg.m → Option ℕ) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ)
        rw [‹∀ he : D.L.M.edgeId[i]'(by omega) < D.cfg.m, χ_view' = _› he_lt, hge]
        simp only [show outNew[i]'(by omega) ≠ 0 by omega, ↓reduceIte]
        exact (writeBackPass2_min_succ_some D.L.M χ_cleared D.L.fSt.χ hcleared_zero hhi hcol_some).symm
      · -- `outNew[i] = 0`: `D.L.fSt.χ (D.L.M.globE i hhi) = none`, no-op!
        have hcol_none : D.L.fSt.χ (D.L.M.globE i hhi) = none := by
          cases hval : D.L.fSt.χ (D.L.M.globE i hhi) with
          | none => rfl
          | some c =>
            have hc1 := (hfinalPart.1 _ (by rw [huniv]; exact Finset.mem_univ _) c hval).1
            rw [hval, optColorWord_some] at hdec_i; omega
        have hbv_none :
            bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base
              (writeBackPass2 D.L.M χ_cleared D.L.fSt.χ (min i D.L.M.K) (Nat.min_le_right _ _))
              D.missL0 ns2 =
            bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base
              (writeBackPass2 D.L.M χ_cleared D.L.fSt.χ (min (i + 1) D.L.M.K) (Nat.min_le_right _ _))
              D.missL0 ns2 :=
          congrArg (fun χ => bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ D.missL0 ns2)
            (writeBackPass2_min_succ_none D.L.M χ_cleared D.L.fSt.χ hcleared_zero hhi hcol_none).symm
        sep_apply hbv_none.le
        sep_run
    · -- Pass 2 exit: `bipView` holds `D.L.fSt.χ`!
      have hbv_fin :
          bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base
            (writeBackPass2 D.L.M χ_cleared D.L.fSt.χ (min D.L.M.K D.L.M.K) (Nat.min_le_right _ _))
            D.missL0 ns2 =
          bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.L.fSt.χ D.missL0 ns2 :=
        congrArg (fun χ => bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base χ D.missL0 ns2)
          (writeBackPass2_min_self D.L.M χ_cleared D.L.fSt.χ hcleared_zero hP2_full)
      sep_apply hbv_fin.le
      set L' : ForViewLiveState D.G D.cfg.Δ D.α D.β := { D.L with out := outNew }
      have hInv' : ForViewLiveInv D.G D.cfg.Δ D.α D.β D.Φ₀ D.χ_mid L' :=
        { K_le := hInv.K_le, abBits_len := hInv.abBits_len, eu_len := hInv.eu_len,
          ev_len := hInv.ev_len, out_len := houtNewL, vNodeInv := hInv.vNodeInv,
          pufInv := hInv.pufInv, forIdx_le := hInv.forIdx_le,
          prefix_inactive := hInv.prefix_inactive, eb_zero_none := hInv.eb_zero_none,
          untracked_eq := hInv.untracked_eq, ab_or_phi_tracked := hInv.ab_or_phi_tracked,
          agree_with_model := hInv.agree_with_model }
      have hrest_eq : forViewWBRest D.vNodeBase forScr D.cfg.n D.cfg.m D.L =
          forViewWBRest D.vNodeBase forScr D.cfg.n D.cfg.m L' := rfl
      rw [hrest_eq]
      sep_apply (alg1ForViewLiveMem_split_wb D.vNodeBase forScr D.cfg.n D.cfg.m L').symm.le
      sep_run
  · -- Pass 1 entry credit goal
    simp only [Nat.sub_zero]
    push_cast at hKRead_le ⊢
    linarith only [hKRead_le]

/-! ### 3. `alg1ForViewClear`: zero out `PathUF` and `forScr` at any point of the `for` loop -/

/-- Zero out a copy's live `PathUF`, `vNode`, and `forScr` buffers at any point of the `for` loop
(partial or complete), returning `Assn.free vNodeBase n * Assn.free forScr (alg1ForScratchSize m)`. -/
wram_def alg1ForViewClear (fForClear fUnmapVerts fClearAux : ℕ) (m, kAB, kPhi, vNodeBase, forScr) {
  V := mem[forScr]
  mem[forScr] := 0
  K := kAB + kPhi
  eIds := forScr + 1
  bitBase := forScr + (m + 2)
  euBase := forScr + (2 * m + 2)
  evBase := forScr + (3 * m + 2)
  actVertBase := forScr + (4 * m + 2)
  luBase := forScr + (6 * m + 2)
  lvBase := forScr + (7 * m + 2)
  ufA := forScr + (8 * m + 2)
  ebBase := forScr + (22 * m + 2)
  actBase := forScr + (23 * m + 2)
  incBase := forScr + (24 * m + 2)
  outBase := forScr + (26 * m + 2)
  r := fForClear(ufA, V, ebBase, actBase, incBase, K, kPhi)
  r := fUnmapVerts(vNodeBase, actVertBase, luBase, lvBase, V, K)
  r := fClearAux(eIds, euBase, evBase, outBase, bitBase, K, kAB)
  return 0
}

/-- Minimal structural validity needed by `alg1ForViewClear` (implied by `ForViewLiveInv`). -/
structure ForViewClearValid {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    (L : ForViewLiveState G Δ α β) : Prop where
  K_le : L.M.K ≤ m
  sum_eq : L.kAB + L.kPhi = L.M.K
  eb_len : L.eb.length = L.M.K
  act_len : L.act.length = L.kPhi
  inc_len : L.inc.length = L.M.V
  abBits_len : L.abBits.length = L.kAB
  eu_len : L.eu.length = L.M.K
  ev_len : L.ev.length = L.M.K
  out_len : L.out.length = L.M.K
  vNodeInv : VNodeInv n (2 * L.M.K) L.M.V L.vNode L.actBuf

theorem ForViewLiveInv.toClearValid {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {Φ₀ : Finset (Fin m)} {χ_mid : Fin m → Option ℕ} {L : ForViewLiveState G Δ α β}
    (hInv : ForViewLiveInv G Δ α β Φ₀ χ_mid L) : ForViewClearValid L :=
  ⟨hInv.K_le, hInv.pufInv.sum_eq, hInv.pufInv.graphInv.edgeBase_len,
   hInv.pufInv.act_len, hInv.pufInv.inc_len, hInv.abBits_len,
   hInv.eu_len, hInv.ev_len, hInv.out_len, hInv.vNodeInv⟩

/-- Input data for `alg1ForViewClear`. -/
structure Alg1ForViewClearData where
  n : ℕ
  m : ℕ
  Δ : ℕ
  α : ℕ
  β : ℕ
  G : EdgeGraph (Fin n) (Fin m)
  L : ForViewLiveState G Δ α β

/-- Specification of `alg1ForViewClear`: frees `vNodeBase` (`n` words) and `forScr`
(`alg1ForScratchSize m` words) in `O(K + 1)` steps. -/
def alg1ForViewClearSpec : Spec Alg1ForViewClearData where
  pre D args := ⨆ (vNodeBase : ℕ) (forScr : ℕ),
    ⌜args = [D.m, D.L.kAB, D.L.kPhi, vNodeBase, forScr] ∧ ForViewClearValid D.L⌝ *
    alg1ForViewLiveMem vNodeBase forScr D.n D.m D.L
  post D args ret := ⨆ (vNodeBase : ℕ) (forScr : ℕ),
    ⌜args = [D.m, D.L.kAB, D.L.kPhi, vNodeBase, forScr] ∧ ret = 0⌝ *
    Assn.free vNodeBase D.n *
    Assn.free forScr (alg1ForScratchSize D.m)

private theorem free_forScr_rejoin_all (base m : ℕ) :
    (base ↦ 0) *
    Assn.free (base + 1) (m + 1) *
    Assn.free (base + (m + 2)) m *
    Assn.free (base + (2 * m + 2)) m *
    Assn.free (base + (3 * m + 2)) m *
    Assn.free (base + (4 * m + 2)) (2 * m) *
    Assn.free (base + (6 * m + 2)) m *
    Assn.free (base + (7 * m + 2)) m *
    Assn.free (base + (8 * m + 2)) (14 * m) *
    Assn.free (base + (22 * m + 2)) m *
    Assn.free (base + (23 * m + 2)) m *
    Assn.free (base + (24 * m + 2)) (2 * m) *
    Assn.free (base + (26 * m + 2)) m *
    Assn.free (base + (27 * m + 2)) 2 =
    Assn.free base (alg1ForScratchSize m) := by
  have h0 : (base ↦ 0) = Assn.free base 1 := by simp [Assn.free, Assn.list]
  have h1 : Assn.free base 1 * Assn.free (base + 1) (m + 1) = Assn.free base (m + 2) := by
    simpa [show m + 2 - 1 = m + 1 by omega] using
      (free_split (a := base) (k := 1) (n := m + 2) (by omega)).symm
  have h2 : Assn.free base (m + 2) * Assn.free (base + (m + 2)) m = Assn.free base (2 * m + 2) := by
    simpa [show 2 * m + 2 - (m + 2) = m by omega] using
      (free_split (a := base) (k := m + 2) (n := 2 * m + 2) (by omega)).symm
  have h3 : Assn.free base (2 * m + 2) * Assn.free (base + (2 * m + 2)) m = Assn.free base (3 * m + 2) := by
    simpa [show 3 * m + 2 - (2 * m + 2) = m by omega] using
      (free_split (a := base) (k := 2 * m + 2) (n := 3 * m + 2) (by omega)).symm
  have h4 : Assn.free base (3 * m + 2) * Assn.free (base + (3 * m + 2)) m = Assn.free base (4 * m + 2) := by
    simpa [show 4 * m + 2 - (3 * m + 2) = m by omega] using
      (free_split (a := base) (k := 3 * m + 2) (n := 4 * m + 2) (by omega)).symm
  have h5 : Assn.free base (4 * m + 2) * Assn.free (base + (4 * m + 2)) (2 * m) = Assn.free base (6 * m + 2) := by
    simpa [show 6 * m + 2 - (4 * m + 2) = 2 * m by omega] using
      (free_split (a := base) (k := 4 * m + 2) (n := 6 * m + 2) (by omega)).symm
  have h6 : Assn.free base (6 * m + 2) * Assn.free (base + (6 * m + 2)) m = Assn.free base (7 * m + 2) := by
    simpa [show 7 * m + 2 - (6 * m + 2) = m by omega] using
      (free_split (a := base) (k := 6 * m + 2) (n := 7 * m + 2) (by omega)).symm
  have h7 : Assn.free base (7 * m + 2) * Assn.free (base + (7 * m + 2)) m = Assn.free base (8 * m + 2) := by
    simpa [show 8 * m + 2 - (7 * m + 2) = m by omega] using
      (free_split (a := base) (k := 7 * m + 2) (n := 8 * m + 2) (by omega)).symm
  have h8 : Assn.free base (8 * m + 2) * Assn.free (base + (8 * m + 2)) (14 * m) = Assn.free base (22 * m + 2) := by
    simpa [show 22 * m + 2 - (8 * m + 2) = 14 * m by omega] using
      (free_split (a := base) (k := 8 * m + 2) (n := 22 * m + 2) (by omega)).symm
  have h9 : Assn.free base (22 * m + 2) * Assn.free (base + (22 * m + 2)) m = Assn.free base (23 * m + 2) := by
    simpa [show 23 * m + 2 - (22 * m + 2) = m by omega] using
      (free_split (a := base) (k := 22 * m + 2) (n := 23 * m + 2) (by omega)).symm
  have h10 : Assn.free base (23 * m + 2) * Assn.free (base + (23 * m + 2)) m = Assn.free base (24 * m + 2) := by
    simpa [show 24 * m + 2 - (23 * m + 2) = m by omega] using
      (free_split (a := base) (k := 23 * m + 2) (n := 24 * m + 2) (by omega)).symm
  have h11 : Assn.free base (24 * m + 2) * Assn.free (base + (24 * m + 2)) (2 * m) = Assn.free base (26 * m + 2) := by
    simpa [show 26 * m + 2 - (24 * m + 2) = 2 * m by omega] using
      (free_split (a := base) (k := 24 * m + 2) (n := 26 * m + 2) (by omega)).symm
  have h12 : Assn.free base (26 * m + 2) * Assn.free (base + (26 * m + 2)) m = Assn.free base (27 * m + 2) := by
    simpa [show 27 * m + 2 - (26 * m + 2) = m by omega] using
      (free_split (a := base) (k := 26 * m + 2) (n := 27 * m + 2) (by omega)).symm
  have h13 : Assn.free base (27 * m + 2) * Assn.free (base + (27 * m + 2)) 2 =
      Assn.free base (alg1ForScratchSize m) := by
    unfold alg1ForScratchSize
    simpa [show 27 * m + 4 - (27 * m + 2) = 2 by omega] using
      (free_split (a := base) (k := 27 * m + 2) (n := 27 * m + 4) (by omega)).symm
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem free_forScr_rejoin_split (base m K kAB kPhi V : ℕ)
    (hKle : K ≤ m) (hkAB : kAB ≤ m) (hkPhi : kPhi ≤ m) (hV : V ≤ 2 * m) :
    (base ↦ 0) *
    Assn.free (base + 1) K * Assn.free (base + 1 + K) (m + 1 - K) *
    Assn.free (base + (m + 2)) kAB * Assn.free (base + (m + 2) + kAB) (m - kAB) *
    Assn.free (base + (2 * m + 2)) K * Assn.free (base + (2 * m + 2) + K) (m - K) *
    Assn.free (base + (3 * m + 2)) K * Assn.free (base + (3 * m + 2) + K) (m - K) *
    Assn.free (base + (4 * m + 2)) (2 * K) * Assn.free (base + (4 * m + 2) + 2 * K) (2 * m - 2 * K) *
    Assn.free (base + (6 * m + 2)) K * Assn.free (base + (6 * m + 2) + K) (m - K) *
    Assn.free (base + (7 * m + 2)) K * Assn.free (base + (7 * m + 2) + K) (m - K) *
    Assn.free (base + (8 * m + 2)) (7 * V) * Assn.free (base + (8 * m + 2) + 7 * V) (14 * m - 7 * V) *
    Assn.free (base + (22 * m + 2)) K * Assn.free (base + (22 * m + 2) + K) (m - K) *
    Assn.free (base + (23 * m + 2)) kPhi * Assn.free (base + (23 * m + 2) + kPhi) (m - kPhi) *
    Assn.free (base + (24 * m + 2)) V * Assn.free (base + (24 * m + 2) + V) (2 * m - V) *
    Assn.free (base + (26 * m + 2)) K * Assn.free (base + (26 * m + 2) + K) (m - K) *
    Assn.free (base + (27 * m + 2)) 2 =
    Assn.free base (alg1ForScratchSize m) := by
  have j1 : Assn.free (base + 1) K * Assn.free (base + 1 + K) (m + 1 - K) =
      Assn.free (base + 1) (m + 1) := (free_split (a := base + 1) (by omega : K ≤ m + 1)).symm
  have j2 : Assn.free (base + (m + 2)) kAB * Assn.free (base + (m + 2) + kAB) (m - kAB) =
      Assn.free (base + (m + 2)) m := (free_split (a := base + (m + 2)) hkAB).symm
  have j3 : Assn.free (base + (2 * m + 2)) K * Assn.free (base + (2 * m + 2) + K) (m - K) =
      Assn.free (base + (2 * m + 2)) m := (free_split (a := base + (2 * m + 2)) hKle).symm
  have j4 : Assn.free (base + (3 * m + 2)) K * Assn.free (base + (3 * m + 2) + K) (m - K) =
      Assn.free (base + (3 * m + 2)) m := (free_split (a := base + (3 * m + 2)) hKle).symm
  have j5 : Assn.free (base + (4 * m + 2)) (2 * K) * Assn.free (base + (4 * m + 2) + 2 * K) (2 * m - 2 * K) =
      Assn.free (base + (4 * m + 2)) (2 * m) := (free_split (a := base + (4 * m + 2)) (by omega : 2 * K ≤ 2 * m)).symm
  have j6 : Assn.free (base + (6 * m + 2)) K * Assn.free (base + (6 * m + 2) + K) (m - K) =
      Assn.free (base + (6 * m + 2)) m := (free_split (a := base + (6 * m + 2)) hKle).symm
  have j7 : Assn.free (base + (7 * m + 2)) K * Assn.free (base + (7 * m + 2) + K) (m - K) =
      Assn.free (base + (7 * m + 2)) m := (free_split (a := base + (7 * m + 2)) hKle).symm
  have j8 : Assn.free (base + (8 * m + 2)) (7 * V) * Assn.free (base + (8 * m + 2) + 7 * V) (14 * m - 7 * V) =
      Assn.free (base + (8 * m + 2)) (14 * m) := (free_split (a := base + (8 * m + 2)) (by omega : 7 * V ≤ 14 * m)).symm
  have j9 : Assn.free (base + (22 * m + 2)) K * Assn.free (base + (22 * m + 2) + K) (m - K) =
      Assn.free (base + (22 * m + 2)) m := (free_split (a := base + (22 * m + 2)) hKle).symm
  have j10 : Assn.free (base + (23 * m + 2)) kPhi * Assn.free (base + (23 * m + 2) + kPhi) (m - kPhi) =
      Assn.free (base + (23 * m + 2)) m := (free_split (a := base + (23 * m + 2)) hkPhi).symm
  have j11 : Assn.free (base + (24 * m + 2)) V * Assn.free (base + (24 * m + 2) + V) (2 * m - V) =
      Assn.free (base + (24 * m + 2)) (2 * m) := (free_split (a := base + (24 * m + 2)) hV).symm
  have j12 : Assn.free (base + (26 * m + 2)) K * Assn.free (base + (26 * m + 2) + K) (m - K) =
      Assn.free (base + (26 * m + 2)) m := (free_split (a := base + (26 * m + 2)) hKle).symm
  rw [← free_forScr_rejoin_all base m, ← j1, ← j2, ← j3, ← j4, ← j5, ← j6, ← j7, ← j8, ← j9,
    ← j10, ← j11, ← j12]
  simp only [mul_assoc]

private def clearFreeTails (forScr m K kAB kPhi V : ℕ) : Assn :=
  Assn.free (forScr + 1 + K) (m + 1 - K) *
  Assn.free (forScr + (m + 2) + kAB) (m - kAB) *
  Assn.free (forScr + (2 * m + 2) + K) (m - K) *
  Assn.free (forScr + (3 * m + 2) + K) (m - K) *
  Assn.free (forScr + (4 * m + 2) + 2 * K) (2 * m - 2 * K) *
  Assn.free (forScr + (6 * m + 2) + K) (m - K) *
  Assn.free (forScr + (7 * m + 2) + K) (m - K) *
  Assn.free (forScr + (8 * m + 2) + 7 * V) (14 * m - 7 * V) *
  Assn.free (forScr + (22 * m + 2) + K) (m - K) *
  Assn.free (forScr + (23 * m + 2) + kPhi) (m - kPhi) *
  Assn.free (forScr + (24 * m + 2) + V) (2 * m - V) *
  Assn.free (forScr + (26 * m + 2) + K) (m - K)

private theorem alg1ForViewLiveMem_unfold_clear {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    (vNodeBase forScr : ℕ) (L : ForViewLiveState G Δ α β) (hVal : ForViewClearValid L) :
    alg1ForViewLiveMem vNodeBase forScr n m L =
      (forScr ↦ L.M.V) *
      Assn.list vNodeBase L.vNode *
      Assn.list (forScr + 1) L.M.edgeId *
      Assn.list (forScr + (m + 2)) L.abBits *
      Assn.list (forScr + (2 * m + 2)) L.eu *
      Assn.list (forScr + (3 * m + 2)) L.ev *
      Assn.list (forScr + (4 * m + 2)) L.actBuf *
      Assn.list (forScr + (6 * m + 2)) L.M.edgeLU *
      Assn.list (forScr + (7 * m + 2)) L.M.edgeLV *
      pathUF (forScr + (8 * m + 2)) L.M.V L.ufSt *
      Assn.list (forScr + (22 * m + 2)) L.eb *
      Assn.list (forScr + (23 * m + 2)) L.act *
      Assn.list (forScr + (24 * m + 2)) L.inc *
      Assn.list (forScr + (26 * m + 2)) L.out *
      clearFreeTails forScr m L.M.K L.kAB L.kPhi L.M.V *
      Assn.list (forScr + (27 * m + 2)) [0, 0] := by
  unfold alg1ForViewLiveMem alg1ForPrepMem alg1PrepABMem alg1PrepEndsMem alg1PrepMapMem clearFreeTails
  rw [L.M.edgeId_len, hVal.eu_len, hVal.ev_len, hVal.vNodeInv.actBuf_len, L.M.edgeLU_len, L.M.edgeLV_len]
  have hg : Assn.free (forScr + (27 * m + 2)) 2 = Assn.list (forScr + (27 * m + 2)) [0, 0] := rfl
  rw [hg]
  ac_rfl

private theorem clearFreeTails_rejoin (base m K kAB kPhi V : ℕ)
    (hKle : K ≤ m) (hkAB : kAB ≤ m) (hkPhi : kPhi ≤ m) (hV : V ≤ 2 * m) :
    (base ↦ 0) *
    Assn.free (base + 1) K *
    Assn.free (base + (m + 2)) kAB *
    Assn.free (base + (2 * m + 2)) K *
    Assn.free (base + (3 * m + 2)) K *
    Assn.free (base + (4 * m + 2)) (2 * K) *
    Assn.free (base + (6 * m + 2)) K *
    Assn.free (base + (7 * m + 2)) K *
    Assn.free (base + (8 * m + 2)) (7 * V) *
    Assn.free (base + (22 * m + 2)) K *
    Assn.free (base + (23 * m + 2)) kPhi *
    Assn.free (base + (24 * m + 2)) V *
    Assn.free (base + (26 * m + 2)) K *
    clearFreeTails base m K kAB kPhi V *
    Assn.free (base + (27 * m + 2)) 2 =
    Assn.free base (alg1ForScratchSize m) := by
  rw [← free_forScr_rejoin_split base m K kAB kPhi V hKle hkAB hkPhi hV]
  unfold clearFreeTails
  ac_rfl

private theorem alg1ForViewClear_cost_le (KClear KUnmap KAux V K kPhi kAB : ℕ)
    (hsum : kAB + kPhi = K) (hV : V ≤ 2 * K) :
    KClear * (V + K + kPhi + 1) + KUnmap * (V + K + 1) + KAux * (K + kAB + 1) + 160 ≤
      (4 * KClear + 3 * KUnmap + 2 * KAux + 50) * (K + 1) + 160 := by
  have h1 : KClear * (V + K + kPhi + 1) ≤ 4 * KClear * (K + 1) := by
    calc KClear * (V + K + kPhi + 1) ≤ KClear * (4 * (K + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * KClear * (K + 1) := by ring
  have h2 : KUnmap * (V + K + 1) ≤ 3 * KUnmap * (K + 1) := by
    calc KUnmap * (V + K + 1) ≤ KUnmap * (3 * (K + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * KUnmap * (K + 1) := by ring
  have h3 : KAux * (K + kAB + 1) ≤ 2 * KAux * (K + 1) := by
    calc KAux * (K + kAB + 1) ≤ KAux * (2 * (K + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * KAux * (K + 1) := by ring
  have h4 : (4 * KClear + 3 * KUnmap + 2 * KAux + 50) * (K + 1) =
      4 * KClear * (K + 1) + 3 * KUnmap * (K + 1) + 2 * KAux * (K + 1) + 50 * (K + 1) := by ring
  omega

theorem alg1ForViewClear_meets {w : ℕ} {p : Program}
    {f fForClear fUnmapVerts fClearAux KClear KUnmap KAux : ℕ}
    (hw : 26 < 2 ^ w)
    (hp : p.procs[f]? = some (alg1ForViewClear fForClear fUnmapVerts fClearAux))
    (h1 : Meets w p fForClear (pathUFForClearSpec.withCost fun x _ =>
      KClear * (x.1 + x.2.1 + x.2.2.1 + 1)))
    (h2 : Meets w p fUnmapVerts (pathUFUnmapVertsSpec.withCost fun x _ =>
      KUnmap * (x.2.1 + x.2.2.1 + 1)))
    (h3 : Meets w p fClearAux (alg1ForClearAuxSpec.withCost fun x _ =>
      KAux * (x.1.length + x.2.2.2.2.length + 1))) :
    Meets w p f (alg1ForViewClearSpec.withCost fun D _ =>
      (4 * KClear + 3 * KUnmap + 2 * KAux + 50) * (D.L.M.K + 1) + 160) := by
  sep_enter D with hVal
  have hKle : D.L.M.K ≤ D.m := hVal.K_le
  have hsum : D.L.kAB + D.L.kPhi = D.L.M.K := hVal.sum_eq
  have hV_le_2K : D.L.M.V ≤ 2 * D.L.M.K := hVal.vNodeInv.v_le_cap
  have hVN : VNodeInv D.n (2 * D.L.M.K) D.L.M.V D.L.vNode D.L.actBuf := hVal.vNodeInv
  have heIdL : D.L.M.edgeId.length = D.L.M.K := D.L.M.edgeId_len
  have hluL : D.L.M.edgeLU.length = D.L.M.K := D.L.M.edgeLU_len
  have hlvL : D.L.M.edgeLV.length = D.L.M.K := D.L.M.edgeLV_len
  have hactBufL : D.L.actBuf.length = 2 * D.L.M.K := hVal.vNodeInv.actBuf_len
  have habL : D.L.abBits.length = D.L.kAB := hVal.abBits_len
  have heuL : D.L.eu.length = D.L.M.K := hVal.eu_len
  have hevL : D.L.ev.length = D.L.M.K := hVal.ev_len
  have houtL : D.L.out.length = D.L.M.K := hVal.out_len
  have hebL : D.L.eb.length = D.L.M.K := hVal.eb_len
  have hactL : D.L.act.length = D.L.kPhi := hVal.act_len
  have hincL : D.L.inc.length = D.L.M.V := hVal.inc_len
  sep_apply (alg1ForViewLiveMem_unfold_clear vNodeBase forScr D.L hVal).le
  sep_words
  have hguard_w : forScr + (27 * D.m + 2) + 2 ≤ 2 ^ w := by
    have hne : ([0, 0] : List ℕ) ≠ [] := by simp
    have := ‹([0, 0] : List ℕ) ≠ [] → forScr + (27 * D.m + 2) + ([0, 0] : List ℕ).length ≤ 2 ^ w› hne
    simpa using this
  have hguard_back : Assn.list (forScr + (27 * D.m + 2)) [0, 0] =
      Assn.free (forScr + (27 * D.m + 2)) 2 := rfl
  sep_apply hguard_back.le
  -- Step through pointer computations (only 16 atoms active!)
  sep_step; sep_step; sep_step; subst hK
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Call 1: `fForClear`
  sep_step from (D.L.M.V, D.L.M.K, D.L.kPhi, D.L.ufSt, D.L.eb, D.L.act, D.L.inc)
  -- Call 2: `fUnmapVerts`
  sep_step from (D.n, D.L.M.V, D.L.M.K, D.L.vNode, D.L.actBuf, D.L.M.edgeLU, D.L.M.edgeLV)
  -- Call 3: `fClearAux`
  sep_step from (D.L.M.edgeId, D.L.eu, D.L.ev, D.L.out, D.L.abBits)
  -- Rejoin ALL pieces into `Assn.free forScr (alg1ForScratchSize D.m)` in one step!
  have hrejoin := clearFreeTails_rejoin forScr D.m D.L.M.K D.L.kAB D.L.kPhi D.L.M.V
    hKle (by omega) (by omega) (by omega)
  rw [← heIdL, ← habL] at hrejoin
  sep_apply hrejoin.le
  sep_run
  have hcost := alg1ForViewClear_cost_le KClear KUnmap KAux D.L.M.V D.L.M.K D.L.kPhi D.L.kAB hsum hV_le_2K
  rw [heIdL, habL]
  push_cast at hcost ⊢
  linarith only [hcost]

/-! ### 4. Module bundle `alg1ForViewMod` -/

/-- Non-recursive, `NoRand` module bundling all view-based `for`-loop procedures (callers before
callees). Calls `alg1ForFillEnds`, `alg1ForClearAux`, and `sec3DSMods` (`pathUFForMod`,
`bipColorMod`). -/
def alg1ForViewMod : Module String :=
  ⟨[ ("alg1ForViewSetup", fun idx =>
      alg1ForViewSetup (idx "alg1ForViewPrep") (idx "alg1ForViewInitUF"))
  , ("alg1ForViewPrep", fun idx =>
      alg1ForViewPrep (idx "alg1ForViewExtractAB") (idx "alg1ForCopyPhi")
        (idx "alg1ForFillEnds") (idx "pathUFMapVerts"))
  , ("alg1ForViewInitUF", fun idx =>
      alg1ForViewInitUF (idx "pathUFInitActInc") (idx "pathUFInitAB"))
  , ("alg1ForViewStep", fun idx =>
      alg1ForViewStep (idx "pathUFForStep"))
  , ("alg1ForViewWriteBack", fun idx =>
      alg1ForViewWriteBack (idx "pathUFReadout") (idx "bipViewSetColor"))
  , ("alg1ForViewClear", fun idx =>
      alg1ForViewClear (idx "pathUFForClear") (idx "pathUFUnmapVerts") (idx "alg1ForClearAux"))
  , ("alg1ForViewExtractAB", fun _ => alg1ForViewExtractAB)
  , ("alg1ForCopyPhi", fun _ => alg1ForCopyPhi)
  ]⟩

theorem alg1ForViewMod_names_nodup : (alg1ForViewMod.procs.map Prod.fst).Nodup := by
  decide

theorem alg1ForViewMod_noRand : alg1ForViewMod.NoRand := by
  unfold alg1ForViewMod; wram_no_rand

end Sec3

end Vizing
