module

public import Vizing.DS9.ColoringInit
public import Vizing.DS9.UCompClearDict
public import Vizing.DS9.UCompDelete
public import Vizing.DS.IdxSet

/-!
# Section 9 u-component data structure: `O(m' + κ)` initialization and zeroed teardown

Implements and verifies `Initialize_U` (Section 5.2, Section 9; `ds.tex`) and its matching zeroed
teardown, plus combined `ds9Init` / `ds9Clear` and a contiguous `O(m' + κ)` scratch layout — never
scanning all of `V`:

* `uInit (fIdxInit fColInitVSet) (cH, uH)`: initializes `uCompDS` for `U = ∅` from zeroed arrays
  in `O(m')` time (`MeetsPriv`, zero dictionary calls), reusing `colInitVSet` to populate
  `\overline{C}_U(u) = miss_χ(u) ∩ [cap(u)]`, and proves `EdgeGraph.IsInitializeResult ∅`.
* `uClear (fDictDel fVSetClear fIdxClear fZero) (uH)`: tears down `uCompDS` in `O(m' + κ)` oracle
  time (`OMeets`), deleting all tag-`1` (`ψ`) keys from the shared dictionary and returning every
  memory region (including the `O(n)` array `addrCbar`) completely zeroed (`Assn.free`) without
  scanning `V`.
* `ds9Init` and `ds9Clear`: combined `O(m' + κ)` initialization and teardown of `coloringDS * uCompDS`
  under the dictionary oracle (`OMeets`), taking and restoring `dictReadyState` (which is
  `dictCleanState` in `.simple` mode).
* `UCompCfg.ofScratch` and `free_split_ucomp`: contiguous `28 * m' + κ + 21`-word scratch layout
  for `UCompDS` (excluding the reusable `O(n)` zeroed array `addrCbar`).

Departure from the paper: Section 9 (`ds.tex`) describes initializing vertex-indexed structures by
scanning all of `V`, which takes `O(n + m')` time and would cost `O(n Δ)` across the subproblems of
Lemma 10.4. Instead, `uInit` and `ds9Init` start from zeroed vertex arrays (`addrCbar`, `degArr`,
`addrMiss`) and populate `cbarSet` via `colInitVSet` by scanning only the active endpoints of the
`m'` subgraph edges (with `uClear`/`ds9Clear` zeroing back only touched entries), keeping
initialization and teardown in `O(m' + κ)` time. See `corrections/paper.md`, "Section 9,
initialization and isolated vertices".
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### Empty `UCompInv` and helper lemmas -/

theorem fanIdSet_none (m : ℕ) : fanIdSet m (fun _ => none) = ∅ := by
  ext id; simp [mem_fanIdSet]

theorem ueBucket_none (m : ℕ) : ueBucket m (fun _ => none) = fun _ => none := by
  funext id; simp [ueBucket]

theorem UCompInv.empty {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {ds : DictState}
    (hm : uCfg.m = cCfg.m) (hκ : uCfg.κ = cCfg.κ)
    (hdict : uCfg.dictH = cCfg.dictH) (hdictK : uCfg.dictK = cCfg.dictK)
    (hE : G.edges = Finset.range cCfg.m)
    (hends_lt : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n)
    (hpsi : ∀ u c, ds (keyPsi u c) = none)
    (hopen : ds (3, 0) = some uCfg.dictH)
    (hcap : ds (3, 1) = some uCfg.dictK)
    (hcap_ge : 16 * cCfg.m ≤ uCfg.dictK)
    (htag2 : cCfg.mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none)
    (hfit : DictColorsFit cCfg.mode cCfg.κ ds)
    (hkfit : DictKeysFit cCfg.mode cCfg.n ds) :
    UCompInv cCfg uCfg G ∅ (fun _ => none) ds 0 0
      (List.replicate (8 * cCfg.m) 0) (List.replicate cCfg.m 0) (List.replicate cCfg.m 0) where
  m_eq := hm
  κ_eq := hκ
  dict_eq := hdict
  dictK_eq := hdictK
  edges_eq := hE
  ends_lt := hends_lt
  struct_sep := ⟨fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _),
    fun _ _ h => absurd h (Finset.notMem_empty _)⟩
  fresh_le := Nat.zero_le _
  freeTop_le := le_rfl
  id_ge_fresh _ _ := rfl
  id_mem_U _ _ h := nomatch h
  U_mem_id _ h := absurd h (Finset.notMem_empty _)
  id_inj _ _ _ h := nomatch h
  freeL_len := List.length_replicate
  free_nodup := by simp
  free_mem_iff id := by simp
  free_zero k _ hk := by rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
  compRecL_len := List.length_replicate
  compRecL_eq id hid j hj := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    simp only [compRecord]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  ownerL_len := List.length_replicate
  ownerL_pos e he id := by
    rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]
    simp
  ownerL_zero e he := by
    rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]
    simp
  psiDict u c := ⟨fun id h => (by rw [hpsi u c] at h; cases h),
    fun _ _ _ h => nomatch h⟩
  dictOpen := hopen
  dictCap := hcap
  dictCap_ge := hcap_ge
  tag2_empty := htag2
  dictColorsFit := hfit
  dictKeysFit := hkfit

/-! ### Opaque `coloringDS` consequence of `colInitVSet` -/

/-- Opaque-`coloringDS` specification of `colInitVSet`: populates `vsets vsH vsCfg VSetState.empty`
into `vsets vsH vsCfg (missVSetState cCfg G χ)` without unpacking `coloringDS` in the caller. -/
def colInitVSetColoringSpec (w : ℕ) :
    Spec (ColoringCfg × VSetCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, vsCfg, G, χ, ds) args => ⨆ (cH : ℕ) (vsH : ℕ),
    ⌜args = [cH, vsH] ∧
      vsCfg.n = cfg.n ∧ vsCfg.maxT = 2 * cfg.m ∧ vsCfg.poolCap = 12 * cfg.m ∧
      (∀ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤ cfg.κ)⌝ *
    coloringDS w cH cfg G χ ds * vsets vsH vsCfg VSetState.empty
  post := fun (cfg, vsCfg, G, χ, ds) args v => ⨆ (cH : ℕ) (vsH : ℕ),
    ⌜args = [cH, vsH] ∧ v = 0 ∧ (∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n)⌝ *
    coloringDS w cH cfg G χ ds * vsets vsH vsCfg (missVSetState cfg G χ)

theorem colInitVSet_coloringDS_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hColInitVSet : MeetsPriv w p f ((colInitVSetSpec w).withCost fun x _ => 1150 * x.1.m + 140)) :
    MeetsPriv w p f ((colInitVSetColoringSpec w).withCost fun x _ => 1150 * x.1.m + 140) := by
  intro isPriv
  rcases hColInitVSet isPriv with ⟨body, hbody, htri⟩
  refine ⟨body, hbody, fun ⟨cfg, vsCfg, G, χ, ds⟩ args ds₀ => ?_⟩
  dsimp only [Spec.toOSpec, Spec.withCost, colInitVSetColoringSpec]
  have hpre_split : ∀ ρ ds₁,
      ⌜ρ = argRegs args ∧ ds₁ = ds₀⌝ *
        ((⨆ (cH : ℕ), ⨆ (vsH : ℕ),
            ⌜args = [cH, vsH] ∧ vsCfg.n = cfg.n ∧ vsCfg.maxT = 2 * cfg.m ∧
              vsCfg.poolCap = 12 * cfg.m ∧
              (∀ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤ cfg.κ)⌝ *
            coloringDS w cH cfg G χ ds * vsets vsH vsCfg VSetState.empty) *
          Assn.credits ↑(1150 * cfg.m + 140)) ≤
      (⨆ (cH : ℕ), ⨆ (vsH : ℕ), ⨆ (uL : List ℕ), ⨆ (vL : List ℕ),
        ⨆ (degL : List ℕ), ⨆ (activeL : List ℕ), ⨆ (phiL : List ℕ), ⨆ (actLen : ℕ),
        ⌜ColoringGraphInv cfg G uL vL degL activeL actLen ∧
          ColoringStateInv cfg G χ phiL ds ∧ ColoringWordOk w cfg ∧
          args = [cH, vsH] ∧ vsCfg.n = cfg.n ∧ vsCfg.maxT = 2 * cfg.m ∧
          vsCfg.poolCap = 12 * cfg.m ∧
          (∀ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤ cfg.κ)⌝ *
        ((⌜ρ = argRegs args ∧ ds₁ = ds₀⌝ *
          ((colInitVSetSpec w).withCost fun x _ => 1150 * x.1.m + 140).pre
            (cfg, vsCfg, G, χ, uL, vL, degL, activeL, phiL, actLen) args) *
          (dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
            colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
            vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ)))) * Assn.gc := by
    intro ρ ds₁
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Assn.iSup_mul, Assn.mul_iSup]
    refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun vsH => ?_
    rw [coloringDS_eq]
    simp only [Assn.mul_iSup, Assn.iSup_mul]
    refine Assn.iSup_le_iff'.mpr fun uL => Assn.iSup_le_iff'.mpr fun vL =>
      Assn.iSup_le_iff'.mpr fun degL => Assn.iSup_le_iff'.mpr fun activeL =>
      Assn.iSup_le_iff'.mpr fun phiL => Assn.iSup_le_iff'.mpr fun actLen => ?_
    refine le_trans ?_ (Assn.le_iSup_of cH (Assn.le_iSup_of vsH (Assn.le_iSup_of uL
      (Assn.le_iSup_of vL (Assn.le_iSup_of degL (Assn.le_iSup_of activeL
      (Assn.le_iSup_of phiL (Assn.le_iSup_of actLen le_rfl))))))))
    dsimp only [Spec.withCost, colInitVSetSpec]
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hρ => ?_
    refine Assn.pure_mul_le.mpr fun hargs => ?_
    refine Assn.pure_mul_le.mpr fun ⟨hG, hS, hW⟩ => ?_
    refine Assn.le_pure_mul ⟨hG, hS, hW, hargs⟩ ?_
    rw [Assn.pure_of_holds hρ, one_mul]
    have hrearr :
        Assn.list cH (cfg.header actLen) * (Assn.list cfg.uArr uL * (Assn.list cfg.vArr vL *
          (Assn.list cfg.degArr degL * (Assn.list cfg.activeArr activeL * (Assn.list cfg.phiArr phiL *
          (dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
          (colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
          (vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ) *
          (vsets vsH vsCfg VSetState.empty * Assn.credits ↑(1150 * cfg.m + 140)))))))))) =
        (Assn.list cH (cfg.header actLen) * (Assn.list cfg.uArr uL * (Assn.list cfg.vArr vL *
            (Assn.list cfg.degArr degL * (Assn.list cfg.activeArr activeL * (Assn.list cfg.phiArr phiL *
            vsets vsH vsCfg VSetState.empty)))))) *
          (Assn.credits ↑(1150 * cfg.m + 140) *
            (dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
              (colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
              vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ)))) := by ac_rfl
    rw [hrearr]
    refine Assn.mul_le_mul_of_le ?_ le_rfl
    refine le_trans ?_ (Assn.le_iSup_of cH (Assn.le_iSup_of vsH le_rfl))
    have hpure : args = [cH, vsH] ∧ vsCfg.n = cfg.n ∧ vsCfg.maxT = 2 * cfg.m ∧
        vsCfg.poolCap = 12 * cfg.m ∧ ColoringGraphInv cfg G uL vL degL activeL actLen ∧
        G.IsPartialColoring cfg.κ χ ∧ phiL.length = cfg.m ∧
        (∀ e < cfg.m, phiL.getD e 0 = (χ e).getD 0) ∧
        (∀ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤ cfg.κ) ∧
        ColoringWordOk w cfg :=
      ⟨hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1, hG, hS.proper, hS.phiL_len, hS.phiL_eq,
        hargs.2.2.2.2, hW⟩
    simp only [Assn.pure_of_holds hpure, one_mul]
    exact le_rfl
  refine OTri.mono_pre ?_ (fun ρ ds₁ => hpre_split ρ ds₁)
  refine OTri.gc_pre ?_
  refine OTri.exists_pre fun cH => OTri.exists_pre fun vsH =>
    OTri.exists_pre fun uL => OTri.exists_pre fun vL =>
    OTri.exists_pre fun degL => OTri.exists_pre fun activeL =>
    OTri.exists_pre fun phiL => OTri.exists_pre fun actLen => ?_
  refine OTri.pure_pre fun ⟨hG, hS, hW, hargs, hvn, hvm, hvp, hcap⟩ => ?_
  let F : Assn :=
    dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
    colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
    vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ)
  have hcall := (htri (cfg, vsCfg, G, χ, uL, vL, degL, activeL, phiL, actLen) args ds₀).frame F
  refine (hcall.conseq (fun _ _ => Assn.le_mul_gc _) fun o _ ds' => ?_)
  dsimp only [Spec.toOSpec, Spec.withCost, colInitVSetSpec, F]
  conv_lhs => simp only [Assn.mul_iSup, Assn.iSup_mul]
  refine Assn.iSup_le_iff'.mpr fun cH' => Assn.iSup_le_iff'.mpr fun vsH' => ?_
  have h1 :
      ⌜ds' = ds₀⌝ *
        (⌜args = [cH', vsH'] ∧ o.value = 0⌝ *
          Assn.list cH' (cfg.header actLen) * Assn.list cfg.uArr uL * Assn.list cfg.vArr vL *
          Assn.list cfg.degArr degL * Assn.list cfg.activeArr activeL * Assn.list cfg.phiArr phiL *
          vsets vsH' vsCfg (missVSetState cfg G χ)) *
        (dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
          colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
          vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ)) ≤
      ⌜ds' = ds₀⌝ *
        (⨆ (cH₁ : ℕ), ⨆ (vsH₁ : ℕ),
          ⌜args = [cH₁, vsH₁] ∧ o.value = 0 ∧ (∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n)⌝ *
          coloringDS w cH₁ cfg G χ ds * vsets vsH₁ vsCfg (missVSetState cfg G χ)) * Assn.gc := by
    have hrearr :
        ⌜ds' = ds₀⌝ *
          (⌜args = [cH', vsH'] ∧ o.value = 0⌝ *
            Assn.list cH' (cfg.header actLen) * Assn.list cfg.uArr uL * Assn.list cfg.vArr vL *
            Assn.list cfg.degArr degL * Assn.list cfg.activeArr activeL * Assn.list cfg.phiArr phiL *
            vsets vsH' vsCfg (missVSetState cfg G χ)) *
          (dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
            colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
            vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ)) =
        ⌜ds' = ds₀⌝ * (⌜args = [cH', vsH'] ∧ o.value = 0⌝ *
          ((Assn.list cH' (cfg.header actLen) * Assn.list cfg.uArr uL * Assn.list cfg.vArr vL *
            Assn.list cfg.degArr degL * Assn.list cfg.activeArr activeL * Assn.list cfg.phiArr phiL *
            dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
            colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
            vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ)) *
          vsets vsH' vsCfg (missVSetState cfg G χ))) := by ac_rfl
    rw [hrearr]
    refine Assn.pure_mul_le.mpr fun hds' => Assn.pure_mul_le.mpr fun hpost => ?_
    have hends_lt : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n := fun e he x hx => by
      have he_lt := Finset.mem_range.mp (hG.edges_eq ▸ he)
      obtain ⟨hu, hv, hend⟩ := hG.ends_eq e he_lt
      rw [hend, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hintro := coloringDS_intro (w := w) (cH := cH') hG hS hW
    calc (Assn.list cH' (cfg.header actLen) * Assn.list cfg.uArr uL * Assn.list cfg.vArr vL *
            Assn.list cfg.degArr degL * Assn.list cfg.activeArr activeL * Assn.list cfg.phiArr phiL *
            dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ) *
            colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ) *
            vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ)) *
          vsets vsH' vsCfg (missVSetState cfg G χ)
        ≤ (coloringDS w cH' cfg G χ ds * Assn.gc) * vsets vsH' vsCfg (missVSetState cfg G χ) :=
          Assn.mul_le_mul_of_le hintro le_rfl
      _ = coloringDS w cH' cfg G χ ds * vsets vsH' vsCfg (missVSetState cfg G χ) * Assn.gc := by ac_rfl
      _ ≤ ⌜ds' = ds₀⌝ *
            (⨆ (cH₁ : ℕ), ⨆ (vsH₁ : ℕ),
              ⌜args = [cH₁, vsH₁] ∧ o.value = 0 ∧ (∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n)⌝ *
              coloringDS w cH₁ cfg G χ ds * vsets vsH₁ vsCfg (missVSetState cfg G χ)) * Assn.gc := by
          refine Assn.mul_le_mul_of_le ?_ le_rfl
          rw [Assn.pure_of_holds hds', one_mul]
          refine le_trans ?_ (Assn.le_iSup_of cH' (Assn.le_iSup_of vsH' le_rfl))
          rw [Assn.pure_of_holds ⟨hpost.1, hpost.2, hends_lt⟩, one_mul]
  have hds' : (ds' = ds₀) = True := eq_true (Subsingleton.elim _ _)
  simpa only [hds'] using h1

/-! ### `uInit`: `O(m')` initialization of `UCompDS` (never scans `V`) -/

/-- Initialize `UCompDS` for `U = ∅` in `O(m')` time (`MeetsPriv`, zero dictionary calls).
Assumes `uH` already holds `uCfg.header 0 0` and `uCfg.cbarH` is already initialized as an empty
`VertexSets` (`vsetsInit`). -/
wram_def uInit (fIdxInit fColInitVSet : ℕ) (cH, uH) {
  m := mem[uH + 10]
  af := mem[uH + 5]
  cbarH := mem[uH + 9]
  r := fIdxInit(af, m)
  r := fColInitVSet(cH, cbarH)
  return 0
}

/-- Specification of `uInit`: constructs `uCompDS` for `U = ∅` (proving `EdgeGraph.IsInitializeResult
∅`) from zeroed scratch arrays in `O(m')` time without ever scanning `V`. -/
def uInitSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cCfg, uCfg, G, χ, ds) args => ⨆ (cH : ℕ) (uH : ℕ),
    ⌜args = [cH, uH] ∧
      uCfg.m = cCfg.m ∧ uCfg.κ = cCfg.κ ∧ uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
      (∀ u ∈ activeVerts G cCfg.n, cCfg.mode.cap cCfg.κ (G.deg u) ≤ cCfg.κ) ∧
      (∀ u c, ds (keyPsi u c) = none) ∧
      UCompWordOk w cCfg uCfg⌝ *
    coloringDS w cH cCfg G χ ds *
    Assn.list uH (uCfg.header 0 0) *
    Assn.free uCfg.compRec (8 * uCfg.m) *
    Assn.free uCfg.freeId uCfg.m *
    Assn.free uCfg.edgeOwner uCfg.m *
    Assn.free uCfg.activeFans (2 * uCfg.m + 2) *
    Assn.free uCfg.ueHead (uCfg.κ + 1) *
    Assn.free uCfg.uePrev uCfg.m *
    Assn.free uCfg.ueNext uCfg.m *
    vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) VSetState.empty
  post := fun (cCfg, uCfg, G, χ, ds) args v => ⨆ (cH : ℕ) (uH : ℕ),
    ⌜args = [cH, uH] ∧ v = 0 ∧ EdgeGraph.IsInitializeResult (V := ℕ) (E := ℕ) ∅⌝ *
    coloringDS w cH cCfg G χ ds *
    uCompDS w uH cCfg uCfg G χ ∅ (fun _ => none) ds

/-- `O(m')` initialization of `UCompDS` (`Initialize_U`, Section 5.2 and Section 9, `ds.tex`).

Departure from the paper: Starts from zeroed vertex arrays (`addrCbar`) and populates `cbarSet` by
scanning only the active endpoints of the `m'` subgraph edges instead of scanning all of `V`,
avoiding an `O(n Δ)` overhead across the subproblems of Lemma 10.4. See `corrections/paper.md`,
"Section 9, initialization and isolated vertices". -/
theorem uInit_meetsPriv {w : ℕ} {p : Program} {f fIdxInit fColInitVSet : ℕ}
    (hw : 10 < 2 ^ w)
    (hp : p.procs[f]? = some (uInit fIdxInit fColInitVSet))
    (hIdxInit : MeetsPriv w p fIdxInit (idxSetInitSpec.withCost fun _ _ => 12))
    (hColInitVSet : MeetsPriv w p fColInitVSet ((colInitVSetSpec w).withCost fun x _ => 1150 * x.1.m + 140)) :
    MeetsPriv w p f ((uInitSpec w).withCost fun x _ => 1150 * x.1.m + 200) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxInit' := hIdxInit isPriv
  have hColInitVSet' := colInitVSet_coloringDS_meetsPriv hColInitVSet isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, ds⟩ with hm hκ hdict hdictK hcap_le hpsi hWu
  sep_words
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have hopen_c : ds (3, 0) = some cCfg.dictH := by assumption
  have hcap_c : ds (3, 1) = some cCfg.dictK := by assumption
  have hcap_ge_c : 16 * cCfg.m ≤ cCfg.dictK := by assumption
  have htag2_c : cCfg.mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none := by assumption
  have hfit_c : DictColorsFit cCfg.mode cCfg.κ ds := by assumption
  have hkfit_c : DictKeysFit cCfg.mode cCfg.n ds := by assumption
  have hopen_u : ds (3, 0) = some uCfg.dictH := hdict.symm ▸ hopen_c
  have hcap_u : ds (3, 1) = some uCfg.dictK := hdictK.symm ▸ hcap_c
  have hcap_ge_u : 16 * cCfg.m ≤ uCfg.dictK := hdictK.symm ▸ hcap_ge_c
  sep_step; dsimp [UCompCfg.header] at hm_1; subst hm_1
  sep_step; dsimp [UCompCfg.header] at haf; subst haf
  sep_step; dsimp [UCompCfg.header] at hcbarH; subst hcbarH
  sep_step from uCfg.m
  have hvn : (uCfg.cbarVSetCfg cCfg.n).n = cCfg.n := rfl
  have hvm : (uCfg.cbarVSetCfg cCfg.n).maxT = 2 * cCfg.m := by simp [UCompCfg.cbarVSetCfg, hm]
  have hvp : (uCfg.cbarVSetCfg cCfg.n).poolCap = 12 * cCfg.m := by simp [UCompCfg.cbarVSetCfg, hm]
  sep_step from (cCfg, uCfg.cbarVSetCfg cCfg.n, G, χ, ds) with hends_lt
  -- Assemble `uCompDS`
  sep_apply dllBuckets_of_free uCfg.ueHead uCfg.uePrev uCfg.ueNext (uCfg.κ + 1) uCfg.m
  rw [← ueBucket_none uCfg.m, ← fanIdSet_none uCfg.m, ← cbarVSetState_empty cCfg G χ]
  have hI_empty := UCompInv.empty (cCfg := cCfg) (uCfg := uCfg) (G := G) (ds := ds)
    hm hκ hdict hdictK hE hends_lt hpsi hopen_u hcap_u hcap_ge_u htag2_c hfit_c hkfit_c
  have hcomp_free : Assn.free uCfg.compRec (8 * uCfg.m) = Assn.list uCfg.compRec (List.replicate (8 * cCfg.m) 0) := by
    rw [Assn.free, hm]
  have hfree_free : Assn.free uCfg.freeId uCfg.m = Assn.list uCfg.freeId (List.replicate cCfg.m 0) := by
    rw [Assn.free, hm]
  have hown_free : Assn.free uCfg.edgeOwner uCfg.m = Assn.list uCfg.edgeOwner (List.replicate cCfg.m 0) := by
    rw [Assn.free, hm]
  rw [hcomp_free, hfree_free, hown_free]
  sep_apply uCompDS_intro (w := w) (uH := uH) (χ := χ) hI_empty hWu
  have hinit : EdgeGraph.IsInitializeResult (V := ℕ) (E := ℕ) ∅ := rfl
  sep_step

/-! ### `uClear`: `O(m' + κ)` zeroed teardown of `UCompDS` (never scans `V`) -/

private theorem totalCard_le_half_poolUsed {cfg : VSetCfg} {st : VSetState}
    {ts addr touched : List ℕ} (hI : VSetInv cfg st ts addr touched) :
    2 * st.totalCard ≤ st.poolUsed := by
  unfold VSetState.totalCard VSetState.poolUsed
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hsub : st.S u ⊆ Finset.Icc 1 (st.cap u) := fun c hc =>
    Finset.mem_Icc.mpr (hI.subset_Icc u (hI.mem_ts_iff.mpr hu) c hc)
  have hle : (st.S u).card ≤ st.cap u :=
    (Finset.card_le_card hsub).trans (by simp)
  omega

private theorem extract_vsets_totalCard {h : ℕ} {cfg : VSetCfg} {st : VSetState} :
    vsets h cfg st ≤ ⌜2 * st.totalCard ≤ cfg.poolCap ∧ st.T.card ≤ cfg.maxT⌝ * vsets h cfg st * Assn.gc := by
  conv_lhs => rw [vsets_eq]
  refine Assn.iSup_le_iff'.mpr fun ts => Assn.iSup_le_iff'.mpr fun addr =>
    Assn.iSup_le_iff'.mpr fun touched => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun hI => ?_
  have h1 : 2 * st.totalCard ≤ cfg.poolCap :=
    le_trans (totalCard_le_half_poolUsed hI) (hI.span_eq_poolUsed ▸ hI.span_le)
  have h2 : st.T.card ≤ cfg.maxT := hI.length_eq_card ▸ hI.len_le
  have hintro := vsets_intro (h := h) hI
  simp only [mul_assoc] at hintro
  exact Assn.le_pure_mul ⟨h1, h2⟩ hintro

/-- Tear down `UCompDS` in `O(m' + κ)` oracle time, deleting all tag-1 (`ψ`) keys from the
shared dictionary (preserving tags `0`, `2`, and `3`) and returning every memory region (including
`addrCbar`) completely zeroed (`Assn.free`) without scanning `V`. -/
wram_def uClear (fDictDel fVSetClear fIdxClear fZero : ℕ) (uH) {
  fr := mem[uH]
  compRec := mem[uH + 2]
  D := mem[uH + 12]
  for id in 0 .. fr {
    base := compRec + 8 * id
    k := mem[base]
    if k == 1 {
      u := mem[base + 1]
      alpha := mem[base + 6]
      r := fDictDel(D, 4 * u + 1, alpha)
    } else {
      if k == 2 {
        u := mem[base + 1]
        v := mem[base + 2]
        wv := mem[base + 3]
        alpha := mem[base + 6]
        beta := mem[base + 7]
        r := fDictDel(D, 4 * u + 1, alpha)
        r := fDictDel(D, 4 * v + 1, beta)
        r := fDictDel(D, 4 * wv + 1, beta)
      }
    }
  }
  m := mem[uH + 10]
  κ := mem[uH + 11]
  freeId := mem[uH + 3]
  edgeOwner := mem[uH + 4]
  af := mem[uH + 5]
  ueHead := mem[uH + 6]
  uePrev := mem[uH + 7]
  ueNext := mem[uH + 8]
  cbarH := mem[uH + 9]
  r := fVSetClear(cbarH)
  r := fIdxClear(af)
  r := fZero(compRec, 8 * m)
  r := fZero(freeId, m)
  r := fZero(edgeOwner, m)
  r := fZero(ueHead, κ + 1)
  r := fZero(uePrev, m)
  r := fZero(ueNext, m)
  r := fZero(uH, 13)
  return 0
}

/-- Specification of `uClear`: returns every memory region owned by `uCompDS` completely zeroed
(`Assn.free`), deletes all tag-1 keys from the shared dictionary, preserves all non-tag-1 keys
(`DictPreservesNonPsi ds ds'`), and records the preserved handle, capacity, and simple-mode tag-2
emptiness, in `O(m' + κ)` oracle time without scanning `V`. -/
def uClearSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds => ⨆ (uH : ℕ),
    ⌜args = [uH]⌝ * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, _, _, _, _) args ds v ds' => ⨆ (uH : ℕ),
    ⌜args = [uH] ∧ v = 0 ∧
      DictPreservesNonPsi ds ds' ∧
      ds' (3, 0) = some uCfg.dictH ∧ ds' (3, 1) = some uCfg.dictK ∧
      (∀ k, k.1 % 4 = 1 → ds' k = none) ∧
      (cCfg.mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k = none)⌝ *
    Assn.free uH 13 *
    Assn.free uCfg.compRec (8 * uCfg.m) *
    Assn.free uCfg.freeId uCfg.m *
    Assn.free uCfg.edgeOwner uCfg.m *
    Assn.free uCfg.activeFans (2 * uCfg.m + 2) *
    Assn.free uCfg.ueHead (uCfg.κ + 1) *
    Assn.free uCfg.uePrev uCfg.m *
    Assn.free uCfg.ueNext uCfg.m *
    Assn.free uCfg.cbarH 5 *
    Assn.free uCfg.addrCbar cCfg.n *
    Assn.free uCfg.touchedCbar (2 * uCfg.m) *
    Assn.free uCfg.poolCbar (12 * uCfg.m)

theorem uClear_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct) {p : Program}
    {f fVSetClear fIdxClear fZero : ℕ}
    (hw : 13 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uClear dp.fDelete fVSetClear fIdxClear fZero))
    (isPriv : ℕ → Bool)
    (hVSetClear : OMeets (rdictOracle w dp isPriv) w p fVSetClear
      ((vsetsClearSpec.withCost fun x _ => 55 * x.2.totalCard + 115 * x.2.T.card + 100).toOSpec DictState))
    (hIdxClear : OMeets (rdictOracle w dp isPriv) w p fIdxClear
      ((idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45).toOSpec DictState))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uClearSpec w).withCost fun x _ => 990 * x.2.1.m + 30 * x.2.1.κ + 710) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  sep_apply extract_vsets_totalCard (h := uCfg.cbarH)
    (cfg := uCfg.cbarVSetCfg cCfg.n) (st := cbarVSetState cCfg G χ U)
  have htotal_le : (cbarVSetState cCfg G χ U).totalCard ≤ 6 * uCfg.m := by
    have h2 : 2 * (cbarVSetState cCfg G χ U).totalCard ≤ (uCfg.cbarVSetCfg cCfg.n).poolCap := by assumption
    dsimp [UCompCfg.cbarVSetCfg] at h2; omega
  have hT_le : (cbarVSetState cCfg G χ U).T.card ≤ 2 * uCfg.m := by
    have ht : (cbarVSetState cCfg G χ U).T.card ≤ (uCfg.cbarVSetCfg cCfg.n).maxT := by assumption
    dsimp [UCompCfg.cbarVSetCfg] at ht; exact ht
  have hfan_le : (fanIdSet uCfg.m idMap).card ≤ uCfg.m :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hfresh_le := hI.fresh_le
  have hrec_len := hI.compRecL_len
  have hcomp_len : compRecL.length = 8 * uCfg.m := by rw [hI.compRecL_len, hI.m_eq]
  have hfree_len : freeL.length = uCfg.m := by rw [hI.freeL_len, hI.m_eq]
  have hown_len : ownerL.length = uCfg.m := by rw [hI.ownerL_len, hI.m_eq]
  have h8m_lt : 8 * uCfg.m < 2 ^ w := hW.rec_lt
  have hκ1_lt : uCfg.κ + 1 < 2 ^ w := hW.κ_lt
  have hm_eq := hI.m_eq
  sep_step; dsimp [UCompCfg.header] at hfr; rcases hfr.symm with rfl
  sep_step; dsimp [UCompCfg.header] at hcompRec; subst hcompRec
  sep_step; dsimp [UCompCfg.header] at hD; subst hD
  have hds0 : ds = psiDictSuffix ds 0 := (psiDictSuffix_zero ds).symm
  sep_for (fun id (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[uH, freshId, uCfg.compRec, uCfg.dictH, id,
        s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2,
        0, 0, 0, 0, 0, 0, 0, 0, 0],
      psiDictSuffix ds id, id ≤ freshId,
      95 * (freshId - id) + 880 * uCfg.m + 30 * uCfg.κ + 650,
      [Assn.list uH (uCfg.header freshId freeTop),
        Assn.list uCfg.compRec compRecL,
        Assn.list uCfg.freeId freeL,
        Assn.list uCfg.edgeOwner ownerL,
        idxSet uCfg.activeFans uCfg.m (fanIdSet uCfg.m idMap),
        dllBuckets uCfg.ueHead uCfg.uePrev uCfg.ueNext (uCfg.κ + 1) uCfg.m (ueBucket uCfg.m idMap),
        vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) (cbarVSetState cCfg G χ U)]⟩)
    with ⟨base0, k0, u0, alpha0, r0, v0, wv0, beta0⟩
  · have hid_lt : id < cCfg.m := lt_of_lt_of_le hhi hfresh_le
    have hget : ∀ j (hj : j < 8), compRecL[8 * id + j]'(by omega) = (compRecord (idMap id)).getD j 0 := by
      intro j hj
      have := hI.compRecL_eq id hid_lt j hj
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have h0 : compRecL[8 * id]'(by omega) = (compRecord (idMap id)).getD 0 0 := by
      simpa using hget 0 (by omega)
    have hopen_id : psiDictSuffix ds id (3, 0) = some uCfg.dictH :=
      (psiDictSuffix_preserves ds id).eq_dictHandle.trans hI.dictOpen
    sep_step; subst hbase
    sep_step; subst hk
    sep_step
    · -- `k == 1`: u-edge
      have hge_ex : ∃ ge, idMap id = some (.edge ge) := by
        cases hm : idMap id with
        | none => rw [hm] at h0; simp [compRecord] at h0; omega
        | some g =>
          cases g with
          | edge ge => exact ⟨ge, rfl⟩
          | fan _ => rw [hm] at h0; simp [compRecord] at h0; omega
      obtain ⟨ge, hslot⟩ := hge_ex
      have hvalid := hI.struct_sep.1 (.edge ge) (hI.id_mem_U id (.edge ge) hslot)
      have hu_lt : ge.center < cCfg.n :=
        hI.ends_lt ge.edge hvalid.1 ge.center (hvalid.2.1 ▸ Sym2.mem_mk_left _ _)
      have hkeyu : 4 * ge.center + 1 < 2 ^ w := by have := hW.key_lt; omega
      have hα_lt : ge.color < 2 ^ w := by have := hvalid.2.2.2; have := hI.κ_eq; have := hW.κ_lt; omega
      have h1 : compRecL[8 * id + 1]'(by omega) = ge.center := by
        have := hget 1 (by omega); rw [hslot] at this; simpa [compRecord] using this
      have h6 : compRecL[8 * id + 6]'(by omega) = ge.color := by
        have := hget 6 (by omega); rw [hslot] at this; simpa [compRecord] using this
      sep_step; rw [h1] at hu; rcases hu.symm with rfl
      sep_step; rw [h6] at halpha; rcases halpha.symm with rfl
      sep_step from (uCfg.dictH, 4 * ge.center + 1, ge.color)
      have hstep := psiDictSuffix_step_edge hI hslot
      change Function.update (psiDictSuffix ds id) (4 * ge.center + 1, ge.color) none =
        psiDictSuffix ds (id + 1) at hstep
      exact h_5.trans hstep
    · -- `k ≠ 1`
      sep_step
      · -- `k == 2`: u-fan
        have hgf_ex : ∃ gf, idMap id = some (.fan gf) := by
          cases hm : idMap id with
          | none => rw [hm] at h0; simp [compRecord] at h0; omega
          | some g =>
            cases g with
            | fan gf => exact ⟨gf, rfl⟩
            | edge _ => rw [hm] at h0; simp [compRecord] at h0; omega
        obtain ⟨gf, hslot⟩ := hgf_ex
        have hvalid := hI.struct_sep.1 (.fan gf) (hI.id_mem_U id (.fan gf) hslot)
        have hu_lt : gf.center < cCfg.n :=
          hI.ends_lt gf.edge₁ hvalid.2.2.2.2.1 gf.center (hvalid.2.2.2.2.2.1 ▸ Sym2.mem_mk_left _ _)
        have hv_lt : gf.leaf₁ < cCfg.n :=
          hI.ends_lt gf.edge₁ hvalid.2.2.2.2.1 gf.leaf₁ (hvalid.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _)
        have hw_lt : gf.leaf₂ < cCfg.n :=
          hI.ends_lt gf.edge₂ hvalid.2.2.2.2.2.2.1 gf.leaf₂ (hvalid.2.2.2.2.2.2.2.1 ▸ Sym2.mem_mk_right _ _)
        have hkeyu : 4 * gf.center + 1 < 2 ^ w := by have := hW.key_lt; omega
        have hkeyv : 4 * gf.leaf₁ + 1 < 2 ^ w := by have := hW.key_lt; omega
        have hkeyw : 4 * gf.leaf₂ + 1 < 2 ^ w := by have := hW.key_lt; omega
        have hα_lt : gf.alpha < 2 ^ w := by
          have := hvalid.2.2.2.2.2.2.2.2.2.1; have := hI.κ_eq; have := hW.κ_lt; omega
        have hβ_lt : gf.beta < 2 ^ w := by
          have := hvalid.2.2.2.2.2.2.2.2.2.2.2; have := hI.κ_eq; have := hW.κ_lt; omega
        have hopen1 : Function.update (psiDictSuffix ds id) (4 * gf.center + 1, gf.alpha) none (3, 0) =
            some uCfg.dictH := by
          rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega)]; exact hopen_id
        have hopen2 : Function.update (Function.update (psiDictSuffix ds id)
            (4 * gf.center + 1, gf.alpha) none) (4 * gf.leaf₁ + 1, gf.beta) none (3, 0) =
            some uCfg.dictH := by
          rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; omega)]; exact hopen1
        have h1 : compRecL[8 * id + 1]'(by omega) = gf.center := by
          have := hget 1 (by omega); rw [hslot] at this; simpa [compRecord] using this
        have h2 : compRecL[8 * id + 2]'(by omega) = gf.leaf₁ := by
          have := hget 2 (by omega); rw [hslot] at this; simpa [compRecord] using this
        have h3 : compRecL[8 * id + 3]'(by omega) = gf.leaf₂ := by
          have := hget 3 (by omega); rw [hslot] at this; simpa [compRecord] using this
        have h6 : compRecL[8 * id + 6]'(by omega) = gf.alpha := by
          have := hget 6 (by omega); rw [hslot] at this; simpa [compRecord] using this
        have h7 : compRecL[8 * id + 7]'(by omega) = gf.beta := by
          have := hget 7 (by omega); rw [hslot] at this; simpa [compRecord] using this
        sep_step; rw [h1] at hu; rcases hu.symm with rfl
        sep_step; rw [h2] at hv; rcases hv.symm with rfl
        sep_step; rw [h3] at hwv; rcases hwv.symm with rfl
        sep_step; rw [h6] at halpha; rcases halpha.symm with rfl
        sep_step; rw [h7] at hbeta; rcases hbeta.symm with rfl
        sep_step from (uCfg.dictH, 4 * gf.center + 1, gf.alpha)
        sep_step from (uCfg.dictH, 4 * gf.leaf₁ + 1, gf.beta)
        sep_step from (uCfg.dictH, 4 * gf.leaf₂ + 1, gf.beta)
        have hstep := psiDictSuffix_step_fan hI hslot
        change Function.update (Function.update (Function.update (psiDictSuffix ds id)
          (4 * gf.center + 1, gf.alpha) none)
          (4 * gf.leaf₁ + 1, gf.beta) none)
          (4 * gf.leaf₂ + 1, gf.beta) none = psiDictSuffix ds (id + 1) at hstep
        exact h_5.trans hstep
      · -- `k = 0`: empty slot
        have hslot : idMap id = none := by
          cases hm : idMap id with
          | none => rfl
          | some g => cases g <;> (rw [hm] at h0; simp [compRecord] at h0; omega)
        rw [psiDictSuffix_step_none hI hslot]
        sep_run
  · have hpres := psiDictSuffix_preserves ds freshId
    have hnone := psiDictSuffix_full hI
    have hopen_end : psiDictSuffix ds freshId (3, 0) = some uCfg.dictH :=
      hpres.eq_dictHandle.trans hI.dictOpen
    have hcap_end : psiDictSuffix ds freshId (3, 1) = some uCfg.dictK :=
      hpres.eq_dictCap.trans hI.dictCap
    have htag2_end : cCfg.mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 →
        psiDictSuffix ds freshId k = none :=
      hpres.preserves_tag2_empty hI.tag2_empty
    sep_apply dllBuckets_eq uCfg.ueHead uCfg.uePrev uCfg.ueNext (uCfg.κ + 1) uCfg.m
      (ueBucket uCfg.m idMap)
    have hhl := h_4.head_len; have hpl := h_4.prev_len; have hnl := h_4.next_len
    sep_step; dsimp [UCompCfg.header] at hm; subst hm
    sep_step; dsimp [UCompCfg.header] at hκ; subst hκ
    sep_step; dsimp [UCompCfg.header] at hfreeId; subst hfreeId
    sep_step; dsimp [UCompCfg.header] at hedgeOwner; subst hedgeOwner
    sep_step; dsimp [UCompCfg.header] at haf; subst haf
    sep_step; dsimp [UCompCfg.header] at hueHead; subst hueHead
    sep_step; dsimp [UCompCfg.header] at huePrev; subst huePrev
    sep_step; dsimp [UCompCfg.header] at hueNext; subst hueNext
    sep_step; dsimp [UCompCfg.header] at hcbarH; subst hcbarH
    sep_step from (uCfg.cbarVSetCfg cCfg.n, cbarVSetState cCfg G χ U)
    sep_step from (uCfg.m, fanIdSet uCfg.m idMap)
    sep_step from compRecL
    sep_step from freeL
    sep_step from ownerL
    sep_step from head
    sep_step from prev
    sep_step from next
    sep_step from (uCfg.header freshId freeTop)
    rw [hcomp_len, hfree_len, hown_len, hhl, hpl, hnl, UCompCfg.header_length]
    dsimp only [UCompCfg.cbarVSetCfg]
    sep_run

/-! ### Combined `ds9Init` and `ds9Clear` (`O(m' + κ)` oracle time) -/

/-- Combined `O(m' + κ)` initialization of `ColoringDS` and `UCompDS` (with `U = ∅`) from zeroed
arrays and an already-open shared dictionary, never scanning `V`. -/
wram_def ds9Init (fColInit fUInit : ℕ)
    (cH, uH, globalU, globalV, sub, colIn, cntBuf) {
  r := fColInit(cH, globalU, globalV, sub, colIn, cntBuf)
  r := fUInit(cH, uH)
  return 0
}

/-- Specification of `ds9Init`: builds `coloringDS * uCompDS` for `U = ∅` (proving
`EdgeGraph.IsInitializeResult ∅`) in `O(m' + κ)` oracle time, using an already-open shared
dictionary in `dictReadyState cCfg.mode cCfg.dictH cCfg.dictK ds` (equivalent to
`dictCleanState cCfg.dictH cCfg.dictK ds` for `.simple`, implied by it for `.multi`) with
`16 * cCfg.m ≤ cCfg.dictK`. -/
def ds9InitSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, gU, gV, subL, colInL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (globalU : ℕ) (globalV : ℕ) (sub : ℕ)
      (colIn : ℕ) (cntBuf : ℕ),
      ⌜args = [cH, uH, globalU, globalV, sub, colIn, cntBuf] ∧
        1 ≤ cCfg.m ∧ 1 ≤ cCfg.κ ∧ G.edges = Finset.range cCfg.m ∧
        G.IsPartialColoring cCfg.κ χ ∧
        subL.length = cCfg.m ∧ gU.length = gV.length ∧ colInL.length = cCfg.m ∧
        (∀ e < cCfg.m, subL.getD e 0 < gU.length ∧
          gU.getD (subL.getD e 0) 0 < cCfg.n ∧
          gV.getD (subL.getD e 0) 0 < cCfg.n ∧
          G.ends e = s(gU.getD (subL.getD e 0) 0, gV.getD (subL.getD e 0) 0) ∧
          colInL.getD e 0 = (χ e).getD 0) ∧
        (∀ u ∈ activeVerts G cCfg.n, cCfg.mode.cap cCfg.κ (G.deg u) ≤ cCfg.κ) ∧
        ColoringWordOk w cCfg ∧
        uCfg.m = cCfg.m ∧ uCfg.κ = cCfg.κ ∧ uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
        UCompWordOk w cCfg uCfg ∧
        16 * cCfg.m ≤ cCfg.dictK ∧
        dictReadyState cCfg.mode cCfg.dictH cCfg.dictK ds ∧
        DictColorsFit cCfg.mode cCfg.κ ds ∧
        DictKeysFit cCfg.mode cCfg.n ds⌝ *
      Assn.list cH (cCfg.header 0) *
      Assn.free cCfg.uArr cCfg.m * Assn.free cCfg.vArr cCfg.m *
      Assn.free cCfg.degArr cCfg.n * Assn.free cCfg.activeArr (2 * cCfg.m) *
      Assn.free cCfg.phiArr cCfg.m *
      Assn.free cCfg.ccHead (cCfg.κ + 1) * Assn.free cCfg.ccPrev cCfg.m * Assn.free cCfg.ccNext cCfg.m *
      Assn.free cCfg.ccBase (3 * cCfg.κ + cCfg.m + 4) *
      vsets cCfg.missH cCfg.missVSetCfg VSetState.empty *
      Assn.free cntBuf cCfg.κ *
      Assn.list globalU gU * Assn.list globalV gV * Assn.list sub subL * Assn.list colIn colInL *
      Assn.list uH (uCfg.header 0 0) *
      Assn.free uCfg.compRec (8 * uCfg.m) *
      Assn.free uCfg.freeId uCfg.m *
      Assn.free uCfg.edgeOwner uCfg.m *
      Assn.free uCfg.activeFans (2 * uCfg.m + 2) *
      Assn.free uCfg.ueHead (uCfg.κ + 1) *
      Assn.free uCfg.uePrev uCfg.m *
      Assn.free uCfg.ueNext uCfg.m *
      vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) VSetState.empty
  post := fun (cCfg, uCfg, G, χ, gU, gV, subL, colInL) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (globalU : ℕ) (globalV : ℕ) (sub : ℕ)
      (colIn : ℕ) (cntBuf : ℕ),
      ⌜args = [cH, uH, globalU, globalV, sub, colIn, cntBuf] ∧ v = 0 ∧
        EdgeGraph.IsInitializeResult (V := ℕ) (E := ℕ) ∅ ∧
        DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ ∅ (fun _ => none) ds' *
      Assn.free cntBuf cCfg.κ *
      Assn.list globalU gU * Assn.list globalV gV * Assn.list sub subL * Assn.list colIn colInL

/-- Combined `O(m' + κ)` initialization of `ColoringDS` and `UCompDS` under the dictionary oracle
(`ds.tex`, Section 9).

Departure from the paper: Starts from zeroed vertex arrays (`degArr`, `addrMiss`, `addrCbar`) and
scans only the active endpoints of the `m'` subgraph edges instead of scanning all of `V`, keeping
initialization in `O(m' + κ)` time across the subproblems of Lemma 10.4. See
`corrections/paper.md`, "Section 9, initialization and isolated vertices". -/
theorem ds9Init_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fColInit fUInit : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (ds9Init fColInit fUInit))
    (isPriv : ℕ → Bool)
    (hColInit : OMeets (rdictOracle w dp isPriv) w p fColInit
      ((colInitSpec w).withCost fun x _ => 1600 * x.1.m + 190 * x.1.κ + 660))
    (hUInit : OMeets (rdictOracle w dp isPriv) w p fUInit
      (((uInitSpec w).withCost fun x _ => 1150 * x.1.m + 200).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((ds9InitSpec w).withCost fun x _ => 2750 * x.1.m + 190 * x.1.κ + 900) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, gU, gV, subL, colInL⟩ with
    hm1 hκ1 hE hproper hsubL hgUV hcolL hends hcap_le hWcol hm hκ hdict hdictK hWu hKm hready hfit hkfit
  have hcolReady : colReadyState cCfg.mode cCfg.dictH cCfg.dictK ds := hready.to_colReadyState
  have hempty1 : ∀ k, k.1 % 4 = 1 → ds k = none := hready.2.2.2.1
  sep_words
  sep_step from (cCfg, G, χ, gU, gV, subL, colInL) with hpres
  have hpsi : ∀ u c, ds_1 (keyPsi u c) = none := fun u c => by
    rw [hpres (keyPsi u c) (by simp [keyPsi])]; exact hempty1 (keyPsi u c) (keyPsi_fst_mod u c)
  sep_step from (cCfg, uCfg, G, χ, ds_1) with hinit
  sep_step

/-- Combined `O(m' + κ)` zeroed teardown of `UCompDS` and `ColoringDS`, never scanning `V`. -/
wram_def ds9Clear (fUClear fColClear : ℕ) (cH, uH) {
  r := fUClear(uH)
  r := fColClear(cH)
  return 0
}

/-- Specification of `ds9Clear`: returns every memory region of both `uCompDS` and `coloringDS`
completely zeroed (`Assn.free`), removes all tag-0 and tag-1 keys from the shared dictionary,
preserves all tag-2 and bookkeeping tag-3 entries, and ends in
`dictReadyState cCfg.mode cCfg.dictH cCfg.dictK ds'` (which directly gives
`dictCleanState cCfg.dictH cCfg.dictK ds'` in `.simple` mode, and gives it in `.multi` mode once
tag-2 parallel-edge keys are deleted), in `O(m' + κ)` oracle time. -/
def ds9ClearSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds => ⨆ (cH : ℕ) (uH : ℕ),
    ⌜args = [cH, uH]⌝ *
    coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, _, _, _, _) args ds v ds' => ⨆ (cH : ℕ) (uH : ℕ),
    ⌜args = [cH, uH] ∧ v = 0 ∧
      dictReadyState cCfg.mode cCfg.dictH cCfg.dictK ds' ∧
      (cCfg.mode = .simple → ds keyDictColors = none → ds keyDictKeys = none →
        dictCleanState cCfg.dictH cCfg.dictK ds') ∧
      (∀ k, k.1 % 4 ≠ 0 → k.1 % 4 ≠ 1 → ds' k = ds k)⌝ *
    Assn.free cH 16 *
    Assn.free cCfg.uArr cCfg.m * Assn.free cCfg.vArr cCfg.m *
    Assn.free cCfg.degArr cCfg.n * Assn.free cCfg.activeArr (2 * cCfg.m) *
    Assn.free cCfg.phiArr cCfg.m *
    Assn.free cCfg.ccHead (cCfg.κ + 1) * Assn.free cCfg.ccPrev cCfg.m * Assn.free cCfg.ccNext cCfg.m *
    Assn.free cCfg.ccBase (3 * cCfg.κ + cCfg.m + 4) *
    Assn.free cCfg.missH 5 * Assn.free cCfg.addrMiss cCfg.n *
    Assn.free cCfg.touchedMiss (2 * cCfg.m) * Assn.free cCfg.poolMiss (12 * cCfg.m) *
    Assn.free uH 13 *
    Assn.free uCfg.compRec (8 * uCfg.m) *
    Assn.free uCfg.freeId uCfg.m *
    Assn.free uCfg.edgeOwner uCfg.m *
    Assn.free uCfg.activeFans (2 * uCfg.m + 2) *
    Assn.free uCfg.ueHead (uCfg.κ + 1) *
    Assn.free uCfg.uePrev uCfg.m *
    Assn.free uCfg.ueNext uCfg.m *
    Assn.free uCfg.cbarH 5 *
    Assn.free uCfg.addrCbar cCfg.n *
    Assn.free uCfg.touchedCbar (2 * uCfg.m) *
    Assn.free uCfg.poolCbar (12 * uCfg.m)

theorem ds9Clear_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fUClear fColClear : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (ds9Clear fUClear fColClear))
    (isPriv : ℕ → Bool)
    (hUClear : OMeets (rdictOracle w dp isPriv) w p fUClear
      ((uClearSpec w).withCost fun x _ => 990 * x.2.1.m + 30 * x.2.1.κ + 710))
    (hColClear : OMeets (rdictOracle w dp isPriv) w p fColClear
      ((colClearSpec w).withCost fun x _ => 865 * x.1.m + 100 * x.1.κ + 870)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((ds9ClearSpec w).withCost fun x _ => 1860 * x.1.m + 130 * x.1.κ + 1630) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩
  sep_words
  have hm_eq : uCfg.m = cCfg.m := by assumption
  have hκ_eq : uCfg.κ = cCfg.κ := by assumption
  sep_step from (cCfg, uCfg, G, χ, U, idMap) with hpres1 hopen1 hcap1 hnone1 htag2_1
  sep_apply coloringDS_of_preservesNonPsi hpres1
  sep_step from (cCfg, G, χ) with hpres0 hcolReady0
  have hpres_both : ∀ k, k.1 % 4 ≠ 0 → k.1 % 4 ≠ 1 → ds_2 k = ds k := fun k h0 h1 =>
    (hpres0 k h0).trans (hpres1 k h1).symm
  have hnone1_end : ∀ k, k.1 % 4 = 1 → ds_2 k = none := fun k hk =>
    (hpres0 k (by omega)).trans (hnone1 k hk)
  have hready_end : dictReadyState cCfg.mode cCfg.dictH cCfg.dictK ds_2 :=
    ⟨hcolReady0.1, hcolReady0.2.1, hcolReady0.2.2.1, hnone1_end, hcolReady0.2.2.2⟩
  have hclean_simple :
      cCfg.mode = .simple → ds keyDictColors = none → ds keyDictKeys = none →
        dictCleanState cCfg.dictH cCfg.dictK ds_2 :=
    fun hsimp hcol hkeys => dictCleanState_of_tags hready_end.1 hready_end.2.1 hready_end.2.2.1
      hready_end.2.2.2.1 (hready_end.2.2.2.2 hsimp)
      ((hpres_both keyDictColors (by decide) (by decide)).trans hcol)
      ((hpres_both keyDictKeys (by decide) (by decide)).trans hkeys)
  sep_step

/-! ### Contiguous linear-space scratch layout for `UCompDS` -/

/-- Total scratch words (excluding the reusable `O(n)` zeroed array `addrCbar` and shared
dictionary `D`) needed by `UCompDS`: `28 * m + κ + 21`. -/
def ucompScratchWords (m κ : ℕ) : ℕ := 28 * m + κ + 21

/-- Standard contiguous layout of `UCompCfg` starting at `base` (with `uH = base`), taking
`ucompScratchWords m κ` words plus the reusable `O(n)` zeroed array `addrCbar`. -/
def UCompCfg.ofScratch (base m κ addrCbar dictH dictK : ℕ) : UCompCfg where
  m := m
  κ := κ
  compRec := base + 13
  freeId := base + 13 + 8 * m
  edgeOwner := base + 13 + 9 * m
  activeFans := base + 13 + 10 * m
  ueHead := base + 15 + 12 * m
  uePrev := base + 16 + 12 * m + κ
  ueNext := base + 16 + 13 * m + κ
  cbarH := base + 16 + 14 * m + κ
  addrCbar := addrCbar
  touchedCbar := base + 21 + 14 * m + κ
  poolCbar := base + 21 + 16 * m + κ
  dictH := dictH
  dictK := dictK

/-- Split a contiguous zeroed block of `ucompScratchWords m κ` words at `base` into the exact
`Assn.free` regions of `UCompCfg.ofScratch`. -/
theorem free_split_ucomp (base m κ addrCbar dictH dictK : ℕ) :
    let uCfg := UCompCfg.ofScratch base m κ addrCbar dictH dictK
    Assn.free base (ucompScratchWords m κ) =
      Assn.free base 13 *
      Assn.free uCfg.compRec (8 * m) *
      Assn.free uCfg.freeId m *
      Assn.free uCfg.edgeOwner m *
      Assn.free uCfg.activeFans (2 * m + 2) *
      Assn.free uCfg.ueHead (κ + 1) *
      Assn.free uCfg.uePrev m *
      Assn.free uCfg.ueNext m *
      Assn.free uCfg.cbarH 5 *
      Assn.free uCfg.touchedCbar (2 * m) *
      Assn.free uCfg.poolCbar (12 * m) := by
  intro uCfg
  dsimp only [uCfg, UCompCfg.ofScratch, ucompScratchWords]
  have h1 : 28 * m + κ + 21 =
      13 + (8 * m + (m + (m + ((2 * m + 2) + ((κ + 1) + (m + (m + (5 + (2 * m + 12 * m))))))))) := by
    omega
  rw [h1]
  repeat rw [Assn.free_add']
  simp only [mul_assoc]
  have ha1 : base + 13 + 8 * m + m = base + 13 + 9 * m := by omega
  have ha2 : base + 13 + 9 * m + m = base + 13 + 10 * m := by omega
  have ha3 : base + 13 + 10 * m + (2 * m + 2) = base + 15 + 12 * m := by omega
  have ha4 : base + 15 + 12 * m + (κ + 1) = base + 16 + 12 * m + κ := by omega
  have ha5 : base + 16 + 12 * m + κ + m = base + 16 + 13 * m + κ := by omega
  have ha6 : base + 16 + 13 * m + κ + m = base + 16 + 14 * m + κ := by omega
  have ha7 : base + 16 + 14 * m + κ + 5 = base + 21 + 14 * m + κ := by omega
  have ha8 : base + 21 + 14 * m + κ + 2 * m = base + 21 + 16 * m + κ := by omega
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]

end Vizing.DS9
