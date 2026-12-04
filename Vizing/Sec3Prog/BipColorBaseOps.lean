module

public import Vizing.Sec3Prog.BipColorDef

/-!
# Base bipartite coloring: query operations (active and frozen)

Implements and verifies all query procedures on `bipBase` and `bipBaseFrozen`
(`Vizing/Sec3Prog/BipColorDef.lean`):

* `bipBaseGetColor (h, e)`: edge color query `optColorWord (χ ⟨e, he⟩)` in `O(1)` (works on both
  `bipBase` and `bipBaseFrozen`).
* `bipBaseEdgeOfColor (h, u, c)`: edge-of-color query satisfying `EdgeOfColorSpec G χ u c val` in
  `O(1)` (works on both `bipBase` and `bipBaseFrozen`).
* `bipBaseMissingColor (fVSAny) (h, u)`: missing color `c ∈ G.miss Δ χ u ∩ [G.deg u]` in `O(1)`.
* `bipBaseTwoLeastCommon (fCCLeast) (h, out2)`: writes `[α, β]` certified
  `G.IsTwoLeastCommon Δ χ α β` in `O(1)` (reusing `colorCountLeast` for `j = 2`).
* `bipBaseColorClassCopy (h, c, dst)`: enumerates `G.colorClass χ c` (nodup, exact membership)
  into `dst[0..k-1]` and returns `k = G.colorCount χ c` in `O(G.colorCount χ c + 1)` steps.
* Frozen read helpers for `BipView`: `bipBaseGetU`, `bipBaseGetV`, `bipBaseFrozenMissLen`,
  `bipBaseFrozenMissAt` (all `O(1)` on `bipBaseFrozen`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Explicit intro/unfold helpers for `bipBase` and `bipBaseFrozen` -/

theorem bipBase_eq (h : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) :
    bipBase h cfg G χ =
      ⨆ (uArr : List ℕ) (vArr : List ℕ) (basePhi : List ℕ) (baseInc : List ℕ)
        (ccHead : List ℕ) (ccPrev : List ℕ) (ccNext : List ℕ) (ccL : ℕ → List ℕ),
        ⌜BipBaseInv cfg G χ uArr vArr basePhi baseInc ccHead ccPrev ccNext ccL⌝ *
        (h ↦ cfg.n) * (h + 1 ↦ cfg.m) * (h + 2 ↦ cfg.Δ) *
        (h + 3 ↦ cfg.uBase) * (h + 4 ↦ cfg.vBase) * (h + 5 ↦ cfg.phiBase) *
        (h + 6 ↦ cfg.incBase) * (h + 7 ↦ cfg.ccBase) * (h + 8 ↦ cfg.ccHeadBase) *
        (h + 9 ↦ cfg.ccPrevBase) * (h + 10 ↦ cfg.ccNextBase) * (h + 11 ↦ cfg.vsH) *
        Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
        Assn.list cfg.phiBase basePhi * Assn.list cfg.incBase baseInc *
        colorCount cfg.ccBase cfg.Δ cfg.m (bipBaseCCFun G χ) *
        Assn.list cfg.ccHeadBase ccHead * Assn.list cfg.ccPrevBase ccPrev *
        Assn.list cfg.ccNextBase ccNext *
        vsets cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) := by
  simp only [bipBase, bipBaseHeader, mul_assoc]

theorem bipBase_intro {h : ℕ} {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {χ : Fin cfg.m → Option ℕ} {uArr vArr basePhi baseInc ccHead ccPrev ccNext : List ℕ}
    {ccL : ℕ → List ℕ}
    (hI : BipBaseInv cfg G χ uArr vArr basePhi baseInc ccHead ccPrev ccNext ccL) :
    (h ↦ cfg.n) * (h + 1 ↦ cfg.m) * (h + 2 ↦ cfg.Δ) *
      (h + 3 ↦ cfg.uBase) * (h + 4 ↦ cfg.vBase) * (h + 5 ↦ cfg.phiBase) *
      (h + 6 ↦ cfg.incBase) * (h + 7 ↦ cfg.ccBase) * (h + 8 ↦ cfg.ccHeadBase) *
      (h + 9 ↦ cfg.ccPrevBase) * (h + 10 ↦ cfg.ccNextBase) * (h + 11 ↦ cfg.vsH) *
      Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
      Assn.list cfg.phiBase basePhi * Assn.list cfg.incBase baseInc *
      colorCount cfg.ccBase cfg.Δ cfg.m (bipBaseCCFun G χ) *
      Assn.list cfg.ccHeadBase ccHead * Assn.list cfg.ccPrevBase ccPrev *
      Assn.list cfg.ccNextBase ccNext *
      vsets cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) ≤
    bipBase h cfg G χ * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  rw [bipBase_eq]
  refine le_trans ?_ (Assn.le_iSup_of uArr (Assn.le_iSup_of vArr (Assn.le_iSup_of basePhi
    (Assn.le_iSup_of baseInc (Assn.le_iSup_of ccHead (Assn.le_iSup_of ccPrev
      (Assn.le_iSup_of ccNext (Assn.le_iSup_of ccL le_rfl))))))))
  rw [Assn.pure_of_holds hI, one_mul]

theorem bipBaseFrozen_eq (h : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) (missL0 : ℕ → List ℕ) :
    bipBaseFrozen h cfg G χ missL0 =
      ⨆ (uArr : List ℕ) (vArr : List ℕ) (basePhi : List ℕ) (baseInc : List ℕ)
        (ccHead : List ℕ) (ccPrev : List ℕ) (ccNext : List ℕ) (ccL : ℕ → List ℕ),
        ⌜BipBaseInv cfg G χ uArr vArr basePhi baseInc ccHead ccPrev ccNext ccL⌝ *
        (h ↦ cfg.n) * (h + 1 ↦ cfg.m) * (h + 2 ↦ cfg.Δ) *
        (h + 3 ↦ cfg.uBase) * (h + 4 ↦ cfg.vBase) * (h + 5 ↦ cfg.phiBase) *
        (h + 6 ↦ cfg.incBase) * (h + 7 ↦ cfg.ccBase) * (h + 8 ↦ cfg.ccHeadBase) *
        (h + 9 ↦ cfg.ccPrevBase) * (h + 10 ↦ cfg.ccNextBase) * (h + 11 ↦ cfg.vsH) *
        Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
        Assn.list cfg.phiBase basePhi * Assn.list cfg.incBase baseInc *
        colorCount cfg.ccBase cfg.Δ cfg.m (bipBaseCCFun G χ) *
        Assn.list cfg.ccHeadBase ccHead * Assn.list cfg.ccPrevBase ccPrev *
        Assn.list cfg.ccNextBase ccNext *
        vsetsFrozen cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) missL0 := by
  simp only [bipBaseFrozen, bipBaseHeader, mul_assoc]

theorem bipBaseFrozen_intro {h : ℕ} {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {χ : Fin cfg.m → Option ℕ} {missL0 : ℕ → List ℕ}
    {uArr vArr basePhi baseInc ccHead ccPrev ccNext : List ℕ} {ccL : ℕ → List ℕ}
    (hI : BipBaseInv cfg G χ uArr vArr basePhi baseInc ccHead ccPrev ccNext ccL) :
    (h ↦ cfg.n) * (h + 1 ↦ cfg.m) * (h + 2 ↦ cfg.Δ) *
      (h + 3 ↦ cfg.uBase) * (h + 4 ↦ cfg.vBase) * (h + 5 ↦ cfg.phiBase) *
      (h + 6 ↦ cfg.incBase) * (h + 7 ↦ cfg.ccBase) * (h + 8 ↦ cfg.ccHeadBase) *
      (h + 9 ↦ cfg.ccPrevBase) * (h + 10 ↦ cfg.ccNextBase) * (h + 11 ↦ cfg.vsH) *
      Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
      Assn.list cfg.phiBase basePhi * Assn.list cfg.incBase baseInc *
      colorCount cfg.ccBase cfg.Δ cfg.m (bipBaseCCFun G χ) *
      Assn.list cfg.ccHeadBase ccHead * Assn.list cfg.ccPrevBase ccPrev *
      Assn.list cfg.ccNextBase ccNext *
      vsetsFrozen cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) missL0 ≤
    bipBaseFrozen h cfg G χ missL0 * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  rw [bipBaseFrozen_eq]
  refine le_trans ?_ (Assn.le_iSup_of uArr (Assn.le_iSup_of vArr (Assn.le_iSup_of basePhi
    (Assn.le_iSup_of baseInc (Assn.le_iSup_of ccHead (Assn.le_iSup_of ccPrev
      (Assn.le_iSup_of ccNext (Assn.le_iSup_of ccL le_rfl))))))))
  rw [Assn.pure_of_holds hI, one_mul]

theorem vsetsFrozen_eq (h : ℕ) (cfg : VSetCfg) (st : VSetState) (L : ℕ → List ℕ) :
    vsetsFrozen h cfg st L =
      ⨆ (ts : List ℕ) (addr : List ℕ) (touched : List ℕ),
        ⌜VSetInv cfg st ts addr touched ∧
          (∀ u ∈ st.T, (L u).Nodup ∧ (L u).toFinset = shiftDown (st.S u))⌝ *
        (h ↦ ts.length) * (h + 1 ↦ blockSpan st.cap ts) *
        (h + 2 ↦ cfg.addrBase) * (h + 3 ↦ cfg.touchedBase) * (h + 4 ↦ cfg.poolBase) *
        Assn.list cfg.addrBase addr * Assn.list cfg.touchedBase touched *
        vsetsBlocksList cfg.poolBase st.cap L ts *
        Assn.free (cfg.poolBase + blockSpan st.cap ts) (cfg.poolCap - blockSpan st.cap ts) := rfl

theorem vsetsFrozen_intro {h : ℕ} {cfg : VSetCfg} {st : VSetState} {L : ℕ → List ℕ}
    {ts addr touched : List ℕ}
    (hI : VSetInv cfg st ts addr touched)
    (hL : ∀ u ∈ st.T, (L u).Nodup ∧ (L u).toFinset = shiftDown (st.S u)) :
    (h ↦ ts.length) * (h + 1 ↦ blockSpan st.cap ts) *
      (h + 2 ↦ cfg.addrBase) * (h + 3 ↦ cfg.touchedBase) * (h + 4 ↦ cfg.poolBase) *
      Assn.list cfg.addrBase addr * Assn.list cfg.touchedBase touched *
      vsetsBlocksList cfg.poolBase st.cap L ts *
      Assn.free (cfg.poolBase + blockSpan st.cap ts) (cfg.poolCap - blockSpan st.cap ts) ≤
    vsetsFrozen h cfg st L * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of ts (Assn.le_iSup_of addr (Assn.le_iSup_of touched le_rfl)))
  rw [Assn.pure_of_holds ⟨hI, hL⟩, one_mul]

/-! ### Edge color query (`bipBaseGetColor`, active and frozen) -/

wram_def bipBaseGetColor (h, e) {
  phiBase := mem[h + 5]
  return mem[phiBase + e]
}

/-- Specification of `bipBaseGetColor` on `bipBase`. -/
def bipBaseGetColorSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ)) where
  pre := fun ⟨cfg, G, χ⟩ args => ⨆ (h : ℕ) (e : ℕ),
    ⌜args = [h, e] ∧ e < cfg.m⌝ * bipBase h cfg G χ
  post := fun ⟨cfg, G, χ⟩ args v => ⨆ (h : ℕ) (e : ℕ),
    ⌜args = [h, e] ∧ ∀ he : e < cfg.m, v = optColorWord (χ ⟨e, he⟩)⌝ * bipBase h cfg G χ

theorem bipBaseGetColor_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseGetColor) :
    Meets w p f (bipBaseGetColorSpec.withCost fun _ _ => 25) := by
  sep_enter ⟨cfg, G, χ⟩ with he
  sep_words
  sep_apply bipBase_eq h cfg G χ
  have hphiL := h_1.phi_len
  sep_run
  · sep_apply bipBase_intro h_1
    sep_entail
  · intro he'
    have := h_1.phi_eq ⟨e, he'⟩
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this

theorem bipBaseGetColor_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseGetColor) :
    MeetsO w p f bipBaseGetColorSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipBaseGetColor_meets hp) ⟨25, fun _ => by simp⟩

/-- Specification of `bipBaseGetColor` on `bipBaseFrozen`. -/
def bipBaseFrozenGetColorSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ)) where
  pre := fun ⟨cfg, G, χ, missL0⟩ args => ⨆ (h : ℕ) (e : ℕ),
    ⌜args = [h, e] ∧ e < cfg.m⌝ * bipBaseFrozen h cfg G χ missL0
  post := fun ⟨cfg, G, χ, missL0⟩ args v => ⨆ (h : ℕ) (e : ℕ),
    ⌜args = [h, e] ∧ ∀ he : e < cfg.m, v = optColorWord (χ ⟨e, he⟩)⌝ * bipBaseFrozen h cfg G χ missL0

theorem bipBaseGetColor_frozen_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseGetColor) :
    Meets w p f (bipBaseFrozenGetColorSpec.withCost fun _ _ => 25) := by
  sep_enter ⟨cfg, G, χ, missL0⟩ with he
  sep_words
  sep_apply bipBaseFrozen_eq h cfg G χ missL0
  have hphiL := h_1.phi_len
  sep_run
  · sep_apply bipBaseFrozen_intro h_1
    sep_entail
  · intro he'
    have := h_1.phi_eq ⟨e, he'⟩
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this

theorem bipBaseGetColor_frozen_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseGetColor) :
    MeetsO w p f bipBaseFrozenGetColorSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipBaseGetColor_frozen_meets hp) ⟨25, fun _ => by simp⟩

/-! ### Edge-of-color query (`bipBaseEdgeOfColor`, active and frozen) -/

wram_def bipBaseEdgeOfColor (h, u, c) {
  Δ := mem[h + 2]
  incBase := mem[h + 6]
  return mem[incBase + (u * Δ + (c - 1))]
}

private theorem mul_add_sub_lt {n Δ u c : ℕ} (hu : u < n) (hc1 : 1 ≤ c) (hc2 : c ≤ Δ) :
    u * Δ + (c - 1) < n * Δ := by
  have h1 : (u + 1) * Δ ≤ n * Δ := Nat.mul_le_mul_right Δ hu
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Specification of `bipBaseEdgeOfColor` on `bipBase`. -/
def bipBaseEdgeOfColorSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ)) where
  pre := fun ⟨cfg, G, χ⟩ args => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ u < cfg.n ∧ 1 ≤ c ∧ c ≤ cfg.Δ⌝ * bipBase h cfg G χ
  post := fun ⟨cfg, G, χ⟩ args v => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ ∀ hu : u < cfg.n, EdgeOfColorSpec G χ ⟨u, hu⟩ c v⌝ * bipBase h cfg G χ

theorem bipBaseEdgeOfColor_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseEdgeOfColor) :
    Meets w p f (bipBaseEdgeOfColorSpec.withCost fun _ _ => 35) := by
  sep_enter ⟨cfg, G, χ⟩ with hu hc1 hc2
  sep_apply bipBase_eq h cfg G χ
  sep_words
  have hincL := h_1.inc_len
  have hslot : u * cfg.Δ + (c - 1) < cfg.n * cfg.Δ := mul_add_sub_lt hu hc1 hc2
  sep_run
  · sep_apply bipBase_intro h_1
    sep_entail
  · intro hu'
    have := h_1.inc_spec ⟨u, hu'⟩ c (Finset.mem_Icc.mpr ⟨hc1, hc2⟩)
    rwa [List.getD_eq_getElem baseInc 0 (by rw [hincL]; exact hslot)] at this

theorem bipBaseEdgeOfColor_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseEdgeOfColor) :
    MeetsO w p f bipBaseEdgeOfColorSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipBaseEdgeOfColor_meets hp) ⟨35, fun _ => by simp⟩

/-- Specification of `bipBaseEdgeOfColor` on `bipBaseFrozen`. -/
def bipBaseFrozenEdgeOfColorSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ)) where
  pre := fun ⟨cfg, G, χ, missL0⟩ args => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ u < cfg.n ∧ 1 ≤ c ∧ c ≤ cfg.Δ⌝ * bipBaseFrozen h cfg G χ missL0
  post := fun ⟨cfg, G, χ, missL0⟩ args v => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ ∀ hu : u < cfg.n, EdgeOfColorSpec G χ ⟨u, hu⟩ c v⌝ *
      bipBaseFrozen h cfg G χ missL0

theorem bipBaseEdgeOfColor_frozen_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseEdgeOfColor) :
    Meets w p f (bipBaseFrozenEdgeOfColorSpec.withCost fun _ _ => 35) := by
  sep_enter ⟨cfg, G, χ, missL0⟩ with hu hc1 hc2
  sep_apply bipBaseFrozen_eq h cfg G χ missL0
  sep_words
  have hincL := h_1.inc_len
  have hslot : u * cfg.Δ + (c - 1) < cfg.n * cfg.Δ := mul_add_sub_lt hu hc1 hc2
  sep_run
  · sep_apply bipBaseFrozen_intro h_1
    sep_entail
  · intro hu'
    have := h_1.inc_spec ⟨u, hu'⟩ c (Finset.mem_Icc.mpr ⟨hc1, hc2⟩)
    rwa [List.getD_eq_getElem baseInc 0 (by rw [hincL]; exact hslot)] at this

theorem bipBaseEdgeOfColor_frozen_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseEdgeOfColor) :
    MeetsO w p f bipBaseFrozenEdgeOfColorSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipBaseEdgeOfColor_frozen_meets hp) ⟨35, fun _ => by simp⟩

/-! ### Endpoint queries (`bipBaseGetU`, `bipBaseGetV`, frozen) -/

wram_def bipBaseGetU (h, e) {
  uBase := mem[h + 3]
  return mem[uBase + e]
}

wram_def bipBaseGetV (h, e) {
  vBase := mem[h + 4]
  return mem[vBase + e]
}

/-- Specification of `bipBaseGetU` and `bipBaseGetV` returning the endpoints `(u, v)` of edge `e`
from `bipBaseFrozen` (we bundle `u` and `v` specs cleanly). -/
def bipBaseGetEndsSpec (_isV : Bool) :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ)) where
  pre := fun ⟨cfg, G, χ, missL0⟩ args => ⨆ (h : ℕ) (e : ℕ),
    ⌜args = [h, e] ∧ e < cfg.m⌝ * bipBaseFrozen h cfg G χ missL0
  post := fun ⟨cfg, G, χ, missL0⟩ args v => ⨆ (h : ℕ) (e : ℕ),
    ⌜args = [h, e] ∧ v < cfg.n ∧
      ∀ he : e < cfg.m, ∀ hv : v < cfg.n, ⟨v, hv⟩ ∈ G.ends ⟨e, he⟩⌝ *
      bipBaseFrozen h cfg G χ missL0

/-- Read both endpoints of edge `e` into a 2-word output pair `(u, v)` with `G.ends e = s(u, v)`
in `O(1)` time from `bipBaseFrozen`. -/
wram_def bipBaseGetEnds (h, e, out2) {
  uBase := mem[h + 3]
  vBase := mem[h + 4]
  mem[out2] := mem[uBase + e]
  mem[out2 + 1] := mem[vBase + e]
  return 0
}

def bipBaseGetEndsPairSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
      (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun ⟨cfg, G, χ, missL0, o0, o1⟩ args => ⨆ (h : ℕ) (e : ℕ) (out2 : ℕ),
    ⌜args = [h, e, out2] ∧ e < cfg.m⌝ *
    bipBaseFrozen h cfg G χ missL0 * (out2 ↦ o0) * (out2 + 1 ↦ o1)
  post := fun ⟨cfg, G, χ, missL0, _, _⟩ args v => ⨆ (h : ℕ) (e : ℕ) (out2 : ℕ) (u : ℕ) (w0 : ℕ),
    ⌜args = [h, e, out2] ∧ v = 0 ∧ u < cfg.n ∧ w0 < cfg.n ∧
      ∀ he : e < cfg.m, ∀ hu : u < cfg.n, ∀ hw0 : w0 < cfg.n,
        G.ends ⟨e, he⟩ = s(⟨u, hu⟩, ⟨w0, hw0⟩)⌝ *
    bipBaseFrozen h cfg G χ missL0 * (out2 ↦ u) * (out2 + 1 ↦ w0)

theorem bipBaseGetEnds_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseGetEnds) :
    Meets w p f (bipBaseGetEndsPairSpec.withCost fun _ _ => 40) := by
  sep_enter ⟨cfg, G, χ, missL0, o0, o1⟩ with he
  sep_words
  sep_apply bipBaseFrozen_eq h cfg G χ missL0
  have huL := h_1.graphRep.uArr_len
  have hvL := h_1.graphRep.vArr_len
  obtain ⟨hu_lt, hv_lt, hends⟩ := h_1.graphRep.ends_eq ⟨e, he⟩
  have hu_eq : uArr[e]'(by wr_omega) = uArr.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hv_eq : vArr[e]'(by wr_omega) = vArr.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_run
  · sep_apply bipBaseFrozen_intro h_1
    sep_entail
  · rw [hu_eq]; exact hu_lt
  · rw [hv_eq]; exact hv_lt
  · intro he' hu' hv'
    have hfin : (⟨e, he'⟩ : Fin cfg.m) = ⟨e, he⟩ := rfl
    rw [hfin, hends]
    congr 1 <;> exact Fin.ext (by simp [hu_eq, hv_eq])

theorem bipBaseGetEnds_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseGetEnds) :
    MeetsO w p f bipBaseGetEndsPairSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipBaseGetEnds_meets hp) ⟨40, fun _ => by simp⟩

/-! ### Frozen missing-color list queries (`bipBaseFrozenMissLen`, `bipBaseFrozenMissAt`) -/

wram_def bipBaseFrozenMissLen (h, u) {
  vsH := mem[h + 11]
  addrBase := mem[vsH + 2]
  b := mem[addrBase + u]
  if b == 0 {
    return 0
  }
  return mem[b]
}

/-- Query `(missL0 u).length` for any vertex `u < cfg.n` (`0` if `G.deg u = 0`) in `O(1)` from
`bipBaseFrozen`. -/
def bipBaseFrozenMissLenSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ)) where
  pre := fun ⟨cfg, G, χ, missL0⟩ args => ⨆ (h : ℕ) (u : ℕ),
    ⌜args = [h, u] ∧ u < cfg.n⌝ * bipBaseFrozen h cfg G χ missL0
  post := fun ⟨cfg, G, χ, missL0⟩ args v => ⨆ (h : ℕ) (u : ℕ),
    ⌜args = [h, u] ∧
      ∀ hu : u < cfg.n, v = if 0 < G.deg ⟨u, hu⟩ then (missL0 u).length else 0⌝ *
      bipBaseFrozen h cfg G χ missL0

theorem bipBaseFrozenMissLen_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseFrozenMissLen) :
    Meets w p f (bipBaseFrozenMissLenSpec.withCost fun _ _ => 55) := by
  sep_enter ⟨cfg, G, χ, missL0⟩ with hu
  sep_words
  sep_apply bipBaseFrozen_eq h cfg G χ missL0
  sep_apply vsetsFrozen_eq cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) missL0
  have haddrL : addr.length = cfg.n := h_2.addr_len
  sep_step; sep_step; sep_step; sep_step
  · -- `addr[u] = 0`: `u` is untouched, so `G.deg u = 0`
    have hb_u : b = addr[u]'(by wr_omega) := by simpa [haddrBase] using hb
    have ha0 : addr.getD u 0 = 0 := by rw [List.getD_eq_getElem addr 0 (by wr_omega), ← hb_u]; exact hcond
    have hnotts : u ∉ ts := (h_2.addr_eq_zero_iff hu).mp ha0
    have hnotT : u ∉ (bipBaseVSetState G cfg.Δ χ).T := fun hm => hnotts (h_2.mem_ts_iff.mpr hm)
    sep_run
    · sep_apply vsetsFrozen_intro h_2 h_3
      sep_apply bipBaseFrozen_intro h_1
      sep_entail
    · intro hu'
      have hdeg0 : ¬ (0 < G.deg ⟨u, hu'⟩) := fun hpos =>
        hnotT (Finset.mem_image.mpr ⟨⟨u, hu'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩)
      simp [hdeg0]
  · -- `addr[u] ≠ 0`: `u ∈ T`, open its `idxSetList` block!
    have hb_u : b = addr[u]'(by wr_omega) := by simpa [haddrBase] using hb
    have hane : addr.getD u 0 ≠ 0 := by rw [List.getD_eq_getElem addr 0 (by wr_omega), ← hb_u]; exact hcond
    have hmT : u ∈ (bipBaseVSetState G cfg.Δ χ).T := h_2.mem_ts_iff.mp (by
      by_contra hnot; exact hane ((h_2.addr_eq_zero_iff hu).mpr hnot))
    obtain ⟨ts₁, ts₂, hts, -, -, hbu⟩ := h_2.split_of_mem hmT
    have hbu' : b = cfg.vsCfg.poolBase + blockSpan (bipBaseVSetState G cfg.Δ χ).cap ts₁ := by
      rw [hb_u, ← List.getD_eq_getElem addr 0 (by wr_omega)]; exact hbu
    have hsplit : vsetsBlocksList cfg.vsCfg.poolBase (bipBaseVSetState G cfg.Δ χ).cap missL0 ts =
        vsetsBlocksList cfg.vsCfg.poolBase (bipBaseVSetState G cfg.Δ χ).cap missL0 ts₁ *
        idxSetList (cfg.vsCfg.poolBase + blockSpan (bipBaseVSetState G cfg.Δ χ).cap ts₁)
          ((bipBaseVSetState G cfg.Δ χ).cap u) (missL0 u) *
        vsetsBlocksList (cfg.vsCfg.poolBase + blockSpan (bipBaseVSetState G cfg.Δ χ).cap ts₁ +
          (2 * (bipBaseVSetState G cfg.Δ χ).cap u + 2)) (bipBaseVSetState G cfg.Δ χ).cap missL0 ts₂ := by
      rw [hts, vsetsBlocksList_split]
    sep_apply hsplit
    sep_apply idxSetList_eq _ _ (missL0 u)
    rw [← hbu']
    sep_run
    · rw [hbu']
      sep_apply idxSetList_intro h_4
      sep_apply hsplit.symm
      sep_apply vsetsFrozen_intro h_2 h_3
      sep_apply bipBaseFrozen_intro h_1
      sep_entail
    · intro hu'
      have hdeg_pos : 0 < G.deg ⟨u, hu'⟩ := by
        obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmT
        have hv' : v = ⟨u, hu'⟩ := Fin.ext heq
        rw [← hv']; exact (Finset.mem_filter.mp hv).2
      simp [hdeg_pos]

theorem bipBaseFrozenMissLen_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseFrozenMissLen) :
    MeetsO w p f bipBaseFrozenMissLenSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipBaseFrozenMissLen_meets hp) ⟨55, fun _ => by simp⟩

wram_def bipBaseFrozenMissAt (h, u, idx) {
  vsH := mem[h + 11]
  addrBase := mem[vsH + 2]
  b := mem[addrBase + u]
  return mem[b + 2 + idx] + 1
}

/-- Query the 1-based color `(missL0 u)[idx] + 1` for a non-isolated vertex `u < cfg.n` and
`idx < (missL0 u).length` in `O(1)` from `bipBaseFrozen`. -/
def bipBaseFrozenMissAtSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × (ℕ → List ℕ)) where
  pre := fun ⟨cfg, G, χ, missL0⟩ args => ⨆ (h : ℕ) (u : ℕ) (idx : ℕ),
    ⌜args = [h, u, idx] ∧ (∃ hu : u < cfg.n, 0 < G.deg ⟨u, hu⟩) ∧ idx < (missL0 u).length⌝ *
    bipBaseFrozen h cfg G χ missL0
  post := fun ⟨cfg, G, χ, missL0⟩ args v => ⨆ (h : ℕ) (u : ℕ) (idx : ℕ),
    ⌜args = [h, u, idx] ∧
      ∀ hidx : idx < (missL0 u).length, v = (missL0 u)[idx]'hidx + 1⌝ *
    bipBaseFrozen h cfg G χ missL0

theorem bipBaseFrozenMissAt_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseFrozenMissAt) :
    Meets w p f (bipBaseFrozenMissAtSpec.withCost fun _ _ => 55) := by
  sep_enter ⟨cfg, G, χ, missL0⟩ with hdeg hidx
  obtain ⟨hu, hdeg_pos⟩ := hdeg
  sep_words
  sep_apply bipBaseFrozen_eq h cfg G χ missL0
  sep_apply vsetsFrozen_eq cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ) missL0
  have haddrL : addr.length = cfg.n := h_2.addr_len
  have hmT : u ∈ (bipBaseVSetState G cfg.Δ χ).T :=
    Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_pos⟩, rfl⟩
  obtain ⟨ts₁, ts₂, hts, -, -, hbu⟩ := h_2.split_of_mem hmT
  have hbu' : addr[u]'(by wr_omega) = cfg.vsCfg.poolBase + blockSpan (bipBaseVSetState G cfg.Δ χ).cap ts₁ := by
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hbu
  have hsplit : vsetsBlocksList cfg.vsCfg.poolBase (bipBaseVSetState G cfg.Δ χ).cap missL0 ts =
      vsetsBlocksList cfg.vsCfg.poolBase (bipBaseVSetState G cfg.Δ χ).cap missL0 ts₁ *
      idxSetList (cfg.vsCfg.poolBase + blockSpan (bipBaseVSetState G cfg.Δ χ).cap ts₁)
        ((bipBaseVSetState G cfg.Δ χ).cap u) (missL0 u) *
      vsetsBlocksList (cfg.vsCfg.poolBase + blockSpan (bipBaseVSetState G cfg.Δ χ).cap ts₁ +
        (2 * (bipBaseVSetState G cfg.Δ χ).cap u + 2)) (bipBaseVSetState G cfg.Δ χ).cap missL0 ts₂ := by
    rw [hts, vsetsBlocksList_split]
  sep_apply hsplit
  sep_apply idxSetList_eq _ _ (missL0 u)
  sep_words
  have helL := h_4.elems_len
  have hlen_le := h_4.length_le
  have hval_eq : elems[idx]'(by wr_omega) = (missL0 u)[idx]'hidx := h_4.elems_getElem hidx
  have hval_lt : (missL0 u)[idx]'hidx < (bipBaseVSetState G cfg.Δ χ).cap u :=
    h_4.lt _ (List.getElem_mem hidx)
  have hcap_le_w : (bipBaseVSetState G cfg.Δ χ).cap u < 2 ^ w := by
    have : (bipBaseVSetState G cfg.Δ χ).cap u = G.deg ⟨u, hu⟩ := by simp [bipBaseVSetState, hu]
    have := h_1.maxDeg_le
    have := G.deg_le_maxDeg ⟨u, hu⟩
    wr_omega
  sep_step; sep_step; sep_step
  have hb_u : b = addr[u]'(by wr_omega) := by simpa [haddrBase] using hb
  have hbu_b : b = cfg.vsCfg.poolBase + blockSpan (bipBaseVSetState G cfg.Δ χ).cap ts₁ :=
    hb_u.trans hbu'
  rw [← hbu_b]
  sep_run
  rw [hbu_b]
  sep_apply idxSetList_intro h_4
  sep_apply hsplit.symm
  sep_apply vsetsFrozen_intro h_2 h_3
  sep_apply bipBaseFrozen_intro h_1
  sep_entail

theorem bipBaseFrozenMissAt_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseFrozenMissAt) :
    MeetsO w p f bipBaseFrozenMissAtSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipBaseFrozenMissAt_meets hp) ⟨55, fun _ => by simp⟩

/-! ### Active `bipBase` missing color (`bipBaseMissingColor`) -/

wram_def bipBaseMissingColor (fVSAny : ℕ) (h, u) {
  vsH := mem[h + 11]
  c := fVSAny(vsH, u)
  return c
}

/-- Query a missing color `c ∈ G.miss cfg.Δ χ u ∩ [G.deg u]` (hence `c ∈ G.miss cfg.Δ χ u`) in
`O(1)` time, given `(G.miss cfg.Δ χ u ∩ Finset.Icc 1 (G.deg u)).Nonempty`. -/
def bipBaseMissingColorSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ)) where
  pre := fun ⟨cfg, G, χ⟩ args => ⨆ (h : ℕ) (u : ℕ),
    ⌜args = [h, u] ∧ ∃ hu : u < cfg.n, (G.miss cfg.Δ χ ⟨u, hu⟩ ∩ Finset.Icc 1 (G.deg ⟨u, hu⟩)).Nonempty⌝ *
    bipBase h cfg G χ
  post := fun ⟨cfg, G, χ⟩ args c => ⨆ (h : ℕ) (u : ℕ),
    ⌜args = [h, u] ∧ ∀ hu : u < cfg.n,
      c ∈ G.miss cfg.Δ χ ⟨u, hu⟩ ∧ c ∈ Finset.Icc 1 (G.deg ⟨u, hu⟩)⌝ *
    bipBase h cfg G χ

theorem bipBaseMissingColor_meets {w : ℕ} {p : Program} {f fVSAny : ℕ} {FAny : ℕ}
    (hp : p.procs[f]? = some (bipBaseMissingColor fVSAny))
    (hAny : Meets w p fVSAny (vsetsAnySpec.withCost fun _ _ => FAny)) :
    Meets w p f (bipBaseMissingColorSpec.withCost fun _ _ => FAny + 30) := by
  sep_enter ⟨cfg, G, χ⟩ with hne
  obtain ⟨hu, hne_miss⟩ := hne
  sep_words
  sep_apply bipBase_eq h cfg G χ
  have hu_vs : u < cfg.vsCfg.n := hu
  have hvs_ne : ((bipBaseVSetState G cfg.Δ χ).S u).Nonempty := by
    simpa [bipBaseVSetState, hu] using hne_miss
  sep_step
  sep_step with hc_mem
  sep_run
  · sep_apply bipBase_intro h_1
    sep_entail
  · intro hu'
    have hc : c ∈ G.miss cfg.Δ χ ⟨u, hu'⟩ ∩ Finset.Icc 1 (G.deg ⟨u, hu'⟩) := by
      simpa [bipBaseVSetState, hu'] using hc_mem
    exact Finset.mem_inter.mp hc

theorem bipBaseMissingColor_meetsO {w : ℕ} {p : Program} {f fVSAny : ℕ}
    (hp : p.procs[f]? = some (bipBaseMissingColor fVSAny))
    (hAny : MeetsO w p fVSAny vsetsAnySpec fun _ _ => 1) :
    MeetsO w p f bipBaseMissingColorSpec fun _ _ => 1 := by
  obtain ⟨K, hK⟩ := hAny
  exact MeetsO.of_meets (bipBaseMissingColor_meets (FAny := K * 1) hp hK)
    ⟨K + 30, fun _ => by dsimp only; wr_omega⟩

/-! ### Two least common colors (`bipBaseTwoLeastCommon`) -/

wram_def bipBaseTwoLeastCommon (fCCLeast : ℕ) (h, out2) {
  ccBase := mem[h + 7]
  r := fCCLeast(ccBase, 2, out2)
  mem[out2] := mem[out2] + 1
  mem[out2 + 1] := mem[out2 + 1] + 1
  return 0
}

/-- Write the two least common colors `[α, β]` (`G.IsTwoLeastCommon cfg.Δ χ α β`) into the 2-cell
buffer `out2` in `O(1)` time (requires `2 ≤ cfg.Δ`). -/
def bipBaseTwoLeastCommonSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × ℕ × ℕ) where
  pre := fun ⟨cfg, G, χ, o0, o1⟩ args => ⨆ (h : ℕ) (out2 : ℕ),
    ⌜args = [h, out2] ∧ 2 ≤ cfg.Δ⌝ *
    bipBase h cfg G χ * (out2 ↦ o0) * (out2 + 1 ↦ o1)
  post := fun ⟨cfg, G, χ, _, _⟩ args v => ⨆ (h : ℕ) (out2 : ℕ) (α : ℕ) (β : ℕ),
    ⌜args = [h, out2] ∧ v = 0 ∧ G.IsTwoLeastCommon cfg.Δ χ α β⌝ *
    bipBase h cfg G χ * (out2 ↦ α) * (out2 + 1 ↦ β)

theorem bipBaseTwoLeastCommon_meets {w : ℕ} {p : Program} {f fCCLeast : ℕ} {FLeast : ℕ → ℕ}
    (hp : p.procs[f]? = some (bipBaseTwoLeastCommon fCCLeast))
    (hLeast : Meets w p fCCLeast (colorCountLeastSpec.withCost fun x _ => FLeast x.2.2.2.length)) :
    Meets w p f (bipBaseTwoLeastCommonSpec.withCost fun _ _ => FLeast 2 + 55) := by
  sep_enter ⟨cfg, G, χ, o0, o1⟩ with hΔ2
  sep_words
  sep_apply bipBase_eq h cfg G χ
  have hpair : (out2 ↦ o0) * (out2 + 1 ↦ o1) = Assn.list out2 [o0, o1] := by
    simp [Assn.list_cons, Assn.list_nil]
  sep_apply hpair
  sep_step; sep_step with _ hlen hnd hlt hleast
  rw [show ([o0, o1] : List ℕ).length = 2 by rfl]
  match ls with
  | [a, b] =>
    have hnd' : a ≠ b := by simp at hnd; exact hnd
    have ha_lt : a < cfg.Δ := hlt a (by simp)
    have hb_lt : b < cfg.Δ := hlt b (by simp)
    have hunpack : Assn.list out2 [a, b] = (out2 ↦ a) * (out2 + 1 ↦ b) := by
      simp [Assn.list_cons, Assn.list_nil]
    sep_apply hunpack
    sep_run
    · sep_apply bipBase_intro h_1
      sep_entail
    · refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by omega, fun γ hγ hγα hγβ => ?_⟩
      obtain ⟨hγ1, hγ2⟩ := Finset.mem_Icc.mp hγ
      have hnot : γ - 1 ∉ [a, b] := by simp; omega
      have hga := hleast a (by simp) (γ - 1) (by omega) hnot
      have hgb := hleast b (by simp) (γ - 1) (by omega) hnot
      have heq : γ - 1 + 1 = γ := by omega
      simp only [bipBaseCCFun, heq] at hga hgb
      exact ⟨hga, hgb⟩
  | [] => simp at hlen
  | [_] => simp at hlen
  | _ :: _ :: _ :: _ => simp at hlen

theorem bipBaseTwoLeastCommon_meetsO {w : ℕ} {p : Program} {f fCCLeast : ℕ}
    (hp : p.procs[f]? = some (bipBaseTwoLeastCommon fCCLeast))
    (hLeast : MeetsO w p fCCLeast colorCountLeastSpec fun x _ => x.2.2.2.length + 1) :
    MeetsO w p f bipBaseTwoLeastCommonSpec fun _ _ => 1 := by
  obtain ⟨K, hK⟩ := hLeast
  exact MeetsO.of_meets (bipBaseTwoLeastCommon_meets (FLeast := fun j => K * (j + 1)) hp hK)
    ⟨3 * K + 55, fun _ => by dsimp only; wr_omega⟩

/-! ### Color-class enumeration (`bipBaseColorClassCopy`) -/

wram_def bipBaseColorClassCopy (h, c, dst) {
  ccHeadBase := mem[h + 8]
  ccNextBase := mem[h + 10]
  cur := mem[ccHeadBase + c]
  k := 0
  while 0 < cur {
    e := cur - 1
    mem[dst + k] := e
    k := k + 1
    cur := mem[ccNextBase + e]
  }
  return k
}

/-- Copy all edges of color class `c ∈ [1 .. cfg.Δ]` into `dst[0 .. k - 1]` (leaving the tail
`dst[k ..]` unchanged) and return `k = G.colorCount χ c` in `O(G.colorCount χ c + 1)` steps. -/
def bipBaseColorClassCopySpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
      ℕ × List ℕ) where
  pre := fun ⟨cfg, G, χ, c, dstOld⟩ args => ⨆ (h : ℕ) (dst : ℕ),
    ⌜args = [h, c, dst] ∧ c ∈ Finset.Icc 1 cfg.Δ ∧ G.colorCount χ c ≤ dstOld.length⌝ *
    bipBase h cfg G χ * Assn.list dst dstOld
  post := fun ⟨cfg, G, χ, c, dstOld⟩ args k => ⨆ (h : ℕ) (dst : ℕ) (es : List ℕ),
    ⌜args = [h, c, dst] ∧ k = G.colorCount χ c ∧ es.length = k ∧ es.Nodup ∧
      (∀ e ∈ es, ∃ he : e < cfg.m, χ ⟨e, he⟩ = some c) ∧
      (∀ e : Fin cfg.m, χ e = some c → e.1 ∈ es)⌝ *
    bipBase h cfg G χ * Assn.list dst (es ++ dstOld.drop k)

theorem bipBaseColorClassCopy_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseColorClassCopy) :
    Meets w p f (bipBaseColorClassCopySpec.withCost fun x _ =>
      35 * x.2.1.colorCount x.2.2.1 x.2.2.2.1 + 50) := by
  sep_enter ⟨cfg, G, χ, c, dstOld⟩ with hc hdst_ge
  sep_words
  sep_apply bipBase_eq h cfg G χ
  have hhdL := h_1.dll.head_len
  have hnxL := h_1.dll.next_len
  have hc_lt : c < cfg.Δ + 1 := by have := (Finset.mem_Icc.mp hc).2; omega
  set L := ccL c
  have hhd_eq : ccHead[c]'(by wr_omega) = match L with | [] => 0 | e :: _ => e + 1 := by
    rw [← List.getD_eq_getElem ccHead 0 (by wr_omega)]
    exact h_1.dll.head_eq c hc
  have hL_nd : L.Nodup := h_1.dll.nodup c hc
  have hL_card : L.length = G.colorCount χ c := by
    have huniv := h_1.graphRep.edges_univ
    have hset : G.colorClass χ c = L.attach.toFinset.image fun x =>
        (⟨x.1, h_1.dll.lt_m c hc x.1 x.2⟩ : Fin cfg.m) := by
      ext e
      simp only [mem_colorClass, huniv, Finset.mem_univ, true_and, Finset.mem_image,
        List.mem_toFinset, List.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hec; exact ⟨e.1, (h_1.dll.mem_iff c hc e).mpr hec, Fin.eta e _⟩
      · rintro ⟨a, ha, rfl⟩; exact (h_1.dll.mem_iff c hc ⟨a, _⟩).mp ha
    unfold EdgeGraph.colorCount
    rw [hset, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (congrArg Fin.val hab)),
      List.toFinset_card_of_nodup (List.nodup_attach.mpr hL_nd), List.length_attach]
  sep_step; sep_step; sep_step; sep_step
  sep_while (fun (s : ℕ × ℕ × ℕ) =>
    ⟨[h, c, dst, cfg.ccHeadBase, cfg.ccNextBase, s.1, s.2.1, s.2.2],
     s.2.1 ≤ L.length ∧
       s.1 = (if hlt : s.2.1 < L.length then L[s.2.1] + 1 else 0),
     (L.length - s.2.1) * 35 + 12,
     [(h ↦ cfg.n), (h + 1 ↦ cfg.m), (h + 2 ↦ cfg.Δ),
      (h + 3 ↦ cfg.uBase), (h + 4 ↦ cfg.vBase), (h + 5 ↦ cfg.phiBase),
      (h + 6 ↦ cfg.incBase), (h + 7 ↦ cfg.ccBase), (h + 8 ↦ cfg.ccHeadBase),
      (h + 9 ↦ cfg.ccPrevBase), (h + 10 ↦ cfg.ccNextBase), (h + 11 ↦ cfg.vsH),
      Assn.list cfg.uBase uArr, Assn.list cfg.vBase vArr,
      Assn.list cfg.phiBase basePhi, Assn.list cfg.incBase baseInc,
      colorCount cfg.ccBase cfg.Δ cfg.m (bipBaseCCFun G χ),
      Assn.list cfg.ccHeadBase ccHead, Assn.list cfg.ccPrevBase ccPrev,
      Assn.list cfg.ccNextBase ccNext,
      vsets cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ),
      Assn.list dst (L.take s.2.1 ++ dstOld.drop s.2.1)]⟩)
    (fun (s : ℕ × ℕ × ℕ) => L.length - s.2.1)
    with ⟨cur, k, e_cur⟩
  · -- Loop body: `0 < cur`, so `k < L.length` and `cur = L[k] + 1`
    have hk_lt : k < L.length := by
      by_contra hge
      simp only [hge, ↓reduceDIte] at hinv_1
      omega
    have hcur_eq : cur = L[k]'hk_lt + 1 := by simp only [hk_lt, ↓reduceDIte] at hinv_1; exact hinv_1
    have he_lt_m : L[k]'hk_lt < cfg.m := h_1.dll.lt_m c hc _ (List.getElem_mem hk_lt)
    have hk_lt_dst : k < dstOld.length := by omega
    have hL_le_m : L.length ≤ cfg.m := by
      rw [hL_card]; unfold EdgeGraph.colorCount
      calc (G.colorClass χ c).card ≤ (Finset.univ : Finset (Fin cfg.m)).card := Finset.card_le_univ _
        _ = cfg.m := by simp
    have hk1_lt_w : k + 1 < 2 ^ w := by wr_omega
    have hnext_eq : ccNext[L[k]'hk_lt]'(by wr_omega) =
        if hlt : k + 1 < L.length then L[k + 1]'hlt + 1 else 0 := by
      have hnxt := h_1.dll.next_eq c hc k hk_lt
      change ccNext.getD (L[k]'hk_lt) 0 = _ at hnxt
      rwa [List.getD_eq_getElem ccNext 0 (by wr_omega)] at hnxt
    have hsub : cur - 1 = L[k]'hk_lt := by omega
    sep_run
    · exact WordRAM.Std.set_take_append_drop hk_lt (by omega : L.length ≤ dstOld.length) hsub.symm
    · simp only [hsub]; exact hnext_eq
  · -- Loop exit: `cur = 0`, so `k = L.length`
    have hk_eq : k = L.length := by
      by_contra hne
      have hk_lt : k < L.length := by omega
      simp only [hk_lt, ↓reduceDIte] at hinv_1
      omega
    rw [hk_eq, List.take_length]
    sep_run
    · sep_apply bipBase_intro h_1
      sep_entail
    · intro e heL
      have he_lt : e < cfg.m := h_1.dll.lt_m c hc e heL
      exact ⟨he_lt, (h_1.dll.mem_iff c hc ⟨e, he_lt⟩).mp heL⟩
    · intro e hec
      exact (h_1.dll.mem_iff c hc e).mpr hec
  · cases hL : L with
    | nil => simp [hhd_eq, hL]
    | cons a as => simp [hhd_eq, hL]

theorem bipBaseColorClassCopy_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseColorClassCopy) :
    MeetsO w p f bipBaseColorClassCopySpec fun x _ => x.2.1.colorCount x.2.2.1 x.2.2.2.1 + 1 :=
  MeetsO.of_meets (bipBaseColorClassCopy_meets hp) ⟨50, fun _ => by dsimp only; wr_omega⟩

end Sec3

end Vizing
