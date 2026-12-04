module

public import Vizing.Sec8Prog.ColorUFansProg
public import Vizing.Final.Interfaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calling-convention adapter for `Color-U-Fans` (`colorUFansExtendAdapter`)

Adapts `colorUFansProg(cH, uH, scratch, inPhi, Δ)` (`Vizing/Sec8Prog/ColorUFansProg.lean`)
to the calling convention `(cH, uH, Δ, vScrP, eScrP)` expected by `Extend-To`
(`Vizing/ExtendProg/CalleeSpecs.lean`) for both simple graphs (`PaletteMode.simple`, `κ = Δ + 1`)
and loopless multigraphs (`PaletteMode.multi`, `κ = Δ + μ`):

* Reorders arguments `(cH, uH, Δ, vScrP, eScrP)` directly to `(cH, uH, eScrP, vScrP, Δ)` and
  calls `colorUFansProg` with `Δ` unchanged (no clamp).

Main declarations:
* `colorUFansExtendAdapter`: the 2-line WordRAM argument-reordering adapter procedure.
* `colorUFansExtendConstUf cDel`: linear expected-time constant `colorUFansTimeConst cDel / 2 + 25`
  (`44168775` at `cDel = 1350`).
* `colorUFansExtendOSpec`: unified mode-polymorphic `OSpec` covering both simple and multigraph
  palettes (`2 ≤ Δ ≤ κ ≤ 2 * Δ`, `Δ ≤ 2 * m`).
* `colorUFansExtendAdapter_omeetsTail`: `OMeetsTail` with `α = 2 * constUf * m` and `β = |U| / 100`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.EdgeGraph

namespace Vizing.Sec8Prog

/-! ### Pure helpers for `IsUFanOnly` and `ceilDiv` -/

/-- When `IsUFanOnly U`, mapping `UComponent.fan` over `extractUFans U` recovers `U`. -/
theorem image_fan_extractUFans {V E : Type*} [DecidableEq V] [DecidableEq E]
    {U : Finset (UComponent V E)} (hfans : IsUFanOnly U) :
    (extractUFans U).image UComponent.fan = U := by
  ext g
  simp only [Finset.mem_image, mem_extractUFans]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact hf
  · intro hg
    obtain ⟨f, rfl⟩ := hfans g hg
    exact ⟨f, hg, rfl⟩

/-- `G.IsSeparable κ χ U` with `IsUFanOnly U` is equivalent to `G.IsSeparableUFans κ χ (extractUFans U)`. -/
theorem isSeparableUFans_extractUFans {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hsep : G.IsSeparable κ χ U) (hfans : IsUFanOnly U) :
    G.IsSeparableUFans κ χ (extractUFans U) := by
  unfold EdgeGraph.IsSeparableUFans asUComponents
  rwa [image_fan_extractUFans hfans]

/-- `IsUFanOnly (U'.image UComponent.fan)` holds for every `U' : Finset (UFan V E)`. -/
theorem isUFanOnly_image_fan {V E : Type*} [DecidableEq V] [DecidableEq E]
    (U' : Finset (UFan V E)) : IsUFanOnly (U'.image UComponent.fan) := by
  intro g hg
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hg
  exact ⟨f, rfl⟩

/-- `a ≤ d * c` implies `ceilDiv a d ≤ c` for `1 ≤ d`. -/
theorem ceilDiv_le_of_le_mul {a d c : ℕ} (hd : 1 ≤ d) (hle : a ≤ d * c) :
    ceilDiv a d ≤ c := by
  unfold ceilDiv
  have hlt : a + d - 1 < d * (c + 1) := by
    have : d * (c + 1) = d * c + d := by ring
    omega
  have hdiv : (a + d - 1) / d < c + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    rw [Nat.mul_comm]; exact hlt)
  omega

/-- Every vertex degree in `G` is at most `G.edges.card`. -/
theorem deg_le_edges_card (G : EdgeGraph ℕ ℕ) (v : ℕ) : G.deg v ≤ G.edges.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-! ### Adapter procedure and mode-polymorphic specification -/

/-- Calling-convention adapter for `colorUFansProg`: takes `(cH, uH, Δ, vScrP, eScrP)` and calls
`fColorUFans(cH, uH, eScrP, vScrP, Δ)`. -/
wram_def colorUFansExtendAdapter (fColorUFans : ℕ) (cH, uH, Δ, vScrP, eScrP) {
  d := fColorUFans(cH, uH, eScrP, vScrP, Δ)
  return 0
}

/-- Linear expected-time constant `constUf` (`2 * constUf * m` tail threshold) for
`colorUFansExtendAdapter`, absorbing the `≤ 9`-step adapter overhead. -/
def colorUFansExtendConstUf (cDel : ℕ) : ℕ :=
  colorUFansTimeConst cDel / 2 + 25

/-- Unified mode-polymorphic `OSpec` for `colorUFansExtendAdapter`, covering both simple graphs
(`cCfg.mode = .simple`, `cCfg.κ = Δ + 1`) and loopless multigraphs (`cCfg.mode = .multi`,
`cCfg.κ = Δ + μ` with `μ ≤ Δ`), assuming `Δ ≤ 2 * cCfg.m`. -/
def colorUFansExtendOSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, Δ) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        2 ≤ Δ ∧
        Δ ≤ cCfg.κ ∧
        cCfg.κ ≤ 2 * Δ ∧
        Δ ≤ 2 * cCfg.m ∧
        (∀ v < cCfg.n, G.deg v ≤ Δ) ∧
        G.IsSeparable cCfg.κ χ U ∧
        IsUFanOnly U ∧
        1 ≤ U.card ∧
        225 * cCfg.m + 20 < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.free vScrP cCfg.n *
      Assn.free eScrP (sec8ScratchWords cCfg.m)
  post := fun (cCfg, uCfg, G, χ, U, _, Δ) args ds₀ v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        v = 0 ∧
        (∃ C ⊆ G.uncolored χ, G.ExtendsTo cCfg.κ χ χ' C ∧ ceilDiv U.card 864 ≤ C.card) ∧
        G.IsSeparable cCfg.κ χ' U' ∧
        IsUFanOnly U' ∧
        DictPreservesTagGe2 ds₀ ds'⌝ *
      coloringDS w cH cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' U' idMap' ds' *
      Assn.free vScrP cCfg.n *
      Assn.free eScrP (sec8ScratchWords cCfg.m)

/-! ### Decomposition and verification of `colorUFansExtendAdapter` -/

private def adapterCallStmt (fColorUFans : ℕ) : Stmt :=
  .call 5 fColorUFans [.reg 0, .reg 1, .reg 4, .reg 3, .reg 2]
private def adapterRetStmt : Stmt := .ret (.const 0)

private theorem adapter_body_eq (fColorUFans : ℕ) :
    colorUFansExtendAdapter fColorUFans =
      .seq (adapterCallStmt fColorUFans) adapterRetStmt := rfl

private theorem zeroCredit_adapterMem (w cH uH vScrP eScrP : ℕ) (cCfg : ColoringCfg)
    (uCfg : UCompCfg) (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) :
    Assn.ZeroCredit (coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.free vScrP cCfg.n * Assn.free eScrP (sec8ScratchWords cCfg.m)) :=
  Assn.zeroCredit_mul
    (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _)
        (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
      (Assn.zeroCredit_list _ _))
    (Assn.zeroCredit_list _ _)

/-- **Unified `OMeetsTail` for `colorUFansExtendAdapter`**: works for both simple graphs
(`PaletteMode.simple`, `κ = Δ + 1`) and loopless multigraphs (`PaletteMode.multi`, `κ = Δ + μ`
with `μ ≤ Δ`), passing `Δ` directly to `colorUFansProg`. -/
theorem colorUFansExtendAdapter_omeetsTail {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fColorUFans cDel : ℕ}
    (isPriv : ℕ → Bool)
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colorUFansExtendAdapter fColorUFans))
    (hCol : OMeetsTail (rdictOracle w dp isPriv) w p fColorUFans (colorUFansSpec w)
      (fun d _ _ => ((colorUFansTimeConst cDel * d.cCfg.m : ℕ) : ℝ))
      (fun d _ _ => (d.U₀.card : ℝ) / 100)) :
    OMeetsTail (rdictOracle w dp isPriv) w p f (colorUFansExtendOSpec w)
      (fun (_, _, G, _, _, _, _) _ _ =>
        2 * ((colorUFansExtendConstUf cDel : ℝ) * (G.edges.card : ℝ)))
      (fun (_, _, _, _, U, _, _) _ _ => (U.card : ℝ) / 100) := by
  set O := rdictOracle w dp isPriv
  have hO : O.call f = none := rdictOracle_call_of_not_isHash hf
  refine OMeetsTail.of_body hO hp fun ⟨cCfg, uCfg, G, χ, U, idMap, Δ⟩ args ds₀ => ?_
  dsimp only [colorUFansExtendOSpec]
  refine OTriTail.mono_pre (P := fun ρ ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        2 ≤ Δ ∧ Δ ≤ cCfg.κ ∧ cCfg.κ ≤ 2 * Δ ∧ Δ ≤ 2 * cCfg.m ∧
        (∀ v < cCfg.n, G.deg v ≤ Δ) ∧
        G.IsSeparable cCfg.κ χ U ∧ IsUFanOnly U ∧ 1 ≤ U.card ∧
        225 * cCfg.m + 20 < 2 ^ w⌝ *
      (⌜ρ = argRegs args ∧ ds = ds₀⌝ *
        (coloringDS w cH cCfg G χ ds₀ *
          uCompDS w uH cCfg uCfg G χ U idMap ds₀ *
          Assn.free vScrP cCfg.n *
          Assn.free eScrP (sec8ScratchWords cCfg.m)))) ?_ (fun ρ ds => by
      simp only [Assn.mul_iSup]
      refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
        Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP => ?_
      refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP ?_)))
      exact le_of_eq (by ac_rfl))
  refine OTriTail.exists_pre fun cH => OTriTail.exists_pre fun uH =>
    OTriTail.exists_pre fun vScrP => OTriTail.exists_pre fun eScrP => ?_
  refine OTriTail.pure_pre fun ⟨hargs, hΔ2, hΔκ, hκ2Δ, hΔ2m, hdeg, hsep, hfans, hUpos, h225⟩ => ?_
  refine OTriTail.of_wordFact
    (φ := G.IsPartialColoring cCfg.κ χ ∧ G.edges = Finset.range cCfg.m ∧ 1 ≤ cCfg.m ∧
      eScrP + sec8ScratchWords cCfg.m ≤ 2 ^ w)
    (fun ρ ds => by
      have h1 : WordFact w (coloringDS w cH cCfg G χ ds₀)
          (G.IsPartialColoring cCfg.κ χ ∧ G.edges = Finset.range cCfg.m ∧ 1 ≤ cCfg.m) :=
        WordFact.coloringDS.mono fun h => ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩
      have h2 : WordFact w (Assn.free eScrP (sec8ScratchWords cCfg.m))
          (eScrP + sec8ScratchWords cCfg.m ≤ 2 ^ w) :=
        (WordFact.list eScrP (List.replicate (sec8ScratchWords cCfg.m) 0)).mono fun h => by
          have hne : List.replicate (sec8ScratchWords cCfg.m) 0 ≠ [] := by
            simp [sec8ScratchWords]
          simpa [List.length_replicate] using h.1 hne
      have h12 := ((((h1.mul_right (uCompDS w uH cCfg uCfg G χ U idMap ds₀)).mul_right
        (Assn.free vScrP cCfg.n)).mul h2).mul_left (⌜ρ = argRegs args ∧ ds = ds₀⌝))
      exact h12.mono fun ⟨⟨hpart, hE, hm1⟩, heScr⟩ => ⟨hpart, hE, hm1, heScr⟩)
    fun ⟨hpart, hE, hm1, heScr_end⟩ => ?_
  rw [hargs, adapter_body_eq]
  have hG_card : G.edges.card = cCfg.m := by rw [hE, Finset.card_range]
  set U₀ := extractUFans U
  have hU₀_img : U₀.image UComponent.fan = U := image_fan_extractUFans hfans
  have hU₀_card : U₀.card = U.card := card_extractUFans_of_isUFanOnly hfans
  have hU₀_sep : G.IsSeparableUFans cCfg.κ χ U₀ := isSeparableUFans_extractUFans hsep hfans
  have h128_lt : 128 * cCfg.m + 48 * Δ < 2 ^ w := by omega
  have hw15 : 15 < 2 ^ w := by omega
  have h0_lt : 0 < 2 ^ w := by omega
  set dCall : ColorUFansCallData := ⟨cCfg, uCfg, G, χ, U₀, idMap, Δ⟩
  set ρ₀ := argRegs [cH, uH, Δ, vScrP, eScrP]
  set M := coloringDS w cH cCfg G χ ds₀ * uCompDS w uH cCfg uCfg G χ U idMap ds₀ *
    Assn.free vScrP cCfg.n * Assn.free eScrP (sec8ScratchWords cCfg.m)
  -- Step A: Randomized call `d := fColorUFans(cH, uH, eScrP, vScrP, Δ)`
  have hcall := OTriTail.call (O := O) (w := w) (p := p) (f := fColorUFans) (r := 5)
    (es := [.reg 0, .reg 1, .reg 4, .reg 3, .reg 2]) (x := dCall)
    (vs := [cH, uH, eScrP, vScrP, Δ]) (ρ := ρ₀) (ds := ds₀) (F := 1) hCol (fun _ _ h => h.2)
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs])) EvalsArgsO.nil)))))
  set R_call : Outcome → Regs → DictState → Assn :=
    oOutcomePost (fun _ ds' =>
      ⨆ (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
        (idMap' : ℕ → Option (UComponent ℕ ℕ)),
        ⌜(∃ C ⊆ G.uncolored χ, G.ExtendsTo cCfg.κ χ χ' C ∧ ceilDiv U.card 864 ≤ C.card) ∧
          G.IsSeparable cCfg.κ χ' U' ∧ IsUFanOnly U' ∧ DictPreservesTagGe2 ds₀ ds'⌝ *
        coloringDS w cH cCfg G χ' ds' *
        uCompDS w uH cCfg uCfg G χ' U' idMap' ds' *
        Assn.free vScrP cCfg.n *
        Assn.free eScrP (sec8ScratchWords cCfg.m))
      (fun _ _ _ => ⊥)
  have hcall' : OTriTail O w p (fun ρ ds => ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * M) (adapterCallStmt fColorUFans)
      R_call (((colorUFansTimeConst cDel * cCfg.m : ℕ) : ℝ) +
        ((argsSize [.reg 0, .reg 1, .reg 4, .reg 3, .reg 2] + 1 : ℕ) : ℝ))
      ((U.card : ℝ) / 100) := by
    refine hcall.conseq (fun ρ ds => ?_) (fun o ρ ds' => ?_) le_rfl (by simp [dCall, hU₀_card])
    · refine le_trans ?_ (Assn.le_mul_gc _)
      simp only [mul_one, colorUFansSpec, colorUFansPre, dCall]
      refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => ?_
      refine Assn.le_pure_mul ⟨hρ, hds⟩ ?_
      refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of eScrP (Assn.le_iSup_of vScrP ?_)))
      rw [hU₀_img]
      have hM_perm : M =
          coloringDS w cH cCfg G χ ds₀ *
          (uCompDS w uH cCfg uCfg G χ U idMap ds₀ *
          (Assn.free eScrP (sec8ScratchWords cCfg.m) *
          Assn.free vScrP cCfg.n)) := by
        dsimp only [M]; ac_rfl
      rw [hM_perm]
      simp only [mul_assoc]
      refine Assn.le_pure_mul ⟨trivial, hΔ2, hΔκ, hκ2Δ, hΔ2m, hdeg,
        by omega, hpart, hU₀_sep, heScr_end, h128_lt, hw15⟩ le_rfl
    · refine Assn.iSup_le_iff'.mpr fun v => Assn.pure_mul_le.mpr fun ⟨ho, _⟩ => ?_
      subst ho
      refine le_trans ?_ (Assn.le_mul_gc _)
      simp only [mul_one, colorUFansSpec, colorUFansPost, dCall, R_call, oOutcomePost]
      refine Assn.iSup_le_iff'.mpr fun cH' => Assn.iSup_le_iff'.mpr fun uH' =>
        Assn.iSup_le_iff'.mpr fun scr' => Assn.iSup_le_iff'.mpr fun inP' =>
        Assn.iSup_le_iff'.mpr fun χ' => Assn.iSup_le_iff'.mpr fun Uf' =>
        Assn.iSup_le_iff'.mpr fun C => Assn.iSup_le_iff'.mpr fun idMap' => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨heq, _, hExt, hCsub, h864, hUf_sep, hpres⟩ => ?_
      simp only [List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl, rfl, rfl, _⟩ := heq
      refine Assn.le_iSup_of χ' (Assn.le_iSup_of (Uf'.image UComponent.fan) (Assn.le_iSup_of idMap' ?_))
      have hceil : ceilDiv U.card 864 ≤ C.card :=
        ceilDiv_le_of_le_mul (by omega) (hU₀_card ▸ h864)
      have hperm :
          coloringDS w cH cCfg G χ' ds' *
          (uCompDS w uH cCfg uCfg G χ' (Uf'.image UComponent.fan) idMap' ds' *
          (Assn.free eScrP (sec8ScratchWords cCfg.m) * Assn.free vScrP cCfg.n)) =
          coloringDS w cH cCfg G χ' ds' *
          (uCompDS w uH cCfg uCfg G χ' (Uf'.image UComponent.fan) idMap' ds' *
          (Assn.free vScrP cCfg.n * Assn.free eScrP (sec8ScratchWords cCfg.m))) := by ac_rfl
      rw [hperm]
      exact Assn.le_pure_mul ⟨⟨C, hCsub, hExt, hceil⟩, hUf_sep, isUFanOnly_image_fan Uf', hpres⟩ le_rfl
  -- Step B: Suffix `return 0` (`≤ 2` steps) via `OTriTail.seq_det_right`
  set Q_final : Outcome → Regs → DictState → Assn := fun o _ ds' =>
    ⨆ (cH' : ℕ) (uH' : ℕ) (vScrP' : ℕ) (eScrP' : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜[cH, uH, Δ, vScrP, eScrP] = [cH', uH', Δ, vScrP', eScrP'] ∧
        o.value = 0 ∧
        (∃ C ⊆ G.uncolored χ, G.ExtendsTo cCfg.κ χ χ' C ∧ ceilDiv U.card 864 ≤ C.card) ∧
        G.IsSeparable cCfg.κ χ' U' ∧
        IsUFanOnly U' ∧
        DictPreservesTagGe2 ds₀ ds'⌝ *
      coloringDS w cH' cCfg G χ' ds' *
      uCompDS w uH' cCfg uCfg G χ' U' idMap' ds' *
      Assn.free vScrP' cCfg.n *
      Assn.free eScrP' (sec8ScratchWords cCfg.m)
  have hret_otri : OTri O w p (fun ρ ds => $ (2 : ℤ) * R_call .normal ρ ds) adapterRetStmt Q_final := by
    intro st ds ω h hf cr hpre' hd hin hok hw
    have hR' : R_call .normal st.regs ds h (cr - 2) := Assn.credits_mul_apply.mp hpre'
    dsimp only [R_call, oOutcomePost] at hR'
    obtain ⟨χ', hR'⟩ := (Assn.iSup_apply _ _ _).mp hR'
    obtain ⟨U', hR'⟩ := (Assn.iSup_apply _ _ _).mp hR'
    obtain ⟨idMap', hR'⟩ := (Assn.iSup_apply _ _ _).mp hR'
    obtain ⟨hpure, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hR')
    have hc0 : cr - 2 = 0 :=
      zeroCredit_adapterMem w cH uH vScrP eScrP cCfg uCfg G χ' U' idMap' ds h
        (cr - 2) (by simpa only [mul_assoc] using hmem)
    have hRun : RunsO O w p ω adapterRetStmt st ds (.returned 0) st ds 2 := by
      rw [adapterRetStmt, runsO_ret_iff]
      exact ⟨0, by simp [Expr.evalOut, h0_lt], rfl, rfl, rfl, rfl⟩
    refine ⟨.returned 0, st, ds, 2, h, cr - 2, hRun, ?_, hd, hin, hok, by omega⟩
    refine ⟨h, Heap.empty, 0, cr - 2, Heap.disjoint_empty_right h, by simp, by omega, ?_,
      by show (0 : ℤ) ≤ _; omega⟩
    dsimp only [Q_final]
    refine (Assn.iSup_apply _ _ _).mpr ⟨cH, (Assn.iSup_apply _ _ _).mpr ⟨uH,
      (Assn.iSup_apply _ _ _).mpr ⟨vScrP, (Assn.iSup_apply _ _ _).mpr ⟨eScrP,
      (Assn.iSup_apply _ _ _).mpr ⟨χ', (Assn.iSup_apply _ _ _).mpr ⟨U',
      (Assn.iSup_apply _ _ _).mpr ⟨idMap', ?_⟩⟩⟩⟩⟩⟩⟩
    have hq : (⌜[cH, uH, Δ, vScrP, eScrP] = [cH, uH, Δ, vScrP, eScrP] ∧
        (Outcome.returned 0).value = 0 ∧
        (∃ C ⊆ G.uncolored χ, G.ExtendsTo cCfg.κ χ χ' C ∧ ceilDiv U.card 864 ≤ C.card) ∧
        G.IsSeparable cCfg.κ χ' U' ∧ IsUFanOnly U' ∧ DictPreservesTagGe2 ds₀ ds⌝ *
        (coloringDS w cH cCfg G χ' ds *
          (uCompDS w uH cCfg uCfg G χ' U' idMap' ds *
            (Assn.free vScrP cCfg.n * Assn.free eScrP (sec8ScratchWords cCfg.m))))) h 0 :=
      Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl, hpure⟩, hc0 ▸ hmem⟩
    simpa only [mul_assoc] using hq
  have hQ_zero : ∀ o ρ ds, Assn.ZeroCredit (Q_final o ρ ds) := fun _ _ _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_coloringDS _ _ _ _ _ _))
        (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _)) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _)
  have hcall_ret := OTriTail.seq_det_right (by positivity) hcall' hret_otri hQ_zero
    (fun _ _ _ _ _ h => False.elim h)
  -- Tighten total `α` to `2 * (colorUFansExtendConstUf cDel * G.edges.card)`
  have hα_le : (((colorUFansTimeConst cDel * cCfg.m : ℕ) : ℝ) +
        ((argsSize [.reg 0, .reg 1, .reg 4, .reg 3, .reg 2] + 1 : ℕ) : ℝ)) +
        ((2 + 1 : ℕ) : ℝ) ≤
      2 * ((colorUFansExtendConstUf cDel : ℝ) * (G.edges.card : ℝ)) := by
    have hargs_sz : argsSize [.reg 0, .reg 1, .reg 4, .reg 3, .reg 2] = 5 := rfl
    rw [hargs_sz, hG_card]
    have hconst : colorUFansTimeConst cDel + 9 ≤ 2 * colorUFansExtendConstUf cDel := by
      unfold colorUFansExtendConstUf colorUFansTimeConst; omega
    have hm1R : (1 : ℝ) ≤ (cCfg.m : ℝ) := by exact_mod_cast hm1
    have hconstR : ((colorUFansTimeConst cDel : ℝ) + 9) ≤ 2 * (colorUFansExtendConstUf cDel : ℝ) := by
      exact_mod_cast hconst
    push_cast
    nlinarith
  exact hcall_ret.mono_bound hα_le le_rfl

end Vizing.Sec8Prog
