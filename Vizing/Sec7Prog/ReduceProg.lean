module

public import Vizing.Sec7Prog.ReduceRoundProg

/-!
# Full `Reduce-U-Edges` on Word-RAM (Lemmas 7.7–7.13) (`Vizing/Sec7Prog/ReduceProg.lean`)

Implements and verifies `reduceUEdgesProg` on `(ColoringDS, UCompDS, FanPool)`:
1. Runs `activateTrivialFansProg` (Step 1: activates all trivial fans in `ℱ`, returning `λ_α`).
2. Repeats `reduceRoundProg` while `λ_α / 2 < fanPoolSize(fpH)`, using the Claim 7.12 path-packing
   bound (`path_packing_alpha_edges`) to bound `L_hi := if λ_α = 0 then 1 else 6 * m_α / λ_α + 7`
   and pay all round and removal costs in `O(m_α + Δ · λ_α + 1)` oracle steps.
3. Tears down `FanPool` via `fanPoolClearAllProg`, returning `fanPoolFree` and all scratch arrays
   zeroed (`Assn.free`), and establishing all postconditions of Lemmas 7.7, 7.8, 7.9, and 7.13
   (aliased as `lemma_7_13_prog`).
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing Vizing.DS9 Vizing.FanProg
open scoped WordRAM.Sep

/-! ### Pure Claim 7.12 packing bound for `while half < sz` termination & credits -/

private def reduceLHi (mα lam0 : ℕ) : ℕ :=
  if lam0 = 0 then 1 else 6 * mα / lam0 + 7

private theorem mul_reduceLHi_le (mα lam0 : ℕ) :
    lam0 * reduceLHi mα lam0 ≤ 6 * mα + 7 * lam0 := by
  unfold reduceLHi
  by_cases h0 : lam0 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, Nat.mul_add]
    have hdiv := Nat.mul_div_le (6 * mα) lam0
    omega

private theorem round_L_lt_reduceLHi {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)} {ℱ₀ : Finset (VizingFan ℕ ℕ)}
    {st : ReduceState ℕ ℕ}
    (hinv : ReduceInv G κ α st) (h76 : Invariant7_6 st)
    (hsub : st.ℱ ⊆ ℱ₀)
    (hdelta : ReduceDelta G α (initReduceState χ₀ U₀ ℱ₀) st)
    (hgt : ℱ₀.card / 2 < st.ℱ.card) :
    st.L + 1 ≤ reduceLHi (G.colorCount χ₀ α) ℱ₀.card := by
  have hcard_le : st.ℱ.card ≤ ℱ₀.card := Finset.card_le_card hsub
  have hlam_pos : 0 < ℱ₀.card := by omega
  have hlam_ne : ℱ₀.card ≠ 0 := by omega
  unfold reduceLHi; simp only [hlam_ne, ↓reduceIte]
  by_cases hlt2 : st.L < 2
  · have := Nat.zero_le (6 * G.colorCount χ₀ α / ℱ₀.card); omega
  · have h2card : ℱ₀.card ≤ 2 * st.ℱ.card := by omega
    have h3half : st.L ≤ 3 * (st.L / 2) := by omega
    have hpack := path_packing_alpha_edges hinv h76
    have hα_le : G.colorCount st.χ α ≤ G.colorCount χ₀ α + ℱ₀.card := by
      have := hdelta.alpha_plus_fans_le; dsimp only [initReduceState] at this; omega
    have hmul : ℱ₀.card * st.L ≤ 6 * G.colorCount χ₀ α + 6 * ℱ₀.card := by
      calc ℱ₀.card * st.L
          ≤ (2 * st.ℱ.card) * (3 * (st.L / 2)) := Nat.mul_le_mul h2card h3half
        _ = 6 * (st.ℱ.card * (st.L / 2)) := by ring
        _ ≤ 6 * G.colorCount st.χ α := Nat.mul_le_mul_left 6 hpack
        _ ≤ 6 * (G.colorCount χ₀ α + ℱ₀.card) := Nat.mul_le_mul_left 6 hα_le
        _ = 6 * G.colorCount χ₀ α + 6 * ℱ₀.card := by ring
    have hdiv : st.L ≤ (6 * G.colorCount χ₀ α + 6 * ℱ₀.card) / ℱ₀.card := by
      rw [Nat.le_div_iff_mul_le hlam_pos, Nat.mul_comm]; exact hmul
    have hadd_div : (6 * G.colorCount χ₀ α + 6 * ℱ₀.card) / ℱ₀.card =
        6 * G.colorCount χ₀ α / ℱ₀.card + 6 := Nat.add_mul_div_right _ _ hlam_pos
    omega

private theorem card_S_le_of_inv76 {G : EdgeGraph ℕ ℕ} {κ α : ℕ} {st : ReduceState ℕ ℕ}
    (hinv : ReduceInv G κ α st) (h76 : Invariant7_6 st) :
    st.S.card ≤ st.ℱ.card * st.L := by
  calc st.S.card
      = (st.ℱ.biUnion fun F => (st.pref F).toFinset).card := by rw [hinv.inv75.S_eq_union]
    _ ≤ ∑ F ∈ st.ℱ, (st.pref F).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ F ∈ st.ℱ, (st.pref F).length := Finset.sum_le_sum fun F _ => List.toFinset_card_le _
    _ = ∑ _F ∈ st.ℱ, st.L := Finset.sum_congr rfl fun F hF => h76 F hF
    _ = st.ℱ.card * st.L := by rw [Finset.sum_const, smul_eq_mul]

/-! ### `reduceUEdgesProg`: full `Reduce-U-Edges` (Section 7.2) -/

/-- Full Word-RAM implementation of `Reduce-U-Edges(U, α, ℱ)` (Section 7.2), including full
`FanPool` teardown back to `fanPoolFree`. -/
wram_def reduceUEdgesProg (fActTriv fFPSize fReduceRound fClearAll : ℕ)
    (cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf) {
  lam0 := fActTriv(cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf)
  half := lam0 / 2
  sz := fFPSize(fpH)
  while half < sz {
    d1 := fReduceRound(cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf)
    sz := fFPSize(fpH)
  }
  d2 := fClearAll(fpH, snapBuf)
  return 0
}

structure ReduceUEdgesCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (VizingFan ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  fb : ℕ
  lb : ℕ
  cap : ℕ

structure ReduceUEdgesPre (x : ReduceUEdgesCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  simp : x.G.IsSimple
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inp : ReduceInput x.G x.cCfg.κ x.χ x.α x.U x.ℱ

/-- Whole-run postcondition bundle of `reduceUEdgesProg` (Lemmas 7.7, 7.8, 7.9, 7.13). -/
structure ReduceUEdgesPost (x : ReduceUEdgesCtx)
    (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) : Prop where
  isPartial : x.G.IsPartialColoring x.cCfg.κ χ'
  sep : x.G.IsSeparable x.cCfg.κ χ' U'
  uEdges_sub : EdgeGraph.uEdges U' ⊆ EdgeGraph.uEdges x.U
  halved : 2 * (EdgeGraph.uEdgesOfColor U' x.α).card ≤ (EdgeGraph.uEdgesOfColor x.U x.α).card
  uncol_le : (x.G.uncolored χ').card ≤ (x.G.uncolored x.χ).card
  pot_le : 3 * (EdgeGraph.uFans x.U).card + (EdgeGraph.uEdges x.U).card ≤
    3 * ((EdgeGraph.uFans U').card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)) +
      (EdgeGraph.uEdges U').card
  colorCount_le : ∀ γ, x.G.colorCount χ' γ ≤
    x.G.colorCount x.χ γ + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)
  colorCount_le_primed : ∀ γ, x.G.colorCount χ' γ ≤
    x.G.colorCount x.χ γ + 2 * (EdgeGraph.uEdgesOfColor x.U x.α).card

def reduceUEdgesSpec (w : ℕ) : OSpec DictState ReduceUEdgesCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (snapBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf] ∧ ReduceUEdgesPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap (fun _ => []) ∅ x.fb x.lb *
      Assn.free snapBuf x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (snapBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf] ∧ r = 0 ∧
        ReduceUEdgesPost x χ' U'⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      fanPoolFree fpH x.fpCfg *
      Assn.free snapBuf x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2

private structure ReduceWhileInv (x : ReduceUEdgesCtx) (L_hi : ℕ) (stC : ReduceState ℕ ℕ) : Prop where
  inv : ReduceInv x.G x.cCfg.κ x.α stC
  inv76 : Invariant7_6 stC
  L_le : stC.L ≤ L_hi
  fans_sub : stC.ℱ ⊆ x.ℱ
  delta : ReduceDelta x.G x.α (initReduceState x.χ x.U x.ℱ) stC

/-- **Lemmas 7.7–7.13 (`Reduce-U-Edges`)**: deterministic Word-RAM program under
`rdictOracle w dp isPriv`, halving `|E_α(U)|`, tearing down `FanPool` back to `fanPoolFree`,
and running in `O(m_α + Δ · λ_α + lb + fb + 1)` oracle steps.

Departure from the paper: Rather than charging `Update-Path` only to removed fans `F*`,
`reduceUEdgesProg_omeets` allocates per-fan potential credits `roundFanPot degBound L_hi` to all
`λ_α` initial fans (including surviving fans up to `L_hi ≤ 6 * m_α / λ_α + 7`), keeping the
`O(m_α + Δ · λ_α + 1)` running time of Lemma 7.13 unchanged. See `corrections/paper.md`,
"Claim 7.11". -/
theorem reduceUEdgesProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fActTriv fFPSize fReduceRound fClearAll : ℕ}
    (hw : 2 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (reduceUEdgesProg fActTriv fFPSize fReduceRound fClearAll))
    (isPriv : ℕ → Bool)
    (hActTriv : OMeets (rdictOracle w dp isPriv) w p fActTriv
      ((actTrivFansSpec w).withCost fun x _ => (5500 * x.degBound + 9600) * x.ℱ.card + 200))
    (hFPSize : OMeets (rdictOracle w dp isPriv) w p fFPSize
      (((fanPoolSizeSpec w).withCost fun _ _ => 35).toOSpec DictState))
    (hRound : OMeets (rdictOracle w dp isPriv) w p fReduceRound
      ((reduceRoundSpec w).withCost fun x _ => 1050 * x.st.ℱ.card + 150))
    (hClearAll : OMeets (rdictOracle w dp isPriv) w p fClearAll
      (((fanPoolClearAllSpec w).withCost fun x _ =>
        85 * x.2.2.2.2.2.1.card + 150 * x.2.2.2.2.2.2.2 + 720 * x.2.2.2.2.2.2.1 + 760).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((reduceUEdgesSpec w).withCost fun x _ =>
        72000 * x.G.colorCount x.χ x.α +
        (16500 * x.degBound + 118000) * x.ℱ.card +
        150 * x.lb + 720 * x.fb + 1500) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  set lam0 := x.ℱ.card with hlam0_def
  set mα := x.G.colorCount x.χ x.α with hmα_def
  set L_hi := reduceLHi mα lam0 with hLhi_def
  set B := roundFanPot x.degBound L_hi with hB_def
  have hlam_Lhi : lam0 * L_hi ≤ 6 * mα + 7 * lam0 := mul_reduceLHi_le mα lam0
  have hcard_primed : lam0 = (EdgeGraph.uEdgesOfColor x.U x.α).card :=
    hPre.inp.matchesUEdges.card_eq hPre.inp.vertexDisjoint
  let actCtx : ActTrivFansCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.α, x.χ, x.U, x.idMap, x.ℱ, x.fanMap,
     x.fb, x.lb, x.cap⟩
  have hactPre : ActTrivFansPre actCtx :=
    ⟨hPre.n_eq, hPre.m_eq, hPre.ends_lt, hPre.deg_le, hPre.cap_ge, hPre.inp⟩
  sep_step from actCtx with hpost1
  dsimp only [actCtx] at *
  sep_step
  sep_step from (x.fpCfg, x.G, st₁.ℱ, fanMap₁, st₁.pref, st₁.S, x.fb, x.lb)
  set clearBud : ℤ := 510 * (mα : ℤ) + 595 * (lam0 : ℤ) + 150 * x.lb + 720 * x.fb + 850
  have hinit_while : ReduceWhileInv x L_hi st₁ :=
    ⟨hpost1.inv, hpost1.inv76, by rw [hpost1.L_zero]; exact Nat.zero_le _, hpost1.fans_sub, hpost1.delta⟩
  -- Budget arithmetic before `sep_while`
  have hst1_card_le : st₁.ℱ.card ≤ lam0 := Finset.card_le_card hpost1.fans_sub
  have hLhi_ge1 : 1 ≤ L_hi := by
    unfold L_hi reduceLHi; split_ifs
    · omega
    · have := Nat.zero_le (6 * mα / lam0); omega
  have hB_mul : (B : ℤ) * st₁.ℱ.card ≤ (11000 * (x.degBound : ℤ) + 24000) * lam0 +
      10600 * (6 * (mα : ℤ) + 7 * lam0) := by
    have h1 : (B : ℤ) * st₁.ℱ.card ≤ (B : ℤ) * lam0 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hst1_card_le) (by omega)
    have h2 : (B : ℤ) * lam0 = (11000 * (x.degBound : ℤ) + 24000) * lam0 +
        10600 * ((lam0 * L_hi : ℕ) : ℤ) := by
      dsimp only [B, roundFanPot]; push_cast; ring
    have h3 : ((lam0 * L_hi : ℕ) : ℤ) ≤ 6 * (mα : ℤ) + 7 * lam0 := by exact_mod_cast hlam_Lhi
    omega
  have hR_mul : (1300 : ℤ) * lam0 * L_hi ≤ 7800 * (mα : ℤ) + 9100 * lam0 := by
    have h1 : (1300 : ℤ) * lam0 * L_hi = 1300 * ((lam0 * L_hi : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((lam0 * L_hi : ℕ) : ℤ) ≤ 6 * (mα : ℤ) + 7 * lam0 := by exact_mod_cast hlam_Lhi
    omega
  have hinit_cred :
      (1300 : ℤ) * lam0 * (L_hi - st₁.L) + (B : ℤ) * st₁.ℱ.card + clearBud ≤
        ((72000 * mα + (16500 * x.degBound + 118000) * lam0 + 150 * x.lb + 720 * x.fb + 1500 : ℕ) : ℤ) -
          ((5500 * x.degBound + 9600) * lam0 + 200 : ℕ) - 35 - 100 := by
    rw [hpost1.L_zero]; simp only [Nat.cast_zero, sub_zero]
    have hexp1 : ((16500 * x.degBound + 118000) * lam0 : ℤ) =
        (5500 * x.degBound + 9600) * lam0 + (11000 * x.degBound + 108400) * lam0 := by ring
    have hexp2 : ((11000 * x.degBound + 24000) * lam0 : ℤ) + 10600 * (6 * mα + 7 * lam0) +
        (7800 * mα + 9100 * lam0) + clearBud =
        71910 * mα + (11000 * x.degBound + 107895) * lam0 + 150 * x.lb + 720 * x.fb + 850 := by
      dsimp only [clearBud]; ring
    have hyb : (11000 * (x.degBound : ℤ) + 107895) * lam0 ≤
        (11000 * (x.degBound : ℤ) + 108400) * lam0 :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    push_cast at hexp1 hexp2 ⊢
    omega
  sep_while
    (fun (st : ReduceState ℕ ℕ × (ℕ → Option (UComponent ℕ ℕ)) ×
        (ℕ → Option (VizingFan ℕ ℕ)) × DictState × ℕ) =>
      ⟨[cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf, lam0, lam0 / 2, st.1.ℱ.card, st.2.2.2.2, 0],
        st.2.2.2.1,
        ReduceWhileInv x L_hi st.1,
        (1300 : ℤ) * lam0 * (L_hi - st.1.L) + (B : ℤ) * st.1.ℱ.card + clearBud,
        [coloringDS w cH x.cCfg x.G st.1.χ st.2.2.2.1,
         uCompDS w uH x.cCfg x.uCfg x.G st.1.χ st.1.U st.2.1 st.2.2.2.1,
         fanPoolDS w fpH x.fpCfg x.G st.1.ℱ st.2.2.1 st.1.pref st.1.S x.fb x.lb,
         Assn.free snapBuf x.cCfg.m,
         Assn.free vBuf x.cap, Assn.free eBuf x.cap, Assn.free cBuf x.cap,
         Assn.free outBuf 2]⟩)
    (fun st => L_hi - st.1.L)
    from (st₁, idMap₁, fanMap₁, ds_1, 0)
    with ⟨stC, idMapC, fanMapC, dsC, d1Tmp⟩
  · -- Loop body: `lam0 / 2 < stC.ℱ.card`
    have hinvC : ReduceWhileInv x L_hi stC := by assumption
    have hgt : lam0 / 2 < stC.ℱ.card := by wr_omega
    have hL_next : stC.L + 1 ≤ L_hi :=
      round_L_lt_reduceLHi hinvC.inv hinvC.inv76 hinvC.fans_sub hinvC.delta hgt
    have hcard_le : stC.ℱ.card ≤ lam0 := Finset.card_le_card hinvC.fans_sub
    have hlam_pos : 1 ≤ lam0 := by omega
    let rndCtx : ReduceRoundCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.α, L_hi, stC, idMapC, fanMapC,
       x.fb, x.lb, x.cap⟩
    have hrndPre : ReduceRoundPre rndCtx :=
      ⟨hPre.n_eq, hPre.m_eq, hPre.simp, hPre.ends_lt, hPre.deg_le, hPre.cap_ge,
       hinvC.inv, hinvC.inv76, hL_next⟩
    sep_step from rndCtx with hpostR
    dsimp only [rndCtx] at *
    have hLeq : st'.L = stC.L + 1 := hpostR.L_eq
    have hnext_inv : ReduceWhileInv x L_hi st' :=
      ⟨hpostR.inv, hpostR.inv76, by rw [hLeq]; exact hL_next,
       Finset.Subset.trans hpostR.fans_sub hinvC.fans_sub, hinvC.delta.trans hpostR.delta⟩
    have hmeas : L_hi - st'.L < L_hi - stC.L := by rw [hLeq]; omega
    have hdiff_R : (1300 : ℤ) * lam0 * ((L_hi : ℤ) - stC.L) -
        (1300 : ℤ) * lam0 * ((L_hi : ℤ) - st'.L) = 1300 * (lam0 : ℤ) := by
      rw [hLeq]; push_cast; ring
    sep_step from (x.fpCfg, x.G, st'.ℱ, fanMap', st'.pref, st'.S, x.fb, x.lb)
    dsimp only [B]; omega
  · -- Loop exit: `stC.ℱ.card ≤ lam0 / 2` -> tear down `FanPool` via `fClearAll`!
    have hinvEnd : ReduceWhileInv x L_hi stC := by assumption
    have hle_half : stC.ℱ.card ≤ lam0 / 2 := by wr_omega
    have hcard_le : stC.ℱ.card ≤ lam0 := Finset.card_le_card hinvEnd.fans_sub
    have hS_le : stC.S.card ≤ 6 * mα + 7 * lam0 := by
      calc stC.S.card ≤ stC.ℱ.card * stC.L := card_S_le_of_inv76 hinvEnd.inv hinvEnd.inv76
        _ ≤ lam0 * L_hi := Nat.mul_le_mul hcard_le hinvEnd.L_le
        _ ≤ 6 * mα + 7 * lam0 := hlam_Lhi
    have hhalved : 2 * (EdgeGraph.uEdgesOfColor stC.U x.α).card ≤ (EdgeGraph.uEdgesOfColor x.U x.α).card := by
      rw [← hinvEnd.inv.inv75.card_eq, ← hcard_primed]; omega
    have hcc_primed : ∀ γ, x.G.colorCount stC.χ γ ≤
        x.G.colorCount x.χ γ + 2 * (EdgeGraph.uEdgesOfColor x.U x.α).card := by
      intro γ
      have h1 := hinvEnd.delta.colorCount_le γ
      have h2 := hinvEnd.delta.uncolored_sub_le_fans_sub
      dsimp only [initReduceState] at h1 h2
      rw [← hcard_primed]; omega
    have hpost : ReduceUEdgesPost x stC.χ stC.U :=
      ⟨hinvEnd.inv.isPartial, hinvEnd.inv.inv75.isSeparable, hinvEnd.delta.uEdges_sub,
       hhalved, hinvEnd.delta.uncolored_le, hinvEnd.delta.potential_le,
       hinvEnd.delta.colorCount_le, hcc_primed⟩
    have hsnap_eq : Assn.free snapBuf x.cCfg.m = Assn.free snapBuf x.fpCfg.m := by rw [hPre.m_eq]
    sep_apply hsnap_eq
    sep_step from (x.fpCfg, x.G, stC.ℱ, fanMapC, stC.pref, stC.S, x.fb, x.lb)
    sep_apply hsnap_eq.symm
    sep_step
    have hnonneg1 : (0 : ℤ) ≤ 1300 * (lam0 : ℤ) * ((L_hi : ℤ) - stC.L) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by have := hinvEnd.L_le; omega)
    have hnonneg2 : (0 : ℤ) ≤ (B : ℤ) * stC.ℱ.card :=
      mul_nonneg (by omega) (by omega)
    dsimp only [clearBud]; omega
  · rw [← hlam0_def]; omega

/-- Alias matching the paper's numbering for Section 7.2 (Lemmas 7.7–7.13). -/
abbrev lemma_7_13_prog := @reduceUEdgesProg_omeets

end Vizing.Sec7Prog
