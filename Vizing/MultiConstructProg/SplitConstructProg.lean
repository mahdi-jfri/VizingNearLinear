module

public import Vizing.MultiConstructProg.MainProg
public import Vizing.Sec7Prog.SplitConstructProg

/-!
# Split-Scratch Multigraph `Construct-U-Fans` Entry Point (`Vizing/MultiConstructProg/SplitConstructProg.lean`)

Provides the split-scratch layout `(vScrP, eScrP)` and 5-argument calling convention
`[cH, uH, Δ, vScrP, eScrP]` required by multigraph `Extend-To`
(`Vizing/ExtendProg/CalleeSpecs.lean`, `ConstructUFansProgCfg`, `multiConstructUFansProgOSpec`,
`MultiConstructUFansProgMeets`):

* Uses `Vizing.Sec7Prog.FanPoolCfg.ofSplit vScrP eScrP n m` to place the three reusable
  vertex-indexed arrays (`vFanId`, `vFanPos`, `seenVertex`, `3 * n` words) in `vScrP` and all
  remaining edge/fan/color scratch buffers (`≤ 45 * m + 30` words) in `eScrP`.
* `multiConstructUFansProgCfg : ConstructUFansProgCfg` (`vertArrays := 3`, `scratchSlope := 45`,
  `scratchConst := 30`, `constCuf := 480200`, `wordN := 1`, `wordM := 12`, `wordConst := 20`).
* `multiConstructUFansExtendProg` and **`multiConstructUFansExtendProg_omeets`**: reads
  `(n, m, κ, D)` from the `ColoringDS` header at `cH`, sets `μ = κ - Δ`, carves the split-scratch
  pointers, invokes `multiConstructUFansProg`, and directly discharges
  `Vizing.ExtendProg.MultiConstructUFansProgMeets multiConstructUFansProgCfg dp isPriv w p f`
  for every word size `w` and every private-address predicate `isPriv`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing Vizing.DS9 Vizing.FanProg Vizing.Sec7Prog Vizing.ExtendProg
open scoped WordRAM.Sep

/-! ### Split-scratch layout `(vScrP, eScrP)` -/

/-- Exact edge-indexed scratch size in words for multigraph `Construct-U-Fans`:
`29 * m + 19` (`FanPool` edge block) + `3 * m` (`metaBuf`) + `4 * m + 8` (`snapBuf`, `compBuf`,
`ueU`, `ueV`, `ueE`) + `5 * Δ` (`vBuf`, `eBuf`, `pBuf`, `qCol`, `qPar`) + `2 * κ + 1`
(`cBuf`, `seenColor`) + `2` (`outBuf`) = `36 * m + 5 * Δ + 2 * κ + 30`. -/
def multiConstructEdgeScratchSize (m Δ κ : ℕ) : ℕ :=
  36 * m + 5 * Δ + 2 * κ + 30

private theorem free_split_eq {a s₁ s₂ s a' : ℕ} (hs : s = s₁ + s₂) (ha : a' = a + s₁) :
    Assn.free a s = Assn.free a s₁ * Assn.free a' s₂ := by
  rw [hs, ha, Assn.free_add']

/-- Split `Assn.free vScrP (3 * n)` into `2 * n` words for `FanPoolCfg.ofSplit` (`vFanId`,
`vFanPos`) plus `n` words for `seenVertex`. -/
theorem multiConstructVertScratch_eq (vScrP n : ℕ) :
    Assn.free vScrP (3 * n) =
      Assn.free vScrP (2 * n) * Assn.free (vScrP + 2 * n) n :=
  free_split_eq (by omega) rfl

/-- Carve `multiConstructEdgeScratchSize m Δ κ` words from `Assn.free eScrP (45 * m + 30)` when
`Δ ≤ m` and `κ ≤ 2 * Δ`, leaving the unused tail framed out. -/
theorem multiConstructEdgeScratch_split_tail (eScrP m Δ κ : ℕ) (hΔ : Δ ≤ m) (hκ : κ ≤ 2 * Δ) :
    Assn.free eScrP (45 * m + 30) =
      Assn.free eScrP (multiConstructEdgeScratchSize m Δ κ) *
      Assn.free (eScrP + multiConstructEdgeScratchSize m Δ κ) (9 * m - (5 * Δ + 2 * κ)) :=
  free_split_eq (by unfold multiConstructEdgeScratchSize; omega) rfl

/-- Split `Assn.free eScrP (multiConstructEdgeScratchSize m Δ κ)` into `FanPool`'s edge block
(`29 * m + 19` words), `metaBuf` (`3 * m` words), and all fourteen auxiliary scratch buffers. -/
theorem multiConstructSplitScratch_eq (eScrP m Δ κ : ℕ) :
    Assn.free eScrP (multiConstructEdgeScratchSize m Δ κ) =
      Assn.free eScrP (29 * m + 19) *
      Assn.free (eScrP + 19 + 29 * m) (3 * m) *
      Assn.free (eScrP + 19 + 32 * m) m *
      Assn.free (eScrP + 19 + 33 * m) 8 *
      Assn.free (eScrP + 27 + 33 * m) m *
      Assn.free (eScrP + 27 + 34 * m) m *
      Assn.free (eScrP + 27 + 35 * m) m *
      Assn.free (eScrP + 27 + 36 * m) Δ *
      Assn.free (eScrP + 27 + 36 * m + Δ) Δ *
      Assn.free (eScrP + 27 + 36 * m + 2 * Δ) Δ *
      Assn.free (eScrP + 27 + 36 * m + 3 * Δ) κ *
      Assn.free (eScrP + 27 + 36 * m + 3 * Δ + κ) (κ + 1) *
      Assn.free (eScrP + 28 + 36 * m + 3 * Δ + 2 * κ) Δ *
      Assn.free (eScrP + 28 + 36 * m + 4 * Δ + 2 * κ) Δ *
      Assn.free (eScrP + 28 + 36 * m + 5 * Δ + 2 * κ) 2 := by
  unfold multiConstructEdgeScratchSize
  rw [free_split_eq (s₁ := 36 * m + 5 * Δ + 2 * κ + 28) (s₂ := 2)
        (a' := eScrP + 28 + 36 * m + 5 * Δ + 2 * κ) (by omega) (by omega),
      free_split_eq (s₁ := 36 * m + 4 * Δ + 2 * κ + 28) (s₂ := Δ)
        (a' := eScrP + 28 + 36 * m + 4 * Δ + 2 * κ) (by omega) (by omega),
      free_split_eq (s₁ := 36 * m + 3 * Δ + 2 * κ + 28) (s₂ := Δ)
        (a' := eScrP + 28 + 36 * m + 3 * Δ + 2 * κ) (by omega) (by omega),
      free_split_eq (s₁ := 36 * m + 3 * Δ + κ + 27) (s₂ := κ + 1)
        (a' := eScrP + 27 + 36 * m + 3 * Δ + κ) (by omega) (by omega),
      free_split_eq (s₁ := 36 * m + 3 * Δ + 27) (s₂ := κ)
        (a' := eScrP + 27 + 36 * m + 3 * Δ) (by omega) (by omega),
      free_split_eq (s₁ := 36 * m + 2 * Δ + 27) (s₂ := Δ)
        (a' := eScrP + 27 + 36 * m + 2 * Δ) (by omega) (by omega),
      free_split_eq (s₁ := 36 * m + Δ + 27) (s₂ := Δ)
        (a' := eScrP + 27 + 36 * m + Δ) (by omega) (by omega),
      free_split_eq (s₁ := 36 * m + 27) (s₂ := Δ)
        (a' := eScrP + 27 + 36 * m) (by omega) (by omega),
      free_split_eq (s₁ := 35 * m + 27) (s₂ := m)
        (a' := eScrP + 27 + 35 * m) (by omega) (by omega),
      free_split_eq (s₁ := 34 * m + 27) (s₂ := m)
        (a' := eScrP + 27 + 34 * m) (by omega) (by omega),
      free_split_eq (s₁ := 33 * m + 27) (s₂ := m)
        (a' := eScrP + 27 + 33 * m) (by omega) (by omega),
      free_split_eq (s₁ := 33 * m + 19) (s₂ := 8)
        (a' := eScrP + 19 + 33 * m) (by omega) (by omega),
      free_split_eq (s₁ := 32 * m + 19) (s₂ := m)
        (a' := eScrP + 19 + 32 * m) (by omega) (by omega),
      free_split_eq (s₁ := 29 * m + 19) (s₂ := 3 * m)
        (a' := eScrP + 19 + 29 * m) (by omega) (by omega)]

/-- Combine `Assn.free vScrP (2 * n) * Assn.free eScrP (29 * m + 19) * Assn.free (eScrP + 19 + 29 * m) (3 * m)`
into `multiFanPoolFree eScrP (eScrP + 19 + 29 * m) (FanPoolCfg.ofSplit vScrP eScrP n m)`. -/
theorem multiFanPoolFree_ofSplit_eq (vScrP eScrP n m : ℕ) :
    Assn.free vScrP (2 * n) * Assn.free eScrP (29 * m + 19) *
        Assn.free (eScrP + 19 + 29 * m) (3 * m) =
      multiFanPoolFree eScrP (eScrP + 19 + 29 * m) (FanPoolCfg.ofSplit vScrP eScrP n m) := by
  unfold multiFanPoolFree
  rw [← fanPoolFree_ofSplit_eq vScrP eScrP n m]
  rfl

/-! ### `multiConstructUFansProgCfg` and 5-argument entry point `multiConstructUFansExtendProg` -/

/-- Explicit `ConstructUFansProgCfg` (`Vizing/ExtendProg/CalleeSpecs.lean`) realized by
`multiConstructUFansExtendProg`: `3 * n` reusable vertex scratch words (`vFanId`, `vFanPos`,
`seenVertex`), `45 * m' + 30` edge scratch words, cost `480200 * (m' + Δ * λ + 1)`, and
word-size headroom `n + 12 * m' + 20 < 2 ^ w`. -/
def multiConstructUFansProgCfg : ConstructUFansProgCfg where
  scratchSlope := 45
  scratchConst := 30
  vertArrays := 3
  constCuf := 480200
  hConstCuf := by omega
  wordN := 1
  wordM := 12
  wordConst := 20

/-- 5-argument `Extend-To` entry point for multigraph `Construct-U-Fans` (Lemma A.7): reads
`(n, m, κ, D)` from the `ColoringDS` header at `cH`, computes `μ = κ - Δ`, carves the
split-scratch pointers (`FanPoolCfg.ofSplit vScrP eScrP n m` + `seenVertex` in `vScrP` and all
other buffers in `eScrP`), and calls `multiConstructUFansProg`. -/
wram_def multiConstructUFansExtendProg (fConstructRaw : ℕ) (cH, uH, delta, vScrP, eScrP) {
  n := mem[cH]
  m := mem[cH + 1]
  kappa := mem[cH + 2]
  D := mem[cH + 15]
  mu := kappa - delta
  fanRec := eScrP + 17
  fanFree := eScrP + 17 + 12 * m
  leafPool := eScrP + 17 + 13 * m
  leafFree := eScrP + 17 + 21 * m
  activeFans := eScrP + 17 + 23 * m
  edgeFan := eScrP + 19 + 25 * m
  edgeFromV := eScrP + 19 + 26 * m
  edgePrevE := eScrP + 19 + 27 * m
  edgeNextE := eScrP + 19 + 28 * m
  metaBuf := eScrP + 19 + 29 * m
  snapBuf := eScrP + 19 + 32 * m
  compBuf := eScrP + 19 + 33 * m
  ueU := eScrP + 27 + 33 * m
  ueV := eScrP + 27 + 34 * m
  ueE := eScrP + 27 + 35 * m
  vBuf := eScrP + 27 + 36 * m
  eBuf := eScrP + 27 + 36 * m + delta
  pBuf := eScrP + 27 + 36 * m + 2 * delta
  cBuf := eScrP + 27 + 36 * m + 3 * delta
  seenColor := eScrP + 27 + 36 * m + 3 * delta + kappa
  qCol := eScrP + 28 + 36 * m + 3 * delta + 2 * kappa
  qPar := eScrP + 28 + 36 * m + 4 * delta + 2 * kappa
  outBuf := eScrP + 28 + 36 * m + 5 * delta + 2 * kappa
  vFanPos := vScrP + n
  seenVertex := vScrP + 2 * n
  d := fConstructRaw(cH, uH, D, eScrP, metaBuf, n, m, kappa,
    fanRec, fanFree, leafPool, leafFree,
    activeFans, vScrP, vFanPos, edgeFan, edgeFromV, edgePrevE, edgeNextE,
    mu, delta, kappa, snapBuf, compBuf, ueU, ueV, ueE,
    vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, outBuf)
  return 0
}

private theorem ceilDiv_le_of_le_mul_18 {a c : ℕ} (hle : a ≤ 18 * c) : ceilDiv a 18 ≤ c := by
  unfold ceilDiv
  have hlt : a + 18 - 1 < 18 * (c + 1) := by omega
  have hdiv : (a + 18 - 1) / 18 < c + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hlt)
  omega

/-- **Multigraph Lemma A.7 in the exact `Extend-To` callee form (`MultiConstructUFansProgMeets`)**:
given `multiConstructUFansProg` at `fConstructRaw`, `multiConstructUFansExtendProg` meets
`MultiConstructUFansProgMeets multiConstructUFansProgCfg dp isPriv w p f` for every word size `w`
and every private-address predicate `isPriv`. -/
theorem multiConstructUFansExtendProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fConstructRaw : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiConstructUFansExtendProg fConstructRaw))
    (isPriv : ℕ → Bool)
    (hRaw : OMeets (rdictOracle w dp isPriv) w p fConstructRaw
      ((multiConstructUFansSpec w).withCost fun x _ =>
        65000 * x.cCfg.m + 480000 * x.degBound * (x.G.uncolored x.χ).card)) :
    MultiConstructUFansProgMeets multiConstructUFansProgCfg dp isPriv w p f := by
  unfold MultiConstructUFansProgMeets
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, idMap, Δ, μ⟩ with hmode hκ hΔ3 hΔm hμ1 hμΔ hdeg hmult hclean hwb
  dsimp only [multiConstructUFansProgCfg, ConstructUFansProgCfg.wordBound,
    ConstructUFansProgCfg.vertScratchSize, ConstructUFansProgCfg.edgeScratchSize] at hwb ⊢
  sep_apply (show Assn.free vScrP (3 * cCfg.n) = Assn.list vScrP (List.replicate (3 * cCfg.n) 0) from rfl)
  sep_apply (show Assn.free eScrP (45 * cCfg.m + 30) =
    Assn.list eScrP (List.replicate (45 * cCfg.m + 30) 0) from rfl)
  sep_words
  have hE_eq : G.edges = Finset.range cCfg.m := by assumption
  have hm_pos : 1 ≤ cCfg.m := by assumption
  have hG_card : G.edges.card = cCfg.m := by rw [hE_eq, Finset.card_range]
  have hv_end : cCfg.n > 0 → vScrP + 3 * cCfg.n ≤ 2 ^ w := fun hn => by
    have hmem : List.replicate (3 * cCfg.n) 0 ≠ [] →
        vScrP + (List.replicate (3 * cCfg.n) 0).length ≤ 2 ^ w := by assumption
    have hne : List.replicate (3 * cCfg.n) 0 ≠ [] := by simp; omega
    have hle := hmem hne; simp at hle; exact hle
  have hv1_lt : vScrP + cCfg.n < 2 ^ w := by
    by_cases hn : cCfg.n = 0
    · rw [hn]; wr_omega
    · have := hv_end (by wr_omega); wr_omega
  have hv2_lt : vScrP + 2 * cCfg.n < 2 ^ w := by
    by_cases hn : cCfg.n = 0
    · rw [hn]; wr_omega
    · have := hv_end (by wr_omega); wr_omega
  have he_end : eScrP + (45 * cCfg.m + 30) ≤ 2 ^ w := by
    have hmem : List.replicate (45 * cCfg.m + 30) 0 ≠ [] →
        eScrP + (List.replicate (45 * cCfg.m + 30) 0).length ≤ 2 ^ w := by assumption
    have hne : List.replicate (45 * cCfg.m + 30) 0 ≠ [] := by simp
    have hle := hmem hne; simp at hle; exact hle
  sep_apply (show Assn.list vScrP (List.replicate (3 * cCfg.n) 0) =
    Assn.free vScrP (3 * cCfg.n) from rfl)
  sep_apply (show Assn.list eScrP (List.replicate (45 * cCfg.m + 30) 0) =
    Assn.free eScrP (45 * cCfg.m + 30) from rfl)
  -- Read `(n, m, κ, D)` from `ColoringDS` header
  sep_apply coloringDS_eq w cH cCfg G χ ds
  have h15_lt : 15 < 2 ^ w := by wr_omega
  sep_step; dsimp [ColoringCfg.header] at hn; subst hn
  sep_step; dsimp [ColoringCfg.header] at hm; subst hm
  sep_step; dsimp [ColoringCfg.header] at hkappa; subst hkappa
  sep_step; dsimp [ColoringCfg.header] at hD; subst hD
  sep_apply coloringDS_intro h h_1 h_2
  -- Carve split scratch into `multiFanPoolFree` + all 15 scratch buffers
  sep_apply multiConstructVertScratch_eq vScrP cCfg.n
  sep_apply multiConstructEdgeScratch_split_tail eScrP cCfg.m Δ cCfg.κ hΔm (by wr_omega)
  sep_apply multiConstructSplitScratch_eq eScrP cCfg.m Δ cCfg.κ
  sep_apply multiFanPoolFree_ofSplit_eq vScrP eScrP cCfg.n cCfg.m
  -- Step through `mu := kappa - delta` and the 25 direct pointer computations
  sep_step
  have hmu_eq : mu = μ := by wr_omega
  subst mu
  -- Discharge each pointer expression's `< 2 ^ w` bound cleanly
  have h2_lt : 2 < 2 ^ w := by wr_omega
  have h3_lt : 3 < 2 ^ w := by wr_omega
  have h4_lt : 4 < 2 ^ w := by wr_omega
  have h5_lt : 5 < 2 ^ w := by wr_omega
  have h12_lt : 12 < 2 ^ w := by wr_omega
  have h13_lt : 13 < 2 ^ w := by wr_omega
  have h17_lt : 17 < 2 ^ w := by wr_omega
  have h19_lt : 19 < 2 ^ w := by wr_omega
  have h21_lt : 21 < 2 ^ w := by wr_omega
  have h23_lt : 23 < 2 ^ w := by wr_omega
  have h25_lt : 25 < 2 ^ w := by wr_omega
  have h26_lt : 26 < 2 ^ w := by wr_omega
  have h27_lt : 27 < 2 ^ w := by wr_omega
  have h28_lt : 28 < 2 ^ w := by wr_omega
  have h29_lt : 29 < 2 ^ w := by wr_omega
  have h32_lt : 32 < 2 ^ w := by wr_omega
  have h33_lt : 33 < 2 ^ w := by wr_omega
  have h34_lt : 34 < 2 ^ w := by wr_omega
  have h35_lt : 35 < 2 ^ w := by wr_omega
  have h36_lt : 36 < 2 ^ w := by wr_omega
  have h2n_lt : 2 * cCfg.n < 2 ^ w := by wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- Call `multiConstructUFansProg`
  subst fanFree leafPool leafFree activeFans edgeFan edgeFromV edgePrevE edgeNextE
    metaBuf snapBuf compBuf ueU ueV ueE vBuf eBuf pBuf cBuf seenColor qCol qPar outBuf
    vFanPos seenVertex
  let fpCfg := FanPoolCfg.ofSplit vScrP eScrP cCfg.n cCfg.m
  let ctx : MultiConstructUFansCtx := ⟨cCfg, uCfg, fpCfg, G, Δ, μ, χ, idMap⟩
  have hfpW : FanPoolWordOk w fpCfg := ⟨hm_pos, by dsimp [fpCfg, FanPoolCfg.ofSplit]; wr_omega,
    by dsimp [fpCfg, FanPoolCfg.ofSplit]; wr_omega, h17_lt⟩
  have hPre : MultiConstructUFansPre w ctx :=
    ⟨rfl, rfl, hfpW, hmode, hmult, hμΔ, hΔm, by dsimp [ctx]; wr_omega,
      hdeg, fun v hv => by dsimp [ctx] at hv ⊢; have := hdeg v hv; wr_omega⟩
  have hclean_par : ParDictClean ds := hclean
  sep_apply (show Assn.free (eScrP + 27 + 36 * cCfg.m + 3 * Δ) cCfg.κ =
    Assn.free (eScrP + 27 + 36 * cCfg.m + 3 * Δ) (Δ + μ) by rw [hκ])
  sep_step from ctx
  have hpart' : G.IsPartialColoring cCfg.κ χ' := by assumption
  have hsep' : G.IsSeparable cCfg.κ χ' U_fans := by assumption
  have hfans' : ∀ g ∈ U_fans, ∃ f, g = UComponent.fan f := by assumption
  have huncol' : (G.uncolored χ').card ≤ (G.uncolored χ).card := by assumption
  have h716' : (G.uncolored χ).card ≤ 18 * ((G.uncolored χ).card - (G.uncolored χ').card) ∨
      (G.uncolored χ).card ≤ 18 * U_fans.card := by assumption
  have hclean' : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds_1 k = none := by
    have hpc : ParDictClean ds_1 := by assumption
    exact hpc
  sep_apply (show Assn.free (eScrP + 27 + 36 * cCfg.m + 3 * Δ) (Δ + μ) =
    Assn.free (eScrP + 27 + 36 * cCfg.m + 3 * Δ) cCfg.κ by rw [hκ])
  -- Recombine split scratch back into `Assn.free vScrP (3 * n) * Assn.free eScrP (45 * m + 30)`
  sep_apply (multiFanPoolFree_ofSplit_eq vScrP eScrP cCfg.n cCfg.m).symm
  sep_apply (multiConstructSplitScratch_eq eScrP cCfg.m Δ cCfg.κ).symm
  sep_apply (multiConstructEdgeScratch_split_tail eScrP cCfg.m Δ cCfg.κ hΔm (by wr_omega)).symm
  sep_apply (multiConstructVertScratch_eq vScrP cCfg.n).symm
  have h716_ceil : ceilDiv (G.uncolored χ).card 18 ≤ (G.uncolored χ).card - (G.uncolored χ').card ∨
      ceilDiv (G.uncolored χ).card 18 ≤ U_fans.card :=
    h716'.imp ceilDiv_le_of_le_mul_18 ceilDiv_le_of_le_mul_18
  dsimp only [ConstructUFansProgCfg.vertScratchSize, ConstructUFansProgCfg.edgeScratchSize]
  sep_step
  dsimp only [ctx]; rw [hG_card, Nat.mul_assoc]; omega

end Vizing.MultiConstructProg
