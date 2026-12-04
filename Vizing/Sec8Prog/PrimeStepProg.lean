module

public import Vizing.Sec8Prog.PrimeClean

/-!
# Single iteration of `Prime-U-Fans` (Algorithm 7, Lines 43–58)

Defines the Section 8 scratch layout `Sec8Cfg` / `sec8Scratch` and verifies the complete
single-iteration procedures of Algorithm 7 (`Prime-U-Fans`, `color-ufans.tex:43-58`,
`Vizing/ColorUFans/PrimeStep.lean`):

* `Sec8Cfg` / `sec8Scratch`: 8-word header `[phiH, inPhi, bufU, bufV, bufW, recBuf, metaOut, colBuf]`
  plus `phiDS` (`idxSet` of capacity `m` and zeroed `inPhi[0..n-1]`), three `m`-word path buffers,
  `recBuf[8]`, `metaOut[6]`, and `colBuf[2]`.
* `primeStepCore`: given `recBuf` holding `fan` and oriented colors `(α', β') = primeColorPair α β γ δ`,
  runs capped traversal (`primeTraversePaths`), `Φ`-disjointness check (`phiCheckTouched`),
  synchronized path flips (`primeFlipPaths`), and post-flip cleanup + insertion (`primeCleanAndInsert`).
* `primeStepProg`: reads `recBuf` via `uReadComp`, computes `(α', β') = primeColorPair α β γ δ`,
  and delegates to `primeStepCore`. Matches `EdgeGraph.primeUFansStepK` verbatim in
  `≤ 5360 * cap + 7 * cDel + 4450` oracle steps.
* `primeIterStep`: reads `id := uFanGet(uH, r)` from an ordered `uCompDSList` snapshot and runs
  `primeStepProg`, used directly as the post-draw body of `OTriBinom.loop_randBelowMask_pre` in
  `PrimeUFansProg.lean`.

Departure from the paper: This file inherits the two Algorithm 7 repairs documented in
`PrimeStep.lean` and `PrimeClean.lean` (skipping `P_w` when `y_v = w`, and deleting at most `3`
empty-path conflict components). See `corrections/paper.md`, "`Prime-U-Fans`".
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.EdgeGraph

namespace Vizing.Sec8Prog

/-! ### Section 8 scratch layout (`Sec8Cfg` and `sec8Scratch`) -/

/-- Configuration of the Section 8 scratch memory owned by `Color-U-Fans`. -/
structure Sec8Cfg where
  phiH : ℕ
  inPhi : ℕ
  bufU : ℕ
  bufV : ℕ
  bufW : ℕ
  recBuf : ℕ
  metaOut : ℕ
  colBuf : ℕ

/-- 8-word header stored at `sH[0..7]`. -/
def Sec8Cfg.header (s : Sec8Cfg) : List ℕ :=
  [s.phiH, s.inPhi, s.bufU, s.bufV, s.bufW, s.recBuf, s.metaOut, s.colBuf]

@[simp, sep_len] theorem Sec8Cfg.header_length (s : Sec8Cfg) : s.header.length = 8 := rfl

/-- Separation-logic assertion owning the 8-word Section 8 header at `sH`, `phiDS`, the three
`m`-word alternating-path buffers, `recBuf[8]`, `metaOut[6]`, and `colBuf[2]`. -/
def sec8Scratch (w sH : ℕ) (sCfg : Sec8Cfg) (m n : ℕ)
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (Φ : Finset (UFan ℕ ℕ)) : Assn :=
  ⨆ (bU : List ℕ) (bV : List ℕ) (bW : List ℕ) (rL : List ℕ) (mL : List ℕ) (cL : List ℕ),
    ⌜bU.length = m ∧ bV.length = m ∧ bW.length = m ∧
      rL.length = 8 ∧ mL.length = 6 ∧ cL.length = 2⌝ *
    Assn.list sH sCfg.header *
    phiDS w sCfg.phiH sCfg.inPhi m n idMap Φ *
    Assn.list sCfg.bufU bU *
    Assn.list sCfg.bufV bV *
    Assn.list sCfg.bufW bW *
    Assn.list sCfg.recBuf rL *
    Assn.list sCfg.metaOut mL *
    Assn.list sCfg.colBuf cL

theorem sec8Scratch_eq (w sH : ℕ) (sCfg : Sec8Cfg) (m n : ℕ)
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (Φ : Finset (UFan ℕ ℕ)) :
    sec8Scratch w sH sCfg m n idMap Φ =
      ⨆ (bU : List ℕ) (bV : List ℕ) (bW : List ℕ) (rL : List ℕ) (mL : List ℕ) (cL : List ℕ),
        ⌜bU.length = m ∧ bV.length = m ∧ bW.length = m ∧
          rL.length = 8 ∧ mL.length = 6 ∧ cL.length = 2⌝ *
        Assn.list sH sCfg.header *
        phiDS w sCfg.phiH sCfg.inPhi m n idMap Φ *
        Assn.list sCfg.bufU bU *
        Assn.list sCfg.bufV bV *
        Assn.list sCfg.bufW bW *
        Assn.list sCfg.recBuf rL *
        Assn.list sCfg.metaOut mL *
        Assn.list sCfg.colBuf cL := rfl

theorem sec8Scratch_intro {w sH : ℕ} {sCfg : Sec8Cfg} {m n : ℕ}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {Φ : Finset (UFan ℕ ℕ)}
    {bU bV bW rL mL cL : List ℕ}
    (hbU : bU.length = m) (hbV : bV.length = m) (hbW : bW.length = m)
    (hrL : rL.length = 8) (hmL : mL.length = 6) (hcL : cL.length = 2) :
    Assn.list sH sCfg.header *
    phiDS w sCfg.phiH sCfg.inPhi m n idMap Φ *
    Assn.list sCfg.bufU bU *
    Assn.list sCfg.bufV bV *
    Assn.list sCfg.bufW bW *
    Assn.list sCfg.recBuf rL *
    Assn.list sCfg.metaOut mL *
    Assn.list sCfg.colBuf cL ≤
    sec8Scratch w sH sCfg m n idMap Φ * Assn.gc := by
  intro h c H
  refine Assn.le_mul_gc _ h c ?_
  rw [sec8Scratch_eq]
  refine (Assn.iSup_apply _ _ _).mpr ⟨bU, (Assn.iSup_apply _ _ _).mpr ⟨bV,
    (Assn.iSup_apply _ _ _).mpr ⟨bW, (Assn.iSup_apply _ _ _).mpr ⟨rL,
    (Assn.iSup_apply _ _ _).mpr ⟨mL, (Assn.iSup_apply _ _ _).mpr ⟨cL, ?_⟩⟩⟩⟩⟩⟩
  have hP : bU.length = m ∧ bV.length = m ∧ bW.length = m ∧
      rL.length = 8 ∧ mL.length = 6 ∧ cL.length = 2 := ⟨hbU, hbV, hbW, hrL, hmL, hcL⟩
  simpa only [mul_assoc] using Assn.pure_mul_apply.mpr ⟨hP, by simpa only [mul_assoc] using H⟩

instance instAffineSec8Scratch {w sH : ℕ} {sCfg : Sec8Cfg} {m n : ℕ}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {Φ : Finset (UFan ℕ ℕ)} :
    Affine (sec8Scratch w sH sCfg m n idMap Φ) := by
  unfold sec8Scratch; infer_instance

theorem zeroCredit_sec8Scratch (w sH : ℕ) (sCfg : Sec8Cfg) (m n : ℕ)
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (Φ : Finset (UFan ℕ ℕ)) :
    Assn.ZeroCredit (sec8Scratch w sH sCfg m n idMap Φ) := by
  intro h c H
  rw [sec8Scratch_eq] at H
  obtain ⟨bU, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨bV, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨bW, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨rL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨mL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨cL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  have hzc : Assn.ZeroCredit
      (⌜bU.length = m ∧ bV.length = m ∧ bW.length = m ∧
        rL.length = 8 ∧ mL.length = 6 ∧ cL.length = 2⌝ *
      Assn.list sH sCfg.header *
      phiDS w sCfg.phiH sCfg.inPhi m n idMap Φ *
      Assn.list sCfg.bufU bU *
      Assn.list sCfg.bufV bV *
      Assn.list sCfg.bufW bW *
      Assn.list sCfg.recBuf rL *
      Assn.list sCfg.metaOut mL *
      Assn.list sCfg.colBuf cL) :=
    Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
                  (zeroCredit_phiDS _ _ _ _ _ _ _))
                (Assn.zeroCredit_list _ _))
              (Assn.zeroCredit_list _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)
  exact hzc h c H

theorem sec8Scratch_of_idMap_agree {w sH : ℕ} {sCfg : Sec8Cfg} {m n : ℕ}
    {idMap idMap' : ℕ → Option (UComponent ℕ ℕ)} {Φ : Finset (UFan ℕ ℕ)}
    (hagree : ∀ id f, f ∈ Φ → idMap id = some (.fan f) → idMap' id = some (.fan f)) :
    sec8Scratch w sH sCfg m n idMap Φ ≤ sec8Scratch w sH sCfg m n idMap' Φ := by
  intro h c H
  rw [sec8Scratch_eq] at H ⊢
  obtain ⟨bU, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨bV, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨bW, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨rL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨mL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨cL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  refine (Assn.iSup_apply _ _ _).mpr ⟨bU, (Assn.iSup_apply _ _ _).mpr ⟨bV,
    (Assn.iSup_apply _ _ _).mpr ⟨bW, (Assn.iSup_apply _ _ _).mpr ⟨rL,
    (Assn.iSup_apply _ _ _).mpr ⟨mL, (Assn.iSup_apply _ _ _).mpr ⟨cL, ?_⟩⟩⟩⟩⟩⟩
  have hle := phiDS_of_idMap_agree (w := w) (phiH := sCfg.phiH) (inPhi := sCfg.inPhi)
    (m := m) (n := n) hagree
  exact (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hle) le_rfl)
            le_rfl)
          le_rfl)
        le_rfl)
      le_rfl)
    le_rfl) h c H

private theorem ufan_verts_lt {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {uL vL degL activeL : List ℕ} {actLen : ℕ}
    (hG : ColoringGraphInv cfg G uL vL degL activeL actLen)
    {κ : ℕ} {χ : ℕ → Option ℕ} {fan : UFan ℕ ℕ} (hf : G.IsUFan κ χ fan) :
    fan.center < cfg.n ∧ fan.leaf₁ < cfg.n ∧ fan.leaf₂ < cfg.n := by
  obtain ⟨_, _, _, _, he1G, hend1, _, he2G, hend2, _, _, _, _⟩ := hf
  have he1 : fan.edge₁ < cfg.m := by rw [hG.edges_eq, Finset.mem_range] at he1G; exact he1G
  have he2 : fan.edge₂ < cfg.m := by rw [hG.edges_eq, Finset.mem_range] at he2G; exact he2G
  obtain ⟨hu1, hv1, hs1⟩ := hG.ends_eq fan.edge₁ he1
  obtain ⟨hu2, hv2, hs2⟩ := hG.ends_eq fan.edge₂ he2
  rw [hend1] at hs1
  rw [hend2] at hs2
  have h1 : (fan.center = uL.getD fan.edge₁ 0 ∧ fan.leaf₁ = vL.getD fan.edge₁ 0) ∨
      (fan.center = vL.getD fan.edge₁ 0 ∧ fan.leaf₁ = uL.getD fan.edge₁ 0) :=
    Sym2.eq_iff.mp hs1
  have h2 : (fan.center = uL.getD fan.edge₂ 0 ∧ fan.leaf₂ = vL.getD fan.edge₂ 0) ∨
      (fan.center = vL.getD fan.edge₂ 0 ∧ fan.leaf₂ = uL.getD fan.edge₂ 0) :=
    Sym2.eq_iff.mp hs2
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨_, h2b⟩ | ⟨_, h2b⟩ <;>
    exact ⟨by rwa [h1a], by rwa [h1b], by rwa [h2b]⟩

/-! ### `primeStepCore`: traverse, check `Φ`, flip, clean & insert -/

/-- Core of one `Prime-U-Fans` iteration after `recBuf` holds `fan` and `(α', β')` has been
oriented via `primeColorPair`: traverses `Pu, Pv, Pw` capped at `cap`, checks `S ∪ {u, v, w}`
against `Φ`, flips paths, deletes damaged/conflicting u-fans, and inserts `f'` into `U` and `Φ`. -/
wram_def primeStepCore (fTravPaths fPhiChk fFlipPaths fCleanIns : ℕ)
    (cH, uH, sH, id, cap, α', β') {
  phiH := mem[sH]
  inPhi := mem[sH + 1]
  bufU := mem[sH + 2]
  bufV := mem[sH + 3]
  bufW := mem[sH + 4]
  recBuf := mem[sH + 5]
  metaOut := mem[sH + 6]
  m := mem[cH + 1]
  ok := fTravPaths(cH, m, cap, recBuf, α', β', bufU, bufV, bufW, metaOut)
  if ok == 0 {
    return 0
  }
  u := mem[recBuf + 1]
  v := mem[recBuf + 2]
  wv := mem[recBuf + 3]
  yu := mem[metaOut + 1]
  yv := mem[metaOut + 3]
  yw := mem[metaOut + 5]
  disj := fPhiChk(inPhi, u, v, wv, yu, yv, yw)
  if disj == 0 {
    return 0
  }
  d := fFlipPaths(cH, uH, recBuf, α', β', bufU, bufV, bufW, metaOut)
  d := fCleanIns(cH, uH, phiH, inPhi, id, recBuf, metaOut, α', β')
  return 1
}

/-- Specification of `primeStepCore`: matches `EdgeGraph.primeUFansStepK` verbatim when
`cap = G.primeCostCap lam`. -/
def primeStepCoreSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × Sec8Cfg × EdgeGraph ℕ ℕ × PrimeState ℕ ℕ ×
      (ℕ → Option (UComponent ℕ ℕ)) × UFan ℕ ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, sCfg, G, st, idMap, fan, lam, α, β) args ds =>
    let ab := primeColorPair α β fan.alpha fan.beta
    ⨆ (cH : ℕ) (uH : ℕ) (sH : ℕ) (id : ℕ) (bU : List ℕ) (bV : List ℕ) (bW : List ℕ)
      (mL : List ℕ) (cL : List ℕ),
      ⌜args = [cH, uH, sH, id, G.primeCostCap lam, ab.1, ab.2] ∧
        G.PrimeInvK cCfg.κ α β st ∧
        fan ∈ st.ufans ∧
        id < cCfg.m ∧ idMap id = some (.fan fan) ∧
        bU.length = cCfg.m ∧ bV.length = cCfg.m ∧ bW.length = cCfg.m ∧
        mL.length = 6 ∧ cL.length = 2 ∧ 2 < 2 ^ w⌝ *
      coloringDS w cH cCfg G st.coloring ds *
      uCompDS w uH cCfg uCfg G st.coloring (st.ufans.image UComponent.fan) idMap ds *
      Assn.list sH sCfg.header *
      phiDS w sCfg.phiH sCfg.inPhi cCfg.m cCfg.n idMap st.primed *
      Assn.list sCfg.bufU bU *
      Assn.list sCfg.bufV bV *
      Assn.list sCfg.bufW bW *
      Assn.list sCfg.recBuf (compRecord (some (.fan fan))) *
      Assn.list sCfg.metaOut mL *
      Assn.list sCfg.colBuf cL
  post := fun (cCfg, uCfg, sCfg, G, st, idMap, fan, lam, α, β) args ds ok ds' =>
    let ab := primeColorPair α β fan.alpha fan.beta
    let res := G.primeUFansStepK cCfg.κ lam α β st fan
    ⨆ (cH : ℕ) (uH : ℕ) (sH : ℕ) (id : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, sH, id, G.primeCostCap lam, ab.1, ab.2] ∧
        ok = (if res.2.1 then 1 else 0) ∧
        (res.2.1 = false → idMap' = idMap ∧ ds' = ds) ∧
        DictPreservesTagGe2 ds ds'⌝ *
      coloringDS w cH cCfg G res.1.coloring ds' *
      uCompDS w uH cCfg uCfg G res.1.coloring (res.1.ufans.image UComponent.fan) idMap' ds' *
      sec8Scratch w sH sCfg cCfg.m cCfg.n idMap' res.1.primed

theorem primeStepCore_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fTravPaths fPhiChk fFlipPaths fCleanIns cDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (primeStepCore fTravPaths fPhiChk fFlipPaths fCleanIns))
    (isPriv : ℕ → Bool)
    (hTrav : OMeets (rdictOracle w dp isPriv) w p fTravPaths
      ((primeTraversePathsSpec w).withCost fun (_, _, _, _, _, _, cap, _, _, _, _) _ =>
        160 * cap + 1350))
    (hPhiChk : OMeets (rdictOracle w dp isPriv) w p fPhiChk
      (((phiCheckTouchedSpec w).withCost fun _ _ => 80).toOSpec DictState))
    (hFlip : OMeets (rdictOracle w dp isPriv) w p fFlipPaths
      ((primeFlipPathsSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, fan, α, β, _, _, _) := x
        5200 * G.primeUFanCost cCfg.κ χ α β fan + 750))
    (hClean : OMeets (rdictOracle w dp isPriv) w p fCleanIns
      ((primeCleanAndInsertSpec w).withCost fun _ _ => 7 * cDel + 1900)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((primeStepCoreSpec w).withCost fun (_, _, _, G, _, _, _, lam, _, _) _ =>
        5360 * G.primeCostCap lam + 7 * cDel + 4350) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, sCfg, G, st, idMap, fan, lam, α, β⟩ with
    hinv hfU hid hmap hbU hbV hbW hmL hcL hw2
  sep_words
  have ⟨hα, hβ, hαβ, hχ, hsep, hprimed, hcnt⟩ := hinv
  have hf_valid : G.IsUFan cCfg.κ st.coloring fan := hsep.1 (.fan fan) (Finset.mem_image_of_mem _ hfU)
  -- Extract vertex bounds `fan.center, fan.leaf₁, fan.leaf₂ < cCfg.n` and `mem[cH + 1] = cCfg.m`
  sep_apply coloringDS_eq w cH cCfg G st.coloring ds
  have hGinv : ColoringGraphInv cCfg G uL vL degL activeL actLen := by assumption
  have hSinv : ColoringStateInv cCfg G st.coloring phiL ds := by assumption
  have hWcol : ColoringWordOk w cCfg := by assumption
  obtain ⟨hu_lt, hv_lt, hw_lt⟩ := ufan_verts_lt hGinv hf_valid
  -- Read `sH[0..6]` and `cH[1]`
  have hsh0 : ∀ h, sCfg.header[0]'h = sCfg.phiH := fun _ => rfl
  have hsh1 : ∀ h, sCfg.header[1]'h = sCfg.inPhi := fun _ => rfl
  have hsh2 : ∀ h, sCfg.header[2]'h = sCfg.bufU := fun _ => rfl
  have hsh3 : ∀ h, sCfg.header[3]'h = sCfg.bufV := fun _ => rfl
  have hsh4 : ∀ h, sCfg.header[4]'h = sCfg.bufW := fun _ => rfl
  have hsh5 : ∀ h, sCfg.header[5]'h = sCfg.recBuf := fun _ => rfl
  have hsh6 : ∀ h, sCfg.header[6]'h = sCfg.metaOut := fun _ => rfl
  have hch1 : ∀ h, (cCfg.header actLen)[1]'h = cCfg.m := fun _ => rfl
  sep_step; simp only [hsh0] at hphiH ⊢; subst hphiH
  sep_step; simp only [hsh1] at hinPhi ⊢; subst hinPhi
  sep_step; simp only [hsh2] at hbufU ⊢; subst hbufU
  sep_step; simp only [hsh3] at hbufV ⊢; subst hbufV
  sep_step; simp only [hsh4] at hbufW ⊢; subst hbufW
  sep_step; simp only [hsh5] at hrecBuf ⊢; subst hrecBuf
  sep_step; simp only [hsh6] at hmetaOut ⊢; subst hmetaOut
  sep_step; simp only [hch1] at hm ⊢; subst hm
  sep_apply coloringDS_intro hGinv hSinv hWcol
  -- Traverse `Pu, Pv, Pw` capped at `cap = G.primeCostCap lam`
  set cap := G.primeCostCap lam
  sep_step from (cCfg, G, st.coloring, fan, α, β, cap, bU, bV, bW, mL) with
    hbU' hbV' hbW' hmL' hok_bin hok_iff hok_det
  have hrec1 : ∀ h, (compRecord (some (.fan fan)))[1]'h = fan.center := fun _ => rfl
  have hrec2 : ∀ h, (compRecord (some (.fan fan)))[2]'h = fan.leaf₁ := fun _ => rfl
  have hrec3 : ∀ h, (compRecord (some (.fan fan)))[3]'h = fan.leaf₂ := fun _ => rfl
  sep_step
  · -- `ok = 0`: cost exceeded `cap`, return 0
    have hgt : ¬ G.primeUFanCost cCfg.κ st.coloring α β fan ≤ cap := by
      intro hle; have := hok_iff.mpr hle; omega
    have hstep_fail : G.primeUFansStepK cCfg.κ lam α β st fan = (st, false, cap + 5) := by
      classical
      unfold primeUFansStepK
      simp only [cap, hgt, ↓reduceIte]
    sep_apply sec8Scratch_intro (idMap := idMap) (Φ := st.primed)
      (hbU' ▸ hbU) (hbV' ▸ hbV) (hbW' ▸ hbW) (by simp [compRecord]) hmL' hcL
    simp only [hstep_fail]
    sep_run
  · -- `ok ≠ 0`: so `ok = 1` and `cost ≤ cap`
    have hok1 : ok = 1 := by omega
    have hcost_le : G.primeUFanCost cCfg.κ st.coloring α β fan ≤ cap := hok_iff.mp hok1
    obtain ⟨hPu_take, hPv_take, hPw_take, hmL_eq, hyu_lt, hyv_lt, hyw_lt⟩ := hok_det hok1
    subst hmL_eq
    sep_step
    sep_step; simp only [hrec1] at hu ⊢; subst hu
    sep_step; simp only [hrec2] at hv ⊢; subst hv
    sep_step; simp only [hrec3] at hwv ⊢; subst hwv
    sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hyu ⊢; subst hyu
    sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hyv ⊢; subst hyv
    sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hyw ⊢; subst hyw
    sep_step from (sCfg.phiH, cCfg.m, cCfg.n, idMap, st.primed,
      fan.center, fan.leaf₁, fan.leaf₂,
      G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨0, by omega⟩,
      G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨1, by omega⟩,
      G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨2, by omega⟩) with hdisj_iff hdisj_bin
    have htouch_eq : ({fan.center, fan.leaf₁, fan.leaf₂,
        G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨0, by omega⟩,
        G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨1, by omega⟩,
        G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨2, by omega⟩} : Finset ℕ) =
        G.primeTouchedVertices cCfg.κ st.coloring α β fan := rfl
    rw [htouch_eq] at hdisj_iff
    sep_step
    · -- `disj = 0`: touched vertex in `Φ`, return 0
      have hndisj : ¬ Disjoint (G.primeTouchedVertices cCfg.κ st.coloring α β fan) (ufanVertices st.primed) := by
        intro hd; have := hdisj_iff.mpr hd; omega
      have hstep_fail : G.primeUFansStepK cCfg.κ lam α β st fan =
          (st, false, G.primeUFanCost cCfg.κ st.coloring α β fan + 11) := by
        classical
        unfold primeUFansStepK
        simp only [cap, hcost_le, hndisj, ↓reduceIte]
      sep_apply sec8Scratch_intro (idMap := idMap) (Φ := st.primed)
        (hbU' ▸ hbU) (hbV' ▸ hbV) (hbW' ▸ hbW) (by simp [compRecord]) (by simp) hcL
      simp only [hstep_fail]
      sep_run
    · -- `disj ≠ 0`: so `disj = 1`, `Disjoint touched (ufanVertices Φ)` -> flip & clean/insert!
      have hdisj1 : disj = 1 := by omega
      have hdisj : Disjoint (G.primeTouchedVertices cCfg.κ st.coloring α β fan) (ufanVertices st.primed) :=
        hdisj_iff.mp hdisj1
      -- Flip `Pu`, `Pv`, and (if `yv ≠ w`) `Pw`
      have hlenU_le : (G.primeSlotPath cCfg.κ st.coloring α β fan ⟨0, by omega⟩).length ≤ bU'.length := by
        have := congrArg List.length hPu_take; rw [List.length_take] at this; omega
      have hlenV_le : (G.primeSlotPath cCfg.κ st.coloring α β fan ⟨1, by omega⟩).length ≤ bV'.length := by
        have := congrArg List.length hPv_take; rw [List.length_take] at this; omega
      have hlenW_le : (G.primeSlotPath cCfg.κ st.coloring α β fan ⟨2, by omega⟩).length ≤ bW'.length := by
        have := congrArg List.length hPw_take; rw [List.length_take] at this; omega
      sep_step
      sep_step from (cCfg, uCfg, G, st.coloring, st.ufans.image UComponent.fan, idMap, fan,
        α, β, bU', bV', bW') with hpres_flip
      -- Clean & insert `f'`
      sep_step from (cCfg, uCfg, G, st, idMap, fan, α, β) with hpres_clean
      -- Reassemble `sec8Scratch`
      sep_apply sec8Scratch_intro (idMap := idMap') (Φ := insert
        ⟨fan.center, fan.leaf₁, fan.leaf₂, fan.edge₁, fan.edge₂,
          (primeColorPair α β fan.alpha fan.beta).1,
          (primeColorPair α β fan.alpha fan.beta).2⟩ st.primed)
        (hbU' ▸ hbU) (hbV' ▸ hbV) (hbW' ▸ hbW) (by simp [compRecord]) (by simp) hcL
      -- Match with `G.primeUFansStepK cCfg.κ lam α β st fan`
      have hstep_ok : (G.primeUFansStepK cCfg.κ lam α β st fan).2.1 = true :=
        (primeUFansStepK_snd_eq_true_iff G cCfg.κ lam α β st fan).mpr ⟨hcost_le, hdisj⟩
      have hstep_st : (G.primeUFansStepK cCfg.κ lam α β st fan).1 =
          let ab := primeColorPair α β fan.alpha fan.beta
          let Pu := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨0, by omega⟩
          let Pv := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨1, by omega⟩
          let Pw := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨2, by omega⟩
          let yv := G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨1, by omega⟩
          let χ₁ := flipPath st.coloring ab.1 fan.alpha Pu
          let χ₂ := flipPath χ₁ ab.2 fan.beta Pv
          let χ' := if yv = fan.leaf₂ then χ₂ else flipPath χ₂ ab.2 fan.beta Pw
          let f' : UFan ℕ ℕ := ⟨fan.center, fan.leaf₁, fan.leaf₂, fan.edge₁, fan.edge₂, ab.1, ab.2⟩
          let Uclean := st.ufans.filter fun g =>
            g ≠ fan ∧ G.IsUFan cCfg.κ χ' g ∧
            g.colorAt fan.center ≠ some ab.1 ∧
            g.colorAt fan.leaf₁ ≠ some ab.2 ∧
            g.colorAt fan.leaf₂ ≠ some ab.2
          ⟨χ', insert f' Uclean, insert f' st.primed⟩ := by
        classical
        unfold primeUFansStepK
        simp only [cap, hcost_le, hdisj, ↓reduceIte]
      simp only [hstep_st, hstep_ok]
      sep_run
      · exact (DictPreservesTagGe2.of_nonPhi hpres_flip).trans
          (DictPreservesTagGe2.of_nonPsi hpres_clean)
      · intro h; cases h

/-! ### `primeStepProg`: read component, orient `(α', β')`, delegate to `primeStepCore` -/

/-- One full iteration of `Prime-U-Fans` (Algorithm 7, Lines 43–58) for a sampled u-fan at slot
`id`. Reads `fan` into `recBuf`, computes `(α', β') = primeColorPair α β γ δ`, and delegates to
`primeStepCore`. Returns `1` on success and `0` on failure.

Departure from the paper: Implements the two Algorithm 7 (`color-ufans.tex:54-56`) repairs from
`primeUFansStepK`: skips flipping `P_w` when `P_v` ends at `w` (preventing cancellation), and
deletes up to `3` existing u-fans conflicting at length-`0` paths (preserving separability of `U`).
See `corrections/paper.md`, "`Prime-U-Fans`". -/
wram_def primeStepProg (fReadComp fCore : ℕ) (cH, uH, sH, id, cap, α, β) {
  recBuf := mem[sH + 5]
  d := fReadComp(uH, id, recBuf)
  γ := mem[recBuf + 6]
  δ := mem[recBuf + 7]
  if γ == β {
    r := fCore(cH, uH, sH, id, cap, β, α)
    return r
  }
  if δ == α {
    r := fCore(cH, uH, sH, id, cap, β, α)
    return r
  }
  r := fCore(cH, uH, sH, id, cap, α, β)
  return r
}

/-- Specification of `primeStepProg`: exact match with `EdgeGraph.primeUFansStepK`. -/
def primeStepSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × Sec8Cfg × EdgeGraph ℕ ℕ × PrimeState ℕ ℕ ×
      (ℕ → Option (UComponent ℕ ℕ)) × UFan ℕ ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, sCfg, G, st, idMap, fan, lam, α, β) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (sH : ℕ) (id : ℕ),
      ⌜args = [cH, uH, sH, id, G.primeCostCap lam, α, β] ∧
        G.PrimeInvK cCfg.κ α β st ∧
        fan ∈ st.ufans ∧
        id < cCfg.m ∧ idMap id = some (.fan fan) ∧
        2 < 2 ^ w⌝ *
      coloringDS w cH cCfg G st.coloring ds *
      uCompDS w uH cCfg uCfg G st.coloring (st.ufans.image UComponent.fan) idMap ds *
      sec8Scratch w sH sCfg cCfg.m cCfg.n idMap st.primed
  post := fun (cCfg, uCfg, sCfg, G, st, idMap, fan, lam, α, β) args ds ok ds' =>
    let res := G.primeUFansStepK cCfg.κ lam α β st fan
    ⨆ (cH : ℕ) (uH : ℕ) (sH : ℕ) (id : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, sH, id, G.primeCostCap lam, α, β] ∧
        ok = (if res.2.1 then 1 else 0) ∧
        (res.2.1 = false → idMap' = idMap ∧ ds' = ds) ∧
        DictPreservesTagGe2 ds ds'⌝ *
      coloringDS w cH cCfg G res.1.coloring ds' *
      uCompDS w uH cCfg uCfg G res.1.coloring (res.1.ufans.image UComponent.fan) idMap' ds' *
      sec8Scratch w sH sCfg cCfg.m cCfg.n idMap' res.1.primed

/-- Verification of `primeStepProg` matching `EdgeGraph.primeUFansStepK` under `rdictOracle` in
`O(cap)` steps.

Departure from the paper: Verifies the two Algorithm 7 (`color-ufans.tex:54-56`) repairs from
`primeUFansStepK`: skipping `P_w` when `P_v = P_w` and deleting up to `3` existing u-fans
conflicting at length-`0` paths to preserve separability of `U`. See `corrections/paper.md`,
"`Prime-U-Fans`". -/
theorem primeStepProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadComp fCore cDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (primeStepProg fReadComp fCore))
    (isPriv : ℕ → Bool)
    (hRead : OMeets (rdictOracle w dp isPriv) w p fReadComp
      (((uReadCompSpec w).withCost fun _ _ => 95).toOSpec DictState))
    (hCore : OMeets (rdictOracle w dp isPriv) w p fCore
      ((primeStepCoreSpec w).withCost fun (_, _, _, G, _, _, _, lam, _, _) _ =>
        5360 * G.primeCostCap lam + 7 * cDel + 4350)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((primeStepSpec w).withCost fun (_, _, _, G, _, _, _, lam, _, _) _ =>
        5360 * G.primeCostCap lam + 7 * cDel + 4550) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, sCfg, G, st, idMap, fan, lam, α, β⟩ with hinv hfU hid hmap hw2
  sep_words
  have hum : uCfg.m = cCfg.m := by assumption
  sep_apply sec8Scratch_eq w sH sCfg cCfg.m cCfg.n idMap st.primed
  have hbU : bU.length = cCfg.m := by assumption
  have hbV : bV.length = cCfg.m := by assumption
  have hbW : bW.length = cCfg.m := by assumption
  have hrL : rL.length = 8 := by assumption
  have hmL : mL.length = 6 := by assumption
  have hcL : cL.length = 2 := by assumption
  have hsh5 : ∀ h, sCfg.header[5]'h = sCfg.recBuf := fun _ => rfl
  sep_step; simp only [hsh5] at hrecBuf ⊢; subst hrecBuf
  sep_step from (cCfg, uCfg, G, st.coloring, st.ufans.image UComponent.fan, idMap, ds, rL)
  rw [hmap]
  have hrec6 : ∀ h, (compRecord (some (.fan fan)))[6]'h = fan.alpha := fun _ => rfl
  have hrec7 : ∀ h, (compRecord (some (.fan fan)))[7]'h = fan.beta := fun _ => rfl
  sep_step; simp only [hrec6] at hγ ⊢; subst hγ
  sep_step; simp only [hrec7] at hδ ⊢; subst hδ
  sep_step
  · -- `fan.alpha = β`: `primeColorPair α β fan.alpha fan.beta = (β, α)`
    have hab1 : (primeColorPair α β fan.alpha fan.beta).1 = β := by simp [primeColorPair, hcond]
    have hab2 : (primeColorPair α β fan.alpha fan.beta).2 = α := by simp [primeColorPair, hcond]
    sep_step
    sep_step from (cCfg, uCfg, sCfg, G, st, idMap, fan, lam, α, β)
    sep_run
  · -- `fan.alpha ≠ β`
    sep_step; sep_step
    · -- `fan.beta = α`: `primeColorPair α β fan.alpha fan.beta = (β, α)`
      have hab1 : (primeColorPair α β fan.alpha fan.beta).1 = β := by simp [primeColorPair, hcond_1]
      have hab2 : (primeColorPair α β fan.alpha fan.beta).2 = α := by simp [primeColorPair, hcond_1]
      sep_step
      sep_step from (cCfg, uCfg, sCfg, G, st, idMap, fan, lam, α, β)
      sep_run
    · -- `fan.alpha ≠ β ∧ fan.beta ≠ α`: `primeColorPair α β fan.alpha fan.beta = (α, β)`
      have hab1 : (primeColorPair α β fan.alpha fan.beta).1 = α := by simp [primeColorPair, hcond, hcond_1]
      have hab2 : (primeColorPair α β fan.alpha fan.beta).2 = β := by simp [primeColorPair, hcond, hcond_1]
      sep_step
      sep_step from (cCfg, uCfg, sCfg, G, st, idMap, fan, lam, α, β)
      sep_run

/-! ### `primeIterStep`: fetch `id` from `uCompDSList` at index `r` and run `primeStepProg` -/

/-- Fetch `id := uFanGet(uH, r)` from an ordered `activeFans` list and execute `primeStepProg`. -/
wram_def primeIterStep (fFanGet fPrimeStep : ℕ) (cH, uH, sH, r, cap, α, β) {
  id := fFanGet(uH, r)
  ok := fPrimeStep(cH, uH, sH, id, cap, α, β)
  return ok
}

/-- Specification of `primeIterStep` on an ordered `uCompDSList` snapshot `l`: returns `1` iff
the `r`-th fan in `l` succeeds in `primeUFansStepK`, restoring `uCompDS` and updating state. -/
def primeIterStepSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × Sec8Cfg × EdgeGraph ℕ ℕ × PrimeState ℕ ℕ ×
      (ℕ → Option (UComponent ℕ ℕ)) × List ℕ × UFan ℕ ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, sCfg, G, st, idMap, l, fan, lam, α, β) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (sH : ℕ) (r : ℕ),
      ⌜args = [cH, uH, sH, r, G.primeCostCap lam, α, β] ∧
        G.PrimeInvK cCfg.κ α β st ∧
        r < l.length ∧
        idMap (l.getD r 0) = some (.fan fan) ∧
        fan ∈ st.ufans ∧
        2 < 2 ^ w⌝ *
      coloringDS w cH cCfg G st.coloring ds *
      uCompDSList w uH cCfg uCfg G st.coloring (st.ufans.image UComponent.fan) idMap ds l *
      sec8Scratch w sH sCfg cCfg.m cCfg.n idMap st.primed
  post := fun (cCfg, uCfg, sCfg, G, st, idMap, _, fan, lam, α, β) args ds ok ds' =>
    let res := G.primeUFansStepK cCfg.κ lam α β st fan
    ⨆ (cH : ℕ) (uH : ℕ) (sH : ℕ) (r : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, sH, r, G.primeCostCap lam, α, β] ∧
        ok = (if res.2.1 then 1 else 0) ∧
        (res.2.1 = false → idMap' = idMap ∧ ds' = ds) ∧
        DictPreservesTagGe2 ds ds'⌝ *
      coloringDS w cH cCfg G res.1.coloring ds' *
      uCompDS w uH cCfg uCfg G res.1.coloring (res.1.ufans.image UComponent.fan) idMap' ds' *
      sec8Scratch w sH sCfg cCfg.m cCfg.n idMap' res.1.primed

theorem primeIterStep_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fFanGet fPrimeStep cDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (primeIterStep fFanGet fPrimeStep))
    (isPriv : ℕ → Bool)
    (hGet : OMeets (rdictOracle w dp isPriv) w p fFanGet
      (((uFanGetListSpec w).withCost fun _ _ => 35).toOSpec DictState))
    (hStep : OMeets (rdictOracle w dp isPriv) w p fPrimeStep
      ((primeStepSpec w).withCost fun (_, _, _, G, _, _, _, lam, _, _) _ =>
        5360 * G.primeCostCap lam + 7 * cDel + 4550)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((primeIterStepSpec w).withCost fun (_, _, _, G, _, _, _, _, lam, _, _) _ =>
        5360 * G.primeCostCap lam + 7 * cDel + 4650) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, sCfg, G, st, idMap, l, fan, lam, α, β⟩ with hinv hr hmap hfU hw2
  sep_words
  sep_step from (cCfg, uCfg, G, st.coloring, st.ufans.image UComponent.fan, idMap, ds, l) with
    _ hid_u _
  sep_words
  have hum : uCfg.m = cCfg.m := by assumption
  have hid_c : l.getD r 0 < cCfg.m := by omega
  sep_step from (cCfg, uCfg, sCfg, G, st, idMap, fan, lam, α, β)
  sep_run

end Vizing.Sec8Prog
