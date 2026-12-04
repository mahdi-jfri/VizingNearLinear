module

public import Vizing.Dict.DictCreateTape
public import Vizing.Dict.DictTransfer

/-!
# Program-independent exact-tape theorems for dictionary creation (`DictCreateTapePlaced`)

Transfers the creation, prime-finding, and polynomial-sampling exact-tape theorems of
`DictTape.lean` and `DictCreateTape.lean` from `dictProgram` to any enclosing program `p` and
index map `idx` placing `dictModules` (`∀ m ∈ dictModules, m.Placed p idx`), in both plain `Runs`
(`*_of_placed`) and private-memory `RunsO (Oracle.priv forbid)` (`*_of_runsO_priv`) forms:

* `samplePolyCoeff_tape_of_placed`, `samplePolyCoeff_tape_of_runsO_priv`
* `samplePolyCoeffs_tape_of_placed`, `samplePolyCoeffs_tape_of_runsO_priv`
* `testPrimeCand_tape_of_placed`, `testPrimeCand_tape_of_runsO_priv`
* `tryPrimeCand_tape_of_placed`, `tryPrimeCand_tape_of_runsO_priv`
* `findPrime_tape_of_placed`, `findPrime_tape_of_runsO_priv`
* `dictCreateBig_tape_of_placed`, `dictCreateBig_tape_of_runsO_priv`
* `dictCreate_tape_of_placed`, `dictCreate_tape_of_runsO_priv`
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing

namespace Vizing.Dict

/-- Exact-tape characterization of `samplePolyCoeff` in any program placing `dictModules`. -/
theorem samplePolyCoeff_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost pp pdst ptmp M b logp trials : ℕ}
    (hregs : st.regs = argRegs [pp, pdst, ptmp, M, b, logp, trials])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hb1 : 1 ≤ b) (hbw : b < w) (hlp : logp + 1 ≤ b * M) (hbM : b * M < 2 ^ w)
    (h2w : 2 < 2 ^ w) (htr_w : trials < 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem pp M))
    (hdisj : (pp + M ≤ pdst ∨ pdst + M ≤ pp) ∧ (pp + M ≤ ptmp ∨ ptmp + M ≤ pp) ∧
      (pdst + M ≤ ptmp ∨ ptmp + M ≤ pdst))
    (haddr : pp + M ≤ 2 ^ w ∧ pdst + M ≤ 2 ^ w ∧ ptmp + M ≤ 2 ^ w)
    (hrun : Runs w p ω (samplePolyCoeff (idx "randBits") (idx "limbsCmp") (idx "copy")) st o st' cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem pp M)
    let r := samplePolyCoeffPure ω st.pos w b logp M P trials
    o = .returned (if r.1 then 1 else 0) ∧ st'.pos = r.2.2 ∧
    (r.1 = true → Nat.ofDigits (2 ^ b) (memSlice st'.mem pdst M) = r.2.1) ∧
    (∀ a, (a < pdst ∨ pdst + M ≤ a) → (a < ptmp ∨ ptmp + M ≤ a) → st'.mem a = st.mem a) := by
  obtain ⟨D⟩ := dictDetSpecs h2w
  have hrun' := (dictModules_runs_iff hplaced (m := dictCreateMod) (by simp [dictModules])
    (name := "samplePolyCoeff") (b := fun i => samplePolyCoeff (i "randBits") (i "limbsCmp") (i "copy"))
    (by simp [dictCreateMod])).mp hrun
  exact samplePolyCoeff_tape D hregs hw hM1 hb1 hbw hlp hbM h2w htr_w hps_lim hdisj haddr hrun'

theorem samplePolyCoeff_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program}
    {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost pp pdst ptmp M b logp trials : ℕ}
    (hregs : st.regs = argRegs [pp, pdst, ptmp, M, b, logp, trials])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hb1 : 1 ≤ b) (hbw : b < w) (hlp : logp + 1 ≤ b * M) (hbM : b * M < 2 ^ w)
    (h2w : 2 < 2 ^ w) (htr_w : trials < 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem pp M))
    (hdisj : (pp + M ≤ pdst ∨ pdst + M ≤ pp) ∧ (pp + M ≤ ptmp ∨ ptmp + M ≤ pp) ∧
      (pdst + M ≤ ptmp ∨ ptmp + M ≤ pdst))
    (haddr : pp + M ≤ 2 ^ w ∧ pdst + M ≤ 2 ^ w ∧ ptmp + M ≤ 2 ^ w)
    (hrun : RunsO (Oracle.priv forbid) w p ω
      (samplePolyCoeff (idx "randBits") (idx "limbsCmp") (idx "copy")) st () o st' () cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem pp M)
    let r := samplePolyCoeffPure ω st.pos w b logp M P trials
    o = .returned (if r.1 then 1 else 0) ∧ st'.pos = r.2.2 ∧
    (r.1 = true → Nat.ofDigits (2 ^ b) (memSlice st'.mem pdst M) = r.2.1) ∧
    (∀ a, (a < pdst ∨ pdst + M ≤ a) → (a < ptmp ∨ ptmp + M ≤ a) → st'.mem a = st.mem a) :=
  samplePolyCoeff_tape_of_placed hplaced hregs hw hM1 hb1 hbw hlp hbM h2w htr_w hps_lim hdisj
    haddr (runsO_priv_to_runs hrun)

/-- Exact-tape characterization of `samplePolyCoeffs` in any program placing `dictModules`. -/
theorem samplePolyCoeffs_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost pp pcoeffs ptmp d M b logp trials : ℕ}
    (hregs : st.regs = argRegs [pp, pcoeffs, ptmp, d, M, b, logp, trials])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hb1 : 1 ≤ b) (hbw : b < w) (hlp : logp + 1 ≤ b * M) (hbM : b * M < 2 ^ w)
    (h2w : 2 < 2 ^ w) (htr_w : trials < 2 ^ w) (hd_w : d < 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem pp M))
    (hdisj : (pp + M ≤ pcoeffs ∨ pcoeffs + d * M ≤ pp) ∧
      (pp + M ≤ ptmp ∨ ptmp + M ≤ pp) ∧
      (pcoeffs + d * M ≤ ptmp ∨ ptmp + M ≤ pcoeffs))
    (haddr : pp + M ≤ 2 ^ w ∧ pcoeffs + d * M ≤ 2 ^ w ∧ ptmp + M ≤ 2 ^ w)
    (hrun : Runs w p ω (samplePolyCoeffs (idx "samplePolyCoeff")) st o st' cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem pp M)
    let r := samplePolyCoeffsPure ω st.pos w b logp M P trials d
    o = .returned (if r.1 then 1 else 0) ∧ st'.pos = r.2.2 ∧
    (r.1 = true →
      (listChunks (memSlice st'.mem pcoeffs (d * M)) d M).map (Nat.ofDigits (2 ^ b)) = r.2.1) ∧
    (∀ a, (a < pcoeffs ∨ pcoeffs + d * M ≤ a) → (a < ptmp ∨ ptmp + M ≤ a) → st'.mem a = st.mem a) := by
  obtain ⟨D⟩ := dictDetSpecs h2w
  have hrun' := (dictModules_runs_iff hplaced (m := dictCreateMod) (by simp [dictModules])
    (name := "samplePolyCoeffs") (b := fun i => samplePolyCoeffs (i "samplePolyCoeff"))
    (by simp [dictCreateMod])).mp hrun
  exact samplePolyCoeffs_tape D hregs hw hM1 hb1 hbw hlp hbM h2w htr_w hd_w hps_lim hdisj haddr hrun'

theorem samplePolyCoeffs_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program}
    {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost pp pcoeffs ptmp d M b logp trials : ℕ}
    (hregs : st.regs = argRegs [pp, pcoeffs, ptmp, d, M, b, logp, trials])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hb1 : 1 ≤ b) (hbw : b < w) (hlp : logp + 1 ≤ b * M) (hbM : b * M < 2 ^ w)
    (h2w : 2 < 2 ^ w) (htr_w : trials < 2 ^ w) (hd_w : d < 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem pp M))
    (hdisj : (pp + M ≤ pcoeffs ∨ pcoeffs + d * M ≤ pp) ∧
      (pp + M ≤ ptmp ∨ ptmp + M ≤ pp) ∧
      (pcoeffs + d * M ≤ ptmp ∨ ptmp + M ≤ pcoeffs))
    (haddr : pp + M ≤ 2 ^ w ∧ pcoeffs + d * M ≤ 2 ^ w ∧ ptmp + M ≤ 2 ^ w)
    (hrun : RunsO (Oracle.priv forbid) w p ω
      (samplePolyCoeffs (idx "samplePolyCoeff")) st () o st' () cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem pp M)
    let r := samplePolyCoeffsPure ω st.pos w b logp M P trials d
    o = .returned (if r.1 then 1 else 0) ∧ st'.pos = r.2.2 ∧
    (r.1 = true →
      (listChunks (memSlice st'.mem pcoeffs (d * M)) d M).map (Nat.ofDigits (2 ^ b)) = r.2.1) ∧
    (∀ a, (a < pcoeffs ∨ pcoeffs + d * M ≤ a) → (a < ptmp ∨ ptmp + M ≤ a) → st'.mem a = st.mem a) :=
  samplePolyCoeffs_tape_of_placed hplaced hregs hw hM1 hb1 hbw hlp hbM h2w htr_w hd_w hps_lim
    hdisj haddr (runsO_priv_to_runs hrun)

/-- Exact-tape characterization of `testPrimeCand` in any program placing `dictModules`. -/
theorem testPrimeCand_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost p0 M b logp mrRounds : ℕ}
    (hregs : st.regs = argRegs [p0, p0 + 96, p0 + 24, p0 + 48, p0 + 72, p0 + 121, M, b, logp, mrRounds])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hM24 : M ≤ 24) (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w)
    (hb2M : b * (2 * M + 1) < 2 ^ w) (hlp : logp + 1 ≤ b * M) (hmr_w : mrRounds < 2 ^ w)
    (hp0 : p0 + 421 ≤ 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem p0 M))
    (hP3 : 3 ≤ Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M))
    (hPodd : Odd (Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M)))
    (hPlo : (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M))
    (hrun : Runs w p ω (testPrimeCand (idx "computeBarrettMu")
      (idx "limbsDecompMR") (idx "randBits") (idx "mrWitnessTest")) st o st' cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M)
    let ok := testPrimeCandPure ω st.pos w b logp M P mrRounds
    o = .returned (if ok then 1 else 0) ∧ st'.pos = st.pos + mrRounds * M * w ∧
    memSlice st'.mem p0 M = memSlice st.mem p0 M ∧
    (∀ a, (a < p0 + 24 ∨ p0 + 421 ≤ a) → st'.mem a = st.mem a) := by
  obtain ⟨D⟩ := dictDetSpecs (w := w) (by omega)
  have hrun' := (dictModules_runs_iff hplaced (m := dictCreateMod) (by simp [dictModules])
    (name := "testPrimeCand") (b := fun i => testPrimeCand (i "computeBarrettMu")
      (i "limbsDecompMR") (i "randBits") (i "mrWitnessTest")) (by simp [dictCreateMod])).mp hrun
  exact testPrimeCand_tape D hregs hw hM1 hM24 hb1 h2b hb2M hlp hmr_w hp0 hps_lim hP3 hPodd hPlo hrun'

theorem testPrimeCand_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program}
    {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost p0 M b logp mrRounds : ℕ}
    (hregs : st.regs = argRegs [p0, p0 + 96, p0 + 24, p0 + 48, p0 + 72, p0 + 121, M, b, logp, mrRounds])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hM24 : M ≤ 24) (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w)
    (hb2M : b * (2 * M + 1) < 2 ^ w) (hlp : logp + 1 ≤ b * M) (hmr_w : mrRounds < 2 ^ w)
    (hp0 : p0 + 421 ≤ 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem p0 M))
    (hP3 : 3 ≤ Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M))
    (hPodd : Odd (Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M)))
    (hPlo : (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M))
    (hrun : RunsO (Oracle.priv forbid) w p ω (testPrimeCand (idx "computeBarrettMu")
      (idx "limbsDecompMR") (idx "randBits") (idx "mrWitnessTest")) st () o st' () cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem p0 M)
    let ok := testPrimeCandPure ω st.pos w b logp M P mrRounds
    o = .returned (if ok then 1 else 0) ∧ st'.pos = st.pos + mrRounds * M * w ∧
    memSlice st'.mem p0 M = memSlice st.mem p0 M ∧
    (∀ a, (a < p0 + 24 ∨ p0 + 421 ≤ a) → st'.mem a = st.mem a) :=
  testPrimeCand_tape_of_placed hplaced hregs hw hM1 hM24 hb1 h2b hb2M hlp hmr_w hp0 hps_lim hP3
    hPodd hPlo (runsO_priv_to_runs hrun)

/-- Exact-tape characterization of `tryPrimeCand` in any program placing `dictModules`. -/
theorem tryPrimeCand_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost ptmp pp pmu M b logp mrRounds : ℕ}
    (hregs : st.regs = argRegs [ptmp, pp, pmu, M, b, logp, mrRounds])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hM24 : M ≤ 24) (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w)
    (hb2M : b * (2 * M + 1) < 2 ^ w) (hlp : logp + 1 ≤ b * M) (hmr_w : mrRounds < 2 ^ w)
    (hdisj : (pp + 24 ≤ pmu ∨ pmu + 25 ≤ pp) ∧ (pp + 24 ≤ ptmp ∨ ptmp + 421 ≤ pp) ∧
      (pmu + 25 ≤ ptmp ∨ ptmp + 421 ≤ pmu))
    (haddr : pp + 24 ≤ 2 ^ w ∧ pmu + 25 ≤ 2 ^ w ∧ ptmp + 421 ≤ 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem ptmp M))
    (hP3 : 3 ≤ Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M))
    (hPodd : Odd (Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M)))
    (hPlo : (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M))
    (hrun : Runs w p ω (tryPrimeCand (idx "copy") (idx "testPrimeCand")) st o st' cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M)
    let ok := testPrimeCandPure ω st.pos w b logp M P mrRounds
    o = .returned (if ok then 1 else 0) ∧ st'.pos = st.pos + mrRounds * M * w ∧
    (ok = true → memSlice st'.mem pp M = memSlice st.mem ptmp M) ∧
    (∀ a, (a < pp ∨ pp + 24 ≤ a) → (a < pmu ∨ pmu + 25 ≤ a) → (a < ptmp ∨ ptmp + 421 ≤ a) →
      st'.mem a = st.mem a) := by
  obtain ⟨D⟩ := dictDetSpecs (w := w) (by omega)
  have hrun' := (dictModules_runs_iff hplaced (m := dictCreateMod) (by simp [dictModules])
    (name := "tryPrimeCand") (b := fun i => tryPrimeCand (i "copy") (i "testPrimeCand"))
    (by simp [dictCreateMod])).mp hrun
  exact tryPrimeCand_tape D hregs hw hM1 hM24 hb1 h2b hb2M hlp hmr_w hdisj haddr hps_lim hP3
    hPodd hPlo hrun'

theorem tryPrimeCand_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program}
    {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost ptmp pp pmu M b logp mrRounds : ℕ}
    (hregs : st.regs = argRegs [ptmp, pp, pmu, M, b, logp, mrRounds])
    (hw : WordsOk w st)
    (hM1 : 1 ≤ M) (hM24 : M ≤ 24) (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w)
    (hb2M : b * (2 * M + 1) < 2 ^ w) (hlp : logp + 1 ≤ b * M) (hmr_w : mrRounds < 2 ^ w)
    (hdisj : (pp + 24 ≤ pmu ∨ pmu + 25 ≤ pp) ∧ (pp + 24 ≤ ptmp ∨ ptmp + 421 ≤ pp) ∧
      (pmu + 25 ≤ ptmp ∨ ptmp + 421 ≤ pmu))
    (haddr : pp + 24 ≤ 2 ^ w ∧ pmu + 25 ≤ 2 ^ w ∧ ptmp + 421 ≤ 2 ^ w)
    (hps_lim : Limbs b (memSlice st.mem ptmp M))
    (hP3 : 3 ≤ Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M))
    (hPodd : Odd (Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M)))
    (hPlo : (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M))
    (hrun : RunsO (Oracle.priv forbid) w p ω
      (tryPrimeCand (idx "copy") (idx "testPrimeCand")) st () o st' () cost) :
    let P := Nat.ofDigits (2 ^ b) (memSlice st.mem ptmp M)
    let ok := testPrimeCandPure ω st.pos w b logp M P mrRounds
    o = .returned (if ok then 1 else 0) ∧ st'.pos = st.pos + mrRounds * M * w ∧
    (ok = true → memSlice st'.mem pp M = memSlice st.mem ptmp M) ∧
    (∀ a, (a < pp ∨ pp + 24 ≤ a) → (a < pmu ∨ pmu + 25 ≤ a) → (a < ptmp ∨ ptmp + 421 ≤ a) →
      st'.mem a = st.mem a) :=
  tryPrimeCand_tape_of_placed hplaced hregs hw hM1 hM24 hb1 h2b hb2M hlp hmr_w hdisj haddr
    hps_lim hP3 hPodd hPlo (runsO_priv_to_runs hrun)

/-- Exact-tape characterization of `findPrime` in any program placing `dictModules`. -/
theorem findPrime_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost pp pmu ptmp b q cands mrRounds : ℕ}
    (hregs : st.regs = argRegs [pp, pmu, ptmp, b, q, cands, mrRounds])
    (hw : WordsOk w st)
    (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w) (hq2 : 2 ≤ q) (hq24 : q + 3 < 24 * b)
    (h49b : 49 * b < 2 ^ w) (hcands_w : cands < 2 ^ w) (hmr_w : mrRounds < 2 ^ w)
    (hdisj : (pp + 24 ≤ pmu ∨ pmu + 25 ≤ pp) ∧ (pp + 24 ≤ ptmp ∨ ptmp + 421 ≤ pp) ∧
      (pmu + 25 ≤ ptmp ∨ ptmp + 421 ≤ pmu))
    (haddr : pp + 24 ≤ 2 ^ w ∧ pmu + 25 ≤ 2 ^ w ∧ ptmp + 421 ≤ 2 ^ w)
    (hrun : Runs w p ω (findPrime (idx "randBits") (idx "tryPrimeCand")) st o st' cost) :
    let r := findPrimePure ω st.pos w b q cands mrRounds
    o = .returned r.1 ∧ st'.pos = r.2.2 ∧
    (r.1 ≠ 0 → Nat.ofDigits (2 ^ b) (memSlice st'.mem pp (r.1 / b + 1)) = r.2.1 ∧
      Limbs b (memSlice st'.mem pp (r.1 / b + 1))) ∧
    (∀ a, (a < pp ∨ pp + 24 ≤ a) → (a < pmu ∨ pmu + 25 ≤ a) → (a < ptmp ∨ ptmp + 421 ≤ a) →
      st'.mem a = st.mem a) := by
  obtain ⟨D⟩ := dictDetSpecs (w := w) (by omega)
  have hrun' := (dictModules_runs_iff hplaced (m := dictCreateMod) (by simp [dictModules])
    (name := "findPrime") (b := fun i => findPrime (i "randBits") (i "tryPrimeCand"))
    (by simp [dictCreateMod])).mp hrun
  exact findPrime_tape D hregs hw hb1 h2b hq2 hq24 h49b hcands_w hmr_w hdisj haddr hrun'

theorem findPrime_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program}
    {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost pp pmu ptmp b q cands mrRounds : ℕ}
    (hregs : st.regs = argRegs [pp, pmu, ptmp, b, q, cands, mrRounds])
    (hw : WordsOk w st)
    (hb1 : 1 ≤ b) (h2b : 2 * b ≤ w) (hq2 : 2 ≤ q) (hq24 : q + 3 < 24 * b)
    (h49b : 49 * b < 2 ^ w) (hcands_w : cands < 2 ^ w) (hmr_w : mrRounds < 2 ^ w)
    (hdisj : (pp + 24 ≤ pmu ∨ pmu + 25 ≤ pp) ∧ (pp + 24 ≤ ptmp ∨ ptmp + 421 ≤ pp) ∧
      (pmu + 25 ≤ ptmp ∨ ptmp + 421 ≤ pmu))
    (haddr : pp + 24 ≤ 2 ^ w ∧ pmu + 25 ≤ 2 ^ w ∧ ptmp + 421 ≤ 2 ^ w)
    (hrun : RunsO (Oracle.priv forbid) w p ω
      (findPrime (idx "randBits") (idx "tryPrimeCand")) st () o st' () cost) :
    let r := findPrimePure ω st.pos w b q cands mrRounds
    o = .returned r.1 ∧ st'.pos = r.2.2 ∧
    (r.1 ≠ 0 → Nat.ofDigits (2 ^ b) (memSlice st'.mem pp (r.1 / b + 1)) = r.2.1 ∧
      Limbs b (memSlice st'.mem pp (r.1 / b + 1))) ∧
    (∀ a, (a < pp ∨ pp + 24 ≤ a) → (a < pmu ∨ pmu + 25 ≤ a) → (a < ptmp ∨ ptmp + 421 ≤ a) →
      st'.mem a = st.mem a) :=
  findPrime_tape_of_placed hplaced hregs hw hb1 h2b hq2 hq24 h49b hcands_w hmr_w hdisj haddr
    (runsO_priv_to_runs hrun)

/-- Exact-tape characterization of `dictCreateBig` in any program placing `dictModules`. -/
theorem dictCreateBig_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost buf k bWord : ℕ}
    (hregs : st.regs = argRegs [buf, k, bWord])
    (hw : WordsOk w st)
    (hk : K0 ≤ k) (hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hbw1 : 1 ≤ bWord) (h2bw : 2 * bWord ≤ w) (hw3bw : w ≤ 3 * bWord)
    (hbkbw : dictBk k ≤ bWord) (h6bw : 6 * bWord < 2 ^ w)
    (hzero : memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0)
    (hrun : Runs w p ω (dictCreateBig (idx "initMathParams")
      (idx "dictDrawA1A2") (idx "findPrime") (idx "samplePolyCoeffs")) st o st' cost) :
    let r := createBigPure ω st.pos w k bWord
    o = .returned 0 ∧ st'.pos = r.2.2.2.2.2.2.2 ∧
    (r.1 = true →
      st'.mem (buf + 3) = 0 ∧
      memSlice st'.mem (buf + 32) 48 = r.2.1 ∧
      memSlice st'.mem (buf + 80) 48 = r.2.2.1 ∧
      st'.mem (buf + 30) = r.2.2.2.1 ∧
      st'.mem (buf + 9) = r.2.2.2.1 / dictBk k + 1 ∧
      Nat.ofDigits (2 ^ dictBk k) (memSlice st'.mem (buf + 128) (r.2.2.2.1 / dictBk k + 1)) = r.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 177) (dictD * (r.2.2.2.1 / dictBk k + 1))) dictD
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 1809) (dictDQ * (r.2.2.2.1 / dictBk k + 1))) dictDQ
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.2.1) := by
  obtain ⟨D⟩ := dictDetSpecs (w := w) (by unfold dictMemSize at hmem_w; omega)
  have hrun' := (dictModules_runs_iff hplaced (m := dictOps1Mod) (by simp [dictModules])
    (name := "dictCreateBig") (b := fun i => dictCreateBig (i "initMathParams")
      (i "dictDrawA1A2") (i "findPrime") (i "samplePolyCoeffs")) (by simp [dictOps1Mod])).mp hrun
  exact dictCreateBig_tape D hregs hw hk hmem_w hbuf hbw1 h2bw hw3bw hbkbw h6bw hzero hrun'

/-- Exact-tape characterization of `dictCreateBig` under `RunsO (Oracle.priv forbid)` in any
program placing `dictModules` (the form needed by `DictAttemptStaysFast` / `DictProp56Hyp`). -/
theorem dictCreateBig_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program}
    {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost buf k bWord : ℕ}
    (hregs : st.regs = argRegs [buf, k, bWord])
    (hw : WordsOk w st)
    (hk : K0 ≤ k) (hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hbw1 : 1 ≤ bWord) (h2bw : 2 * bWord ≤ w) (hw3bw : w ≤ 3 * bWord)
    (hbkbw : dictBk k ≤ bWord) (h6bw : 6 * bWord < 2 ^ w)
    (hzero : memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0)
    (hrun : RunsO (Oracle.priv forbid) w p ω (dictCreateBig (idx "initMathParams")
      (idx "dictDrawA1A2") (idx "findPrime") (idx "samplePolyCoeffs")) st () o st' () cost) :
    let r := createBigPure ω st.pos w k bWord
    o = .returned 0 ∧ st'.pos = r.2.2.2.2.2.2.2 ∧
    (r.1 = true →
      st'.mem (buf + 3) = 0 ∧
      memSlice st'.mem (buf + 32) 48 = r.2.1 ∧
      memSlice st'.mem (buf + 80) 48 = r.2.2.1 ∧
      st'.mem (buf + 30) = r.2.2.2.1 ∧
      st'.mem (buf + 9) = r.2.2.2.1 / dictBk k + 1 ∧
      Nat.ofDigits (2 ^ dictBk k) (memSlice st'.mem (buf + 128) (r.2.2.2.1 / dictBk k + 1)) = r.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 177) (dictD * (r.2.2.2.1 / dictBk k + 1))) dictD
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 1809) (dictDQ * (r.2.2.2.1 / dictBk k + 1))) dictDQ
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.2.1) :=
  dictCreateBig_tape_of_placed hplaced hregs hw hk hmem_w hbuf hbw1 h2bw hw3bw hbkbw h6bw hzero
    (runsO_priv_to_runs hrun)

/-- Exact-tape characterization of `dictCreate` in big mode (`K0 ≤ k`) in any program placing
`dictModules`. -/
theorem dictCreate_tape_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost buf k bWord : ℕ}
    (hregs : st.regs = argRegs [buf, k, bWord])
    (hw : WordsOk w st)
    (hk : K0 ≤ k) (hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hbw1 : 1 ≤ bWord) (h2bw : 2 * bWord ≤ w) (hw3bw : w ≤ 3 * bWord)
    (hbkbw : dictBk k ≤ bWord) (h6bw : 6 * bWord < 2 ^ w)
    (hzero : memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0)
    (hrun : Runs w p ω (dictCreate (idx "dictCreateBig")) st o st' cost) :
    let r := createBigPure ω st.pos w k bWord
    o = .returned 0 ∧ st'.pos = r.2.2.2.2.2.2.2 ∧
    (r.1 = true →
      st'.mem (buf + 3) = 0 ∧
      memSlice st'.mem (buf + 32) 48 = r.2.1 ∧
      memSlice st'.mem (buf + 80) 48 = r.2.2.1 ∧
      st'.mem (buf + 30) = r.2.2.2.1 ∧
      st'.mem (buf + 9) = r.2.2.2.1 / dictBk k + 1 ∧
      Nat.ofDigits (2 ^ dictBk k) (memSlice st'.mem (buf + 128) (r.2.2.2.1 / dictBk k + 1)) = r.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 177) (dictD * (r.2.2.2.1 / dictBk k + 1))) dictD
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 1809) (dictDQ * (r.2.2.2.1 / dictBk k + 1))) dictDQ
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.2.1) := by
  have hcbig_proc : p.procs[idx "dictCreateBig"]? =
      some (dictCreateBig (idx "initMathParams") (idx "dictDrawA1A2")
        (idx "findPrime") (idx "samplePolyCoeffs")) :=
    (hplaced dictOps1Mod (by simp [dictModules])).get (n := "dictCreateBig")
      (b := fun i => dictCreateBig (i "initMathParams") (i "dictDrawA1A2")
        (i "findPrime") (i "samplePolyCoeffs")) (by simp [dictOps1Mod])
  have h4096_lt : 4096 < 2 ^ w := by unfold K0 at hk; unfold dictMemSize at hmem_w; omega
  have h0_lt : 0 < 2 ^ w := Nat.two_pow_pos w
  have hk_not_lt : ¬ k < 4096 := by unfold K0 at hk; omega
  unfold dictCreate at hrun
  obtain ⟨st1, _, _, hcond, hret, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hcond
  have hvc0 : vc = 0 := by
    simp only [Expr.eval, BinOp.eval, hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ,
      h4096_lt, hk_not_lt, h0_lt, ↓reduceIte, Option.some.injEq] at hvc
    exact hvc.symm
  subst hvc0
  simp only [↓reduceIte] at hbr
  obtain ⟨vs, body, o_cb, sb, _, hvs, hp_cb, hbod, _, rfl, _⟩ := runs_call_iff.mp hbr
  rw [hcbig_proc, Option.some.injEq] at hp_cb; subst hp_cb
  have hvs_eq : vs = [buf, k, bWord] := by
    simp only [evalArgs, Expr.eval, hregs, argRegs, List.getD_cons_zero, List.getD_cons_succ,
      Option.some.injEq] at hvs
    exact hvs.symm
  subst hvs_eq
  have hregs_cb : ({ st with regs := fun i => [buf, k, bWord].getD i 0 } : State).regs =
      argRegs [buf, k, bWord] := rfl
  have hw_cb : WordsOk w { st with regs := fun i => [buf, k, bWord].getD i 0 } := by
    refine ⟨fun r => ?_, hw.2⟩
    have h0 := hw.1 0; have h1 := hw.1 1; have h2 := hw.1 2
    rw [hregs] at h0 h1 h2
    rcases r with _ | _ | _ | r
    · exact h0
    · exact h1
    · exact h2
    · exact h0_lt
  have hcb := dictCreateBig_tape_of_placed hplaced hregs_cb hw_cb hk hmem_w hbuf hbw1 h2bw hw3bw
    hbkbw h6bw hzero hbod
  dsimp only at hcb
  obtain ⟨vr, hvr, ho_ret, hst_ret, _⟩ := runs_ret_iff.mp hret
  have hvr0 : vr = 0 := by simp [Expr.eval, h0_lt] at hvr; exact hvr.symm
  subst hvr0
  rw [ho_ret, hst_ret]
  dsimp only
  exact ⟨rfl, hcb.2.1, hcb.2.2⟩

/-- Exact-tape characterization of `dictCreate` in big mode (`K0 ≤ k`) under
`RunsO (Oracle.priv forbid)` in any program placing `dictModules`. -/
theorem dictCreate_tape_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program}
    {idx : String → ℕ} (hplaced : ∀ m ∈ dictModules, m.Placed p idx)
    {ω : ℕ → Bool} {st st' : State} {o : Outcome} {cost buf k bWord : ℕ}
    (hregs : st.regs = argRegs [buf, k, bWord])
    (hw : WordsOk w st)
    (hk : K0 ≤ k) (hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hbw1 : 1 ≤ bWord) (h2bw : 2 * bWord ≤ w) (hw3bw : w ≤ 3 * bWord)
    (hbkbw : dictBk k ≤ bWord) (h6bw : 6 * bWord < 2 ^ w)
    (hzero : memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0)
    (hrun : RunsO (Oracle.priv forbid) w p ω (dictCreate (idx "dictCreateBig")) st () o st' () cost) :
    let r := createBigPure ω st.pos w k bWord
    o = .returned 0 ∧ st'.pos = r.2.2.2.2.2.2.2 ∧
    (r.1 = true →
      st'.mem (buf + 3) = 0 ∧
      memSlice st'.mem (buf + 32) 48 = r.2.1 ∧
      memSlice st'.mem (buf + 80) 48 = r.2.2.1 ∧
      st'.mem (buf + 30) = r.2.2.2.1 ∧
      st'.mem (buf + 9) = r.2.2.2.1 / dictBk k + 1 ∧
      Nat.ofDigits (2 ^ dictBk k) (memSlice st'.mem (buf + 128) (r.2.2.2.1 / dictBk k + 1)) = r.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 177) (dictD * (r.2.2.2.1 / dictBk k + 1))) dictD
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 1809) (dictDQ * (r.2.2.2.1 / dictBk k + 1))) dictDQ
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.2.1) :=
  dictCreate_tape_of_placed hplaced hregs hw hk hmem_w hbuf hbw1 h2bw hw3bw hbkbw h6bw hzero
    (runsO_priv_to_runs hrun)

end Vizing.Dict
