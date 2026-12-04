module

public import Vizing.Dict.ProgRand
public import Vizing.Dict.ProgMR
public import Vizing.Dict.ProgTable
import Mathlib.Tactic

/-!
# WordRAM randomized initialization procedures (`ProgCreate`)

Non-recursive WordRAM procedures for the randomized setup of Proposition 5.6:
1. `samplePolyCoeff`: draws `trials` independent `(logp + 1)`-bit values via `randLimbs` and stores
   the first one `< p` into `pdst` (`O(trials * (M + 1))` deterministic worst-case time).
2. `samplePolyCoeffs`: invokes `samplePolyCoeff` `d` times to populate a `d * M`-limb coefficient
   table (`O(d * trials * (M + 1))` deterministic worst-case time).
3. `testPrimeCand`: given an odd candidate `p ∈ [2^logp, 2^(logp + 1))`, computes Barrett `μ`,
   decomposes `p - 1 = 2^s * d`, and runs `mrRounds` Miller–Rabin witness tests with `(logp + 1)`-bit
   witnesses (`O((mrRounds + 1) * (b * M + 1) * (M^2 + 1))`).
4. `tryPrimeCand`: wraps `testPrimeCand` with slice management on the 421-word scratch buffer and
   copies `(p, μ)` to `(pp, pmu)` on success.
5. `findPrime`: draws up to `cands` random odd candidates in `[0, 2^(q + 3))`, checks `cand ≥ 2^q`
   via bits `q, q + 1, q + 2`, and calls `tryPrimeCand`, returning `logp ∈ {q, q + 1, q + 2}` on
   success or `0` on failure (`O(cands * (mrRounds + 1) * (b + 1) + 1)` deterministic worst-case time).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### 1. `samplePolyCoeff` and `samplePolyCoeffs` -/

/-- Sample one polynomial coefficient `< p` by running `trials` fixed rounds of `randLimbs`
(reading `logp + 1` bits into `M` limbs). Returns `1` iff some trial was `< p`, storing the first
such value at `pdst`. Runs in `O(trials * (M + 1))` deterministic time. -/
wram_def samplePolyCoeff (rl cmp cp : ℕ) (pp, pdst, ptmp, M, b, logp, trials) {
  ok := 0
  t := 0
  while t < trials {
    u := rl(ptmp, M, b, logp + 1)
    if ok == 0 {
      c := cmp(ptmp, pp, M)
      if c == 0 {
        u := cp(ptmp, pdst, M)
        ok := 1
      }
    }
    t := t + 1
  }
  return ok
}

def samplePolyCoeffSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, logp, trials, ps, dsts, tmps) args =>
    ⨆ (pp : ℕ) (pdst : ℕ) (ptmp : ℕ),
      ⌜args = [pp, pdst, ptmp, ps.length, b, logp, trials] ∧
        1 ≤ ps.length ∧ dsts.length = ps.length ∧ tmps.length = ps.length ∧
        Limbs b ps ∧ 1 ≤ b ∧ b < w ∧ logp + 1 ≤ b * ps.length ∧
        b * ps.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pp ps * Assn.list pdst dsts * Assn.list ptmp tmps
  post := fun (b, logp, trials, ps, _, _) args v =>
    ⨆ (pp : ℕ) (pdst : ℕ) (ptmp : ℕ) (dsts' : List ℕ) (tmps' : List ℕ),
      ⌜args = [pp, pdst, ptmp, ps.length, b, logp, trials] ∧
        dsts'.length = ps.length ∧ tmps'.length = ps.length ∧
        (v = 0 ∨ v = 1) ∧
        (v = 1 → Limbs b dsts' ∧ Nat.ofDigits (2 ^ b) dsts' < Nat.ofDigits (2 ^ b) ps)⌝ *
      Assn.list pp ps * Assn.list pdst dsts' * Assn.list ptmp tmps'

private theorem samplePolyCoeff_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f rl cmp cp Krl Kcmp Kcp : ℕ}
    (hp : p.procs[f]? = some (samplePolyCoeff rl cmp cp))
    (hrl : OMeets (Oracle.priv isPriv) w p rl
      (((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)).toOSpec Unit))
    (hcmp : OMeets (Oracle.priv isPriv) w p cmp
      ((limbsCmpSpec.withCost fun x _ => Kcmp * (x.2.1.length + 1)).toOSpec Unit))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((samplePolyCoeffSpec w).withCost fun x _ =>
      (Krl + Kcmp + Kcp + 80) * ((x.2.2.1 + 1) * (x.2.2.2.1.length + 1))).toOSpec Unit) := by
  sep_enter ⟨b, logp, trials, ps, dsts, tmps⟩
  set M := ps.length
  have hlp1_lt : logp + 1 < 2 ^ w := by omega
  sep_step -- ok := 0
  sep_step -- t := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ =>
    (⟨[pp, pdst, ptmp, M, b, logp, trials, st.2.1, st.1, 0, st.2.2.2.2], (),
      st.1 ≤ trials ∧ (st.2.1 = 0 ∨ st.2.1 = 1) ∧
        st.2.2.1.length = M ∧ st.2.2.2.1.length = M ∧
        (st.2.1 = 1 → Limbs b st.2.2.1 ∧ Nat.ofDigits (2 ^ b) st.2.2.1 < Nat.ofDigits (2 ^ b) ps),
      (trials - st.1) * ((Krl + Kcmp + Kcp + 60) * (M + 1)) + 10,
      [Assn.list pp ps, Assn.list pdst st.2.2.1, Assn.list ptmp st.2.2.2.1]⟩ : OSInv Unit))
    (fun st => trials - st.1) from (0, 0, dsts, tmps, 0) with ⟨t, okv, ds, ts, cv⟩
  · have ht : t < trials := by omega
    have hts_bm : logp + 1 ≤ b * ts.length := by rw [hinv_3]; exact h_6
    sep_step -- rl(ptmp, M, b, logp + 1)
    have hxs_len : xs.length = ts.length := by assumption
    sep_step -- if ok == 0
    · -- ok = 0
      sep_step -- reassociate seq
      sep_step from (b, xs, ps) -- cmp(ptmp, pp, M)
      sep_step -- if c == 0
      · -- c = 0 => xs < p
        have hlt : Nat.ofDigits (2 ^ b) xs < Nat.ofDigits (2 ^ b) ps := by
          rw [hc] at hcond_2
          by_contra hge
          unfold cmpCode at hcond_2
          simp only [hge, ↓reduceIte] at hcond_2
          split_ifs at hcond_2
        sep_step -- reassociate seq
        sep_step -- cp(ptmp, pdst, M)
        sep_run
        rw [hxs_len, hinv_3]
        clear * - h ht
        push_cast; nlinarith
      · -- c ≠ 0
        sep_run
        rw [hxs_len, hinv_3]
        clear * - h ht
        push_cast; nlinarith
    · -- ok ≠ 0 => ok = 1
      sep_run
      rw [hinv_3]
      clear * - h ht
      push_cast; nlinarith
  · have hteq : t = trials := by omega
    subst hteq
    sep_run

theorem samplePolyCoeff_meetsPriv {w : ℕ} {p : Program} {f rl cmp cp Krl Kcmp Kcp : ℕ}
    (hp : p.procs[f]? = some (samplePolyCoeff rl cmp cp))
    (hrl : MeetsPriv w p rl ((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)))
    (hcmp : MeetsPriv w p cmp (limbsCmpSpec.withCost fun x _ => Kcmp * (x.2.1.length + 1)))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1))) :
    MeetsPriv w p f ((samplePolyCoeffSpec w).withCost fun x _ =>
      (Krl + Kcmp + Kcp + 80) * ((x.2.2.1 + 1) * (x.2.2.2.1.length + 1))) :=
  fun isPriv => samplePolyCoeff_omeets isPriv hp (hrl isPriv) (hcmp isPriv) (hcp isPriv)

theorem samplePolyCoeff_meetsPrivO {w : ℕ} {p : Program} {f rl cmp cp : ℕ}
    (hp : p.procs[f]? = some (samplePolyCoeff rl cmp cp))
    (hrl : MeetsPrivO w p rl (randBitsSpec w) fun x _ => x.2.2.length + 1)
    (hcmp : MeetsPrivO w p cmp limbsCmpSpec fun x _ => x.2.1.length + 1)
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsPrivO w p f (samplePolyCoeffSpec w) fun x _ =>
      (x.2.2.1 + 1) * (x.2.2.2.1.length + 1) := by
  obtain ⟨Krl, hKrl⟩ := hrl
  obtain ⟨Kcmp, hKcmp⟩ := hcmp
  obtain ⟨Kcp, hKcp⟩ := hcp
  exact MeetsPrivO.of_meetsPriv (samplePolyCoeff_meetsPriv hp hKrl hKcmp hKcp)
    ⟨Krl + Kcmp + Kcp + 80, fun _ => le_rfl⟩

theorem samplePolyCoeff_meets {w : ℕ} {p : Program} {f rl cmp cp Krl Kcmp Kcp : ℕ}
    (hp : p.procs[f]? = some (samplePolyCoeff rl cmp cp))
    (hrl : Meets w p rl ((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)))
    (hcmp : Meets w p cmp (limbsCmpSpec.withCost fun x _ => Kcmp * (x.2.1.length + 1)))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1))) :
    Meets w p f ((samplePolyCoeffSpec w).withCost fun x _ =>
      (Krl + Kcmp + Kcp + 80) * ((x.2.2.1 + 1) * (x.2.2.2.1.length + 1))) :=
  meets_iff_omeets_none.mpr <| samplePolyCoeff_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hrl) (meets_iff_omeets_none.mp hcmp)
    (meets_iff_omeets_none.mp hcp)

theorem samplePolyCoeff_meetsO {w : ℕ} {p : Program} {f rl cmp cp : ℕ}
    (hp : p.procs[f]? = some (samplePolyCoeff rl cmp cp))
    (hrl : MeetsO w p rl (randBitsSpec w) fun x _ => x.2.2.length + 1)
    (hcmp : MeetsO w p cmp limbsCmpSpec fun x _ => x.2.1.length + 1)
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (samplePolyCoeffSpec w) fun x _ =>
      (x.2.2.1 + 1) * (x.2.2.2.1.length + 1) := by
  obtain ⟨Krl, hKrl⟩ := hrl
  obtain ⟨Kcmp, hKcmp⟩ := hcmp
  obtain ⟨Kcp, hKcp⟩ := hcp
  exact MeetsO.of_meets (samplePolyCoeff_meets hp hKrl hKcmp hKcp)
    ⟨Krl + Kcmp + Kcp + 80, fun _ => le_rfl⟩

/-- Sample `d` polynomial coefficients `< p` into `pcoeffs` (`d * M` words), calling
`samplePolyCoeff` `d` times. Returns `1` iff all `d` succeeded, else `0`. -/
wram_def samplePolyCoeffs (sc : ℕ) (pp, pcoeffs, ptmp, d, M, b, logp, trials) {
  allOk := 1
  j := 0
  while j < d {
    ok := sc(pp, pcoeffs + j * M, ptmp, M, b, logp, trials)
    if ok == 0 {
      allOk := 0
    }
    j := j + 1
  }
  return allOk
}

def samplePolyCoeffsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, logp, d, trials, ps, cbuf, tmps) args =>
    ⨆ (pp : ℕ) (pcoeffs : ℕ) (ptmp : ℕ),
      ⌜args = [pp, pcoeffs, ptmp, d, ps.length, b, logp, trials] ∧
        1 ≤ ps.length ∧ cbuf.length = d * ps.length ∧ tmps.length = ps.length ∧
        Limbs b ps ∧ 1 ≤ b ∧ b < w ∧ logp + 1 ≤ b * ps.length ∧
        b * ps.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pp ps * Assn.list pcoeffs cbuf * Assn.list ptmp tmps
  post := fun (b, logp, d, trials, ps, _, _) args v =>
    ⨆ (pp : ℕ) (pcoeffs : ℕ) (ptmp : ℕ) (cs : List (List ℕ)) (tmps' : List ℕ),
      ⌜args = [pp, pcoeffs, ptmp, d, ps.length, b, logp, trials] ∧
        cs.length = d ∧ (∀ c ∈ cs, c.length = ps.length) ∧ tmps'.length = ps.length ∧
        (v = 0 ∨ v = 1) ∧
        (v = 1 → ∀ c ∈ cs, Limbs b c ∧ Nat.ofDigits (2 ^ b) c < Nat.ofDigits (2 ^ b) ps)⌝ *
      Assn.list pp ps * Assn.list pcoeffs (coeffTable cs) * Assn.list ptmp tmps'

private lemma coeffTable_append_singleton (cs : List (List ℕ)) (c : List ℕ) :
    coeffTable (cs ++ [c]) = coeffTable cs ++ c := by
  simp [coeffTable]

private lemma samplePolyCoeffs_entry_cost (Ksc d trials M : ℕ) (hM : 1 ≤ M) :
    (0 : ℤ) ≤
      (((Ksc + 60) * ((d + 1) * ((trials + 1) * (M + 1))) : ℕ) : ℤ) - 10 -
      ((d : ℤ) * ((Ksc : ℤ) * (((trials + 1) * (M + 1) : ℕ) : ℤ) + 40) + 10) := by
  set U : ℕ := (trials + 1) * (M + 1)
  have hU : 2 ≤ U := by
    have : 1 * 2 ≤ (trials + 1) * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  set DU : ℕ := d * U
  have hd_le : (d : ℤ) ≤ (DU : ℤ) := by
    have : d * 1 ≤ d * U := Nat.mul_le_mul_left d (by omega)
    simp only [mul_one] at this; exact_mod_cast this
  have hLHS : ((Ksc : ℤ) + 60) * (((d : ℤ) + 1) * (U : ℤ)) =
      ((Ksc : ℤ) + 60) * ((DU : ℤ) + (U : ℤ)) := by
    simp only [DU, Nat.cast_mul]; ring
  have hRHS : (d : ℤ) * ((Ksc : ℤ) * (U : ℤ) + 40) = (Ksc : ℤ) * (DU : ℤ) + 40 * (d : ℤ) := by
    simp only [DU, Nat.cast_mul]; ring
  push_cast
  rw [hLHS, hRHS]
  nlinarith

private theorem samplePolyCoeffs_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f sc Ksc : ℕ}
    (hp : p.procs[f]? = some (samplePolyCoeffs sc))
    (hsc : OMeets (Oracle.priv isPriv) w p sc (((samplePolyCoeffSpec w).withCost fun x _ =>
      Ksc * ((x.2.2.1 + 1) * (x.2.2.2.1.length + 1))).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((samplePolyCoeffsSpec w).withCost fun x _ =>
      (Ksc + 60) * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1)))).toOSpec Unit) := by
  sep_enter ⟨b, logp, d, trials, ps, cbuf, tmps⟩
  set M := ps.length
  sep_step -- allOk := 1
  sep_step -- j := 0
  sep_apply dict_list_split pcoeffs (xs := cbuf) (h := 0) (Nat.zero_le _)
  sep_while (fun st : ℕ × ℕ × List (List ℕ) × List ℕ × List ℕ × ℕ =>
    (⟨[pp, pcoeffs, ptmp, d, M, b, logp, trials, st.2.1, st.1, st.2.2.2.2.2], (),
      st.1 ≤ d ∧ (st.2.1 = 0 ∨ st.2.1 = 1) ∧
        st.2.2.1.length = st.1 ∧ (∀ c ∈ st.2.2.1, c.length = M) ∧
        st.2.2.2.1.length = (d - st.1) * M ∧ st.2.2.2.2.1.length = M ∧
        (st.2.1 = 1 → ∀ c ∈ st.2.2.1, Limbs b c ∧ Nat.ofDigits (2 ^ b) c < Nat.ofDigits (2 ^ b) ps),
      (d - st.1) * (Ksc * ((trials + 1) * (M + 1)) + 40) + 10,
      [Assn.list pp ps, Assn.list pcoeffs (coeffTable st.2.2.1),
        Assn.list (pcoeffs + st.1 * M) st.2.2.2.1, Assn.list ptmp st.2.2.2.2.1]⟩ : OSInv Unit))
    (fun st => d - st.1) from (0, 1, [], cbuf, tmps, 0) with ⟨j, okv, cs, rem, ts, okc⟩
  · have hj : j < d := by omega
    sep_words
    have hrem_pos : 0 < rem.length := by rw [hinv_4]; exact Nat.mul_pos (by omega) h
    have hrem_w : pcoeffs + j * M + rem.length ≤ 2 ^ w :=
      hwords_3 (List.ne_nil_of_length_pos hrem_pos)
    have hjM_lt : j * M < 2 ^ w := by omega
    have hrem_ge : M ≤ rem.length := by
      rw [hinv_4]; exact Nat.le_mul_of_pos_left M (by omega)
    sep_apply dict_list_split (pcoeffs + j * M) (xs := rem) (h := M) hrem_ge
    sep_step -- ok := sc(...)
    have hdsts'_len : dsts'.length = ps.length := by assumption
    have hok_imp : ok = 1 → Limbs b dsts' ∧
        Nat.ofDigits (2 ^ b) dsts' < Nat.ofDigits (2 ^ b) ps := by assumption
    have hct_len : (coeffTable cs).length = j * M := by
      rw [coeffTable_length hinv_3, hinv_2]
    sep_apply dict_list_join pcoeffs (xs := coeffTable cs) (ys := dsts') (h := j * M) hct_len
    rw [← coeffTable_append_singleton]
    have haddr_next : pcoeffs + j * M + M = pcoeffs + (j + 1) * M := by
      rw [Nat.add_mul, one_mul]; omega
    rw [haddr_next]
    have hcs'_len : ∀ c ∈ cs ++ [dsts'], c.length = M := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hinv_3 c h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hdsts'_len
    have hrem'_len : (rem.drop M).length = (d - (j + 1)) * M := by
      rw [List.length_drop, hinv_4]
      have : (d - j) * M = M + (d - (j + 1)) * M := by
        rw [show d - j = 1 + (d - (j + 1)) by omega, Nat.add_mul, one_mul]
      omega
    sep_step -- if ok == 0
    · sep_run
      have hM_eq : ps.length = M := rfl
      rw [hM_eq]
      clear * - hj
      push_cast; nlinarith
    · have hok1 : ok = 1 := by omega
      have hdst_ok := hok_imp hok1
      sep_run
      · have hM_eq : ps.length = M := rfl
        rw [hM_eq]
        clear * - hj
        push_cast; nlinarith
      · intro hokv1 c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hinv_6 hokv1 c h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hdst_ok
  · have hj_eq : j = d := by omega
    subst hj_eq
    have hrem_nil : rem = [] := List.eq_nil_of_length_eq_zero (by rw [hinv_4]; simp)
    rw [hrem_nil, Assn.list_nil]
    sep_run
  · simp
  · simp

theorem samplePolyCoeffs_meetsPriv {w : ℕ} {p : Program} {f sc Ksc : ℕ}
    (hp : p.procs[f]? = some (samplePolyCoeffs sc))
    (hsc : MeetsPriv w p sc ((samplePolyCoeffSpec w).withCost fun x _ =>
      Ksc * ((x.2.2.1 + 1) * (x.2.2.2.1.length + 1)))) :
    MeetsPriv w p f ((samplePolyCoeffsSpec w).withCost fun x _ =>
      (Ksc + 60) * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1)))) :=
  fun isPriv => samplePolyCoeffs_omeets isPriv hp (hsc isPriv)

theorem samplePolyCoeffs_meetsPrivO {w : ℕ} {p : Program} {f sc : ℕ}
    (hp : p.procs[f]? = some (samplePolyCoeffs sc))
    (hsc : MeetsPrivO w p sc (samplePolyCoeffSpec w) fun x _ =>
      (x.2.2.1 + 1) * (x.2.2.2.1.length + 1)) :
    MeetsPrivO w p f (samplePolyCoeffsSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1)) := by
  obtain ⟨Ksc, hKsc⟩ := hsc
  exact MeetsPrivO.of_meetsPriv (samplePolyCoeffs_meetsPriv hp hKsc) ⟨Ksc + 60, fun _ => le_rfl⟩

theorem samplePolyCoeffs_meets {w : ℕ} {p : Program} {f sc Ksc : ℕ}
    (hp : p.procs[f]? = some (samplePolyCoeffs sc))
    (hsc : Meets w p sc ((samplePolyCoeffSpec w).withCost fun x _ =>
      Ksc * ((x.2.2.1 + 1) * (x.2.2.2.1.length + 1)))) :
    Meets w p f ((samplePolyCoeffsSpec w).withCost fun x _ =>
      (Ksc + 60) * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1)))) :=
  meets_iff_omeets_none.mpr <| samplePolyCoeffs_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hsc)

theorem samplePolyCoeffs_meetsO {w : ℕ} {p : Program} {f sc : ℕ}
    (hp : p.procs[f]? = some (samplePolyCoeffs sc))
    (hsc : MeetsO w p sc (samplePolyCoeffSpec w) fun x _ =>
      (x.2.2.1 + 1) * (x.2.2.2.1.length + 1)) :
    MeetsO w p f (samplePolyCoeffsSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1)) := by
  obtain ⟨Ksc, hKsc⟩ := hsc
  exact MeetsO.of_meets (samplePolyCoeffs_meets hp hKsc) ⟨Ksc + 60, fun _ => le_rfl⟩

/-! ### 2. `testPrimeCand`, `tryPrimeCand`, and `findPrime` -/

/-- Test one odd candidate `p ∈ [2^logp, 2^(logp + 1))` (`M` limbs at `pp`, `(2^b)^(M - 1) < p`):
computes `μ` into `pmu` (`M + 1` limbs), decomposes `p - 1 = 2^s * d`, and runs `mrRounds`
independent Miller–Rabin witness tests using `(logp + 1)`-bit witnesses. Returns `1` iff all
rounds pass, else `0`. -/
wram_def testPrimeCand (cmu decomp rl mrw : ℕ)
    (pp, pmu, pnm1, pd, pwit, ptmp, M, b, logp, mrRounds) {
  u := cmu(pp, pmu, ptmp, M, b)
  s := decomp(pp, pnm1, pd, M, b)
  ok := 1
  r := 0
  while r < mrRounds {
    u := rl(pwit, M, b, logp + 1)
    if ok {
      res := mrw(pwit, pp, pmu, pnm1, pd, ptmp, s, M, b)
      if res == 0 {
        ok := 0
      }
    }
    r := r + 1
  }
  return ok
}

def testPrimeCandSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, logp, mrRounds, ps, mus, nm1s, ds, wits, tmps) args =>
    ⨆ (pp : ℕ) (pmu : ℕ) (pnm1 : ℕ) (pd : ℕ) (pwit : ℕ) (ptmp : ℕ),
      ⌜args = [pp, pmu, pnm1, pd, pwit, ptmp, ps.length, b, logp, mrRounds] ∧
        1 ≤ ps.length ∧ mus.length = ps.length + 1 ∧ nm1s.length = ps.length ∧
        ds.length = ps.length ∧ wits.length = ps.length ∧ tmps.length = 12 * ps.length + 4 ∧
        Limbs b ps ∧ 1 ≤ b ∧ 2 * b ≤ w ∧ b * (2 * ps.length + 1) < 2 ^ w ∧
        logp + 1 ≤ b * ps.length ∧ 2 < 2 ^ w ∧
        3 ≤ Nat.ofDigits (2 ^ b) ps ∧ Odd (Nat.ofDigits (2 ^ b) ps) ∧
        (2 ^ b) ^ (ps.length - 1) < Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list pp ps * Assn.list pmu mus * Assn.list pnm1 nm1s *
      Assn.list pd ds * Assn.list pwit wits * Assn.list ptmp tmps
  post := fun (b, logp, mrRounds, ps, _, _, _, _, _) args v =>
    ⨆ (pp : ℕ) (pmu : ℕ) (pnm1 : ℕ) (pd : ℕ) (pwit : ℕ) (ptmp : ℕ)
      (mus' : List ℕ) (nm1s' : List ℕ) (ds' : List ℕ) (wits' : List ℕ) (tmps' : List ℕ),
      ⌜args = [pp, pmu, pnm1, pd, pwit, ptmp, ps.length, b, logp, mrRounds] ∧
        mus'.length = ps.length + 1 ∧ nm1s'.length = ps.length ∧ ds'.length = ps.length ∧
        wits'.length = ps.length ∧ tmps'.length = 12 * ps.length + 4 ∧
        Limbs b mus' ∧
        Nat.ofDigits (2 ^ b) mus' = (2 ^ b) ^ (2 * ps.length) / Nat.ofDigits (2 ^ b) ps ∧
        (v = 0 ∨ v = 1)⌝ *
      Assn.list pp ps * Assn.list pmu mus' * Assn.list pnm1 nm1s' *
      Assn.list pd ds' * Assn.list pwit wits' * Assn.list ptmp tmps'

private lemma testPrimeCand_entry_cost (Kcmu Kdec Krl Kmr M b mrRounds : ℕ) (hM : 1 ≤ M) :
    (0 : ℤ) ≤
      (((2 * Kcmu + Kdec + Krl + Kmr + 120) * ((mrRounds + 1) * ((b * M + 1) * (M ^ 2 + 1))) : ℕ) : ℤ) -
      ((Kcmu * (b * M * (M + 1) + M + 1) : ℕ) : ℤ) -
      ((Kdec * (b * M + M + 1) : ℕ) : ℤ) - 35 -
      ((mrRounds : ℤ) * ((Krl : ℤ) * ((M : ℤ) + 1) +
        (Kmr : ℤ) * (((b * M + 1) * (M ^ 2 + 1) : ℕ) : ℤ) + 50) + 10) := by
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  set U : ℕ := (b * M + 1) * (M ^ 2 + 1)
  have hU : 2 ≤ U := by
    have : 1 * 2 ≤ (b * M + 1) * (M ^ 2 + 1) := Nat.mul_le_mul (by omega) (by nlinarith)
    omega
  have hM1_le : M + 1 ≤ U := by
    have : 1 * (M ^ 2 + 1) ≤ (b * M + 1) * (M ^ 2 + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcmu_le : b * M * (M + 1) + M + 1 ≤ 2 * U := by
    have h1 : b * M * (M + 1) ≤ b * M * (M ^ 2 + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : b * M * (M ^ 2 + 1) ≤ U := Nat.mul_le_mul_right _ (by omega)
    omega
  have hdec_le : b * M + M + 1 ≤ U := by
    have h1 : b * M * 2 ≤ (b * M) * (M ^ 2 + 1) := Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : (b * M + 1) * (M ^ 2 + 1) = b * M * (M ^ 2 + 1) + (M ^ 2 + 1) := by ring
    omega
  set RU : ℕ := mrRounds * U
  have h1 : (Kcmu : ℤ) * ((b * M * (M + 1) + M + 1 : ℕ) : ℤ) ≤ 2 * (Kcmu : ℤ) * (U : ℤ) := by
    have : ((b * M * (M + 1) + M + 1 : ℕ) : ℤ) ≤ 2 * (U : ℤ) := by exact_mod_cast hcmu_le
    nlinarith
  have h2 : (Kdec : ℤ) * ((b * M + M + 1 : ℕ) : ℤ) ≤ (Kdec : ℤ) * (U : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hdec_le) (Nat.cast_nonneg _)
  have h3 : (mrRounds : ℤ) * ((Krl : ℤ) * ((M : ℤ) + 1) + (Kmr : ℤ) * (U : ℤ) + 50) ≤
      ((Krl : ℤ) + (Kmr : ℤ) + 50) * (RU : ℤ) := by
    have hstep : (Krl : ℤ) * ((M : ℤ) + 1) + (Kmr : ℤ) * (U : ℤ) + 50 ≤
        ((Krl : ℤ) + (Kmr : ℤ) + 50) * (U : ℤ) := by
      have : (M : ℤ) + 1 ≤ (U : ℤ) := by exact_mod_cast hM1_le
      have : (2 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg mrRounds)
    have hRU : (mrRounds : ℤ) * (((Krl : ℤ) + (Kmr : ℤ) + 50) * (U : ℤ)) =
        ((Krl : ℤ) + (Kmr : ℤ) + 50) * (RU : ℤ) := by
      simp only [RU, Nat.cast_mul]; ring
    linarith
  have hLHS : ((2 * (Kcmu : ℤ) + (Kdec : ℤ) + (Krl : ℤ) + (Kmr : ℤ) + 120) *
      (((mrRounds : ℤ) + 1) * (U : ℤ))) =
      (2 * (Kcmu : ℤ) + (Kdec : ℤ) + (Krl : ℤ) + (Kmr : ℤ) + 120) * ((RU : ℤ) + (U : ℤ)) := by
    simp only [RU, Nat.cast_mul]; ring
  have hEqU : (((b * M + 1) * (M ^ 2 + 1) : ℕ) : ℤ) = (U : ℤ) := rfl
  have hRUnn : (0 : ℤ) ≤ (RU : ℤ) := Nat.cast_nonneg _
  rw [show (((2 * Kcmu + Kdec + Krl + Kmr + 120) * ((mrRounds + 1) * U) : ℕ) : ℤ) =
    (2 * (Kcmu : ℤ) + (Kdec : ℤ) + (Krl : ℤ) + (Kmr : ℤ) + 120) * (((mrRounds : ℤ) + 1) * (U : ℤ)) by
    push_cast; rfl]
  rw [hLHS, hEqU]
  have hU_z : (2 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU
  have h1' : ((Kcmu * (b * M * (M + 1) + M + 1) : ℕ) : ℤ) ≤ 2 * (Kcmu : ℤ) * (U : ℤ) := by
    rw [Nat.cast_mul]; exact h1
  have h2' : ((Kdec * (b * M + M + 1) : ℕ) : ℤ) ≤ (Kdec : ℤ) * (U : ℤ) := by
    rw [Nat.cast_mul]; exact h2
  nlinarith

private theorem testPrimeCand_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program}
    {f cmu decomp rl mrw Kcmu Kdec Krl Kmr : ℕ}
    (hp : p.procs[f]? = some (testPrimeCand cmu decomp rl mrw))
    (hcmu : OMeets (Oracle.priv isPriv) w p cmu (((computeBarrettMuSpec w).withCost fun x _ =>
      Kcmu * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)).toOSpec Unit))
    (hdec : OMeets (Oracle.priv isPriv) w p decomp (((limbsDecompMRSpec w).withCost fun x _ =>
      Kdec * (x.1 * x.2.1.length + x.2.1.length + 1)).toOSpec Unit))
    (hrl : OMeets (Oracle.priv isPriv) w p rl
      (((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)).toOSpec Unit))
    (hmrw : OMeets (Oracle.priv isPriv) w p mrw (((mrWitnessTestSpec w).withCost fun x _ =>
      Kmr * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((testPrimeCandSpec w).withCost fun x _ =>
      (2 * Kcmu + Kdec + Krl + Kmr + 120) *
        ((x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1)))).toOSpec Unit) := by
  sep_enter ⟨b, logp, mrRounds, ps, mus, nm1s, ds, wits, tmps⟩
  set M := ps.length
  have hbM_lt : b * M < 2 ^ w := by
    have : b * M ≤ b * (2 * M + 1) := Nat.mul_le_mul_left b (by omega)
    omega
  have hlp1_lt : logp + 1 < 2 ^ w := by omega
  have hbw : b < w := by omega
  sep_words
  have htmps_w : ptmp + tmps.length ≤ 2 ^ w :=
    hwords_6 (List.ne_nil_of_length_pos (by omega))
  sep_apply dict_list_split ptmp (xs := tmps) (h := 10 * M + 5) (by omega)
  sep_step -- cmu(pp, pmu, ptmp, M, b)
  sep_apply dict_list_join ptmp (xs := tmps') (ys := tmps.drop (10 * M + 5)) (h := 10 * M + 5)
    (by omega)
  sep_step -- s := decomp(pp, pnm1, pd, M, b)
  sep_step -- ok := 1
  sep_step -- r := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × ℕ =>
    (⟨[pp, pmu, pnm1, pd, pwit, ptmp, M, b, logp, mrRounds, 0, s, st.2.1, st.1, st.2.2.2.2], (),
      st.1 ≤ mrRounds ∧ (st.2.1 = 0 ∨ st.2.1 = 1) ∧
        st.2.2.1.length = M ∧ st.2.2.2.1.length = 12 * M + 4,
      (mrRounds - st.1) * (Krl * (M + 1) + Kmr * ((b * M + 1) * (M ^ 2 + 1)) + 50) + 10,
      [Assn.list pp ps, Assn.list pmu mus', Assn.list pnm1 nm1s', Assn.list pd ds',
        Assn.list pwit st.2.2.1, Assn.list ptmp st.2.2.2.1]⟩ : OSInv Unit))
    (fun st => mrRounds - st.1) from (0, 1, wits, tmps' ++ tmps.drop (10 * M + 5), 0)
    with ⟨r, okv, ws, ts, resv⟩
  · have hr : r < mrRounds := by omega
    have hws_bm : logp + 1 ≤ b * ws.length := by rw [hinv_2]; exact h_10
    sep_step -- rl(pwit, M, b, logp + 1)
    sep_step -- if ok
    · -- ok ≠ 0
      sep_step -- reassociate seq
      sep_step -- mrw(...)
      sep_step -- if res == 0
      · sep_run
        have hM_eq : ps.length = M := rfl
        rw [hinv_2, hM_eq]
        clear * - hr
        push_cast; nlinarith
      · sep_run
        have hM_eq : ps.length = M := rfl
        rw [hinv_2, hM_eq]
        clear * - hr
        push_cast; nlinarith
    · -- ok = 0
      sep_run
      rw [hinv_2]
      clear * - hr
      have hkmr_nn : (0 : ℤ) ≤ (Kmr : ℤ) * (((b : ℤ) * (M : ℤ) + 1) * ((M : ℤ) ^ 2 + 1)) := by positivity
      push_cast; nlinarith
  · have hreq : r = mrRounds := by omega
    subst hreq
    sep_run
  · have hM_eq : ps.length = M := rfl
    rw [hM_eq]
    have hcost := testPrimeCand_entry_cost Kcmu Kdec Krl Kmr M b mrRounds h
    clear * - hcost
    push_cast at hcost ⊢; linarith

theorem testPrimeCand_meetsPriv {w : ℕ} {p : Program}
    {f cmu decomp rl mrw Kcmu Kdec Krl Kmr : ℕ}
    (hp : p.procs[f]? = some (testPrimeCand cmu decomp rl mrw))
    (hcmu : MeetsPriv w p cmu ((computeBarrettMuSpec w).withCost fun x _ =>
      Kcmu * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)))
    (hdec : MeetsPriv w p decomp ((limbsDecompMRSpec w).withCost fun x _ =>
      Kdec * (x.1 * x.2.1.length + x.2.1.length + 1)))
    (hrl : MeetsPriv w p rl ((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)))
    (hmrw : MeetsPriv w p mrw ((mrWitnessTestSpec w).withCost fun x _ =>
      Kmr * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1)))) :
    MeetsPriv w p f ((testPrimeCandSpec w).withCost fun x _ =>
      (2 * Kcmu + Kdec + Krl + Kmr + 120) *
        ((x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1)))) :=
  fun isPriv => testPrimeCand_omeets isPriv hp (hcmu isPriv) (hdec isPriv)
    (hrl isPriv) (hmrw isPriv)

theorem testPrimeCand_meetsPrivO {w : ℕ} {p : Program} {f cmu decomp rl mrw : ℕ}
    (hp : p.procs[f]? = some (testPrimeCand cmu decomp rl mrw))
    (hcmu : MeetsPrivO w p cmu (computeBarrettMuSpec w) fun x _ =>
      x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)
    (hdec : MeetsPrivO w p decomp (limbsDecompMRSpec w) fun x _ =>
      x.1 * x.2.1.length + x.2.1.length + 1)
    (hrl : MeetsPrivO w p rl (randBitsSpec w) fun x _ => x.2.2.length + 1)
    (hmrw : MeetsPrivO w p mrw (mrWitnessTestSpec w) fun x _ =>
      (x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1)) :
    MeetsPrivO w p f (testPrimeCandSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1)) := by
  obtain ⟨Kcmu, hKcmu⟩ := hcmu
  obtain ⟨Kdec, hKdec⟩ := hdec
  obtain ⟨Krl, hKrl⟩ := hrl
  obtain ⟨Kmr, hKmr⟩ := hmrw
  exact MeetsPrivO.of_meetsPriv (testPrimeCand_meetsPriv hp hKcmu hKdec hKrl hKmr)
    ⟨2 * Kcmu + Kdec + Krl + Kmr + 120, fun _ => le_rfl⟩

theorem testPrimeCand_meets {w : ℕ} {p : Program}
    {f cmu decomp rl mrw Kcmu Kdec Krl Kmr : ℕ}
    (hp : p.procs[f]? = some (testPrimeCand cmu decomp rl mrw))
    (hcmu : Meets w p cmu ((computeBarrettMuSpec w).withCost fun x _ =>
      Kcmu * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)))
    (hdec : Meets w p decomp ((limbsDecompMRSpec w).withCost fun x _ =>
      Kdec * (x.1 * x.2.1.length + x.2.1.length + 1)))
    (hrl : Meets w p rl ((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)))
    (hmrw : Meets w p mrw ((mrWitnessTestSpec w).withCost fun x _ =>
      Kmr * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1)))) :
    Meets w p f ((testPrimeCandSpec w).withCost fun x _ =>
      (2 * Kcmu + Kdec + Krl + Kmr + 120) *
        ((x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1)))) :=
  meets_iff_omeets_none.mpr <| testPrimeCand_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hcmu) (meets_iff_omeets_none.mp hdec)
    (meets_iff_omeets_none.mp hrl) (meets_iff_omeets_none.mp hmrw)

theorem testPrimeCand_meetsO {w : ℕ} {p : Program} {f cmu decomp rl mrw : ℕ}
    (hp : p.procs[f]? = some (testPrimeCand cmu decomp rl mrw))
    (hcmu : MeetsO w p cmu (computeBarrettMuSpec w) fun x _ =>
      x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)
    (hdec : MeetsO w p decomp (limbsDecompMRSpec w) fun x _ =>
      x.1 * x.2.1.length + x.2.1.length + 1)
    (hrl : MeetsO w p rl (randBitsSpec w) fun x _ => x.2.2.length + 1)
    (hmrw : MeetsO w p mrw (mrWitnessTestSpec w) fun x _ =>
      (x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1)) :
    MeetsO w p f (testPrimeCandSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1)) := by
  obtain ⟨Kcmu, hKcmu⟩ := hcmu
  obtain ⟨Kdec, hKdec⟩ := hdec
  obtain ⟨Krl, hKrl⟩ := hrl
  obtain ⟨Kmr, hKmr⟩ := hmrw
  exact MeetsO.of_meets (testPrimeCand_meets hp hKcmu hKdec hKrl hKmr)
    ⟨2 * Kcmu + Kdec + Krl + Kmr + 120, fun _ => le_rfl⟩

/-- Helper wrapper for `findPrime`: tests candidate `ptmp[0..M-1]` via `testPrimeCand`, and on
success copies `M` limbs to `pp` and `M + 1` limbs of `μ` to `pmu`, returning `1` iff it passed. -/
wram_def tryPrimeCand (cp tpc : ℕ) (ptmp, pp, pmu, M, b, logp, mrRounds) {
  ok := tpc(ptmp, ptmp + 96, ptmp + 24, ptmp + 48, ptmp + 72, ptmp + 121, M, b, logp, mrRounds)
  if ok {
    u := cp(ptmp, pp, M)
    u := cp(ptmp + 96, pmu, M + 1)
  }
  return ok
}

def tryPrimeCandSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, logp, mrRounds, M, ps, mus, tmps) args =>
    ⨆ (ptmp : ℕ) (pp : ℕ) (pmu : ℕ),
      ⌜args = [ptmp, pp, pmu, M, b, logp, mrRounds] ∧
        1 ≤ M ∧ M ≤ 24 ∧ ps.length = 24 ∧ mus.length = 25 ∧ tmps.length = 421 ∧
        Limbs b (tmps.take M) ∧ 1 ≤ b ∧ 2 * b ≤ w ∧ b * (2 * M + 1) < 2 ^ w ∧
        logp + 1 ≤ b * M ∧ 421 < 2 ^ w ∧
        3 ≤ Nat.ofDigits (2 ^ b) (tmps.take M) ∧ Odd (Nat.ofDigits (2 ^ b) (tmps.take M)) ∧
        (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (tmps.take M)⌝ *
      Assn.list ptmp tmps * Assn.list pp ps * Assn.list pmu mus
  post := fun (b, logp, mrRounds, M, _, _, tmps) args v =>
    ⨆ (ptmp : ℕ) (pp : ℕ) (pmu : ℕ) (ps' : List ℕ) (mus' : List ℕ) (tmps' : List ℕ),
      ⌜args = [ptmp, pp, pmu, M, b, logp, mrRounds] ∧
        ps'.length = 24 ∧ mus'.length = 25 ∧ tmps'.length = 421 ∧
        (v = 0 ∨ v = 1) ∧
        (v = 1 →
          ps'.take M = tmps.take M ∧
          Limbs b (mus'.take (M + 1)) ∧
          Nat.ofDigits (2 ^ b) (mus'.take (M + 1)) =
            (2 ^ b) ^ (2 * M) / Nat.ofDigits (2 ^ b) (tmps.take M))⌝ *
      Assn.list ptmp tmps' * Assn.list pp ps' * Assn.list pmu mus'

private lemma tryPrimeCand_cost (Kcp Ktpc b mrRounds M : ℕ) (hM : M ≤ 24) :
    (Ktpc : ℤ) * (((mrRounds + 1) * ((b * M + 1) * (M ^ 2 + 1)) : ℕ) : ℤ) +
      (Kcp : ℤ) * ((M : ℤ) + 1) + (Kcp : ℤ) * ((M : ℤ) + 2) + 80 ≤
    (51 * (Kcp : ℤ) + 14000 * (Ktpc : ℤ) + 80) * (((mrRounds + 1) * (b + 1) : ℕ) : ℤ) := by
  have hU_le : (b * M + 1) * (M ^ 2 + 1) ≤ 14000 * (b + 1) := by
    have h1 : b * M + 1 ≤ 24 * (b + 1) := by nlinarith
    have h2 : M ^ 2 + 1 ≤ 577 := by nlinarith
    have h3 : (b * M + 1) * (M ^ 2 + 1) ≤ 24 * (b + 1) * 577 := Nat.mul_le_mul h1 h2
    linarith
  have hT_le : (mrRounds + 1) * ((b * M + 1) * (M ^ 2 + 1)) ≤
      14000 * ((mrRounds + 1) * (b + 1)) := by
    calc _ ≤ (mrRounds + 1) * (14000 * (b + 1)) := Nat.mul_le_mul_left _ hU_le
      _ = 14000 * ((mrRounds + 1) * (b + 1)) := by ring
  set Z : ℕ := (mrRounds + 1) * (b + 1)
  have hZ : 1 ≤ Z := Nat.mul_pos (by omega) (by omega)
  have h1 : (Ktpc : ℤ) * (((mrRounds + 1) * ((b * M + 1) * (M ^ 2 + 1)) : ℕ) : ℤ) ≤
      14000 * (Ktpc : ℤ) * (Z : ℤ) := by
    have : (((mrRounds + 1) * ((b * M + 1) * (M ^ 2 + 1)) : ℕ) : ℤ) ≤ 14000 * (Z : ℤ) := by
      exact_mod_cast hT_le
    nlinarith
  have h2 : (Kcp : ℤ) * ((M : ℤ) + 1) + (Kcp : ℤ) * ((M : ℤ) + 2) ≤ 51 * (Kcp : ℤ) * (Z : ℤ) := by
    have hM_z : (M : ℤ) ≤ 24 := by exact_mod_cast hM
    have hZ_z : (1 : ℤ) ≤ (Z : ℤ) := by exact_mod_cast hZ
    nlinarith
  have hZ_z : (1 : ℤ) ≤ (Z : ℤ) := by exact_mod_cast hZ
  nlinarith

private lemma tryPrimeCand_split_tmps (ptmp M : ℕ) (tmps : List ℕ)
    (hM : M ≤ 24) (hlen : tmps.length = 421) :
    Assn.list ptmp tmps =
      Assn.list ptmp (tmps.take M) *
      Assn.list (ptmp + M) ((tmps.take 24).drop M) *
      Assn.list (ptmp + 24) (((tmps.drop 24).take 24).take M) *
      Assn.list (ptmp + 24 + M) (((tmps.drop 24).take 24).drop M) *
      Assn.list (ptmp + 48) ((((tmps.drop 24).drop 24).take 24).take M) *
      Assn.list (ptmp + 48 + M) ((((tmps.drop 24).drop 24).take 24).drop M) *
      Assn.list (ptmp + 72) (((((tmps.drop 24).drop 24).drop 24).take 24).take M) *
      Assn.list (ptmp + 72 + M) (((((tmps.drop 24).drop 24).drop 24).take 24).drop M) *
      Assn.list (ptmp + 96) ((((((tmps.drop 24).drop 24).drop 24).drop 24).take 25).take (M + 1)) *
      Assn.list (ptmp + 96 + (M + 1)) ((((((tmps.drop 24).drop 24).drop 24).drop 24).take 25).drop (M + 1)) *
      Assn.list (ptmp + 121) ((((((tmps.drop 24).drop 24).drop 24).drop 24).drop 25).take (12 * M + 4)) *
      Assn.list (ptmp + 121 + (12 * M + 4))
        ((((((tmps.drop 24).drop 24).drop 24).drop 24).drop 25).drop (12 * M + 4)) := by
  have h48 : ptmp + 24 + 24 = ptmp + 48 := by omega
  have h72 : ptmp + 24 + 24 + 24 = ptmp + 72 := by omega
  have h96 : ptmp + 24 + 24 + 24 + 24 = ptmp + 96 := by omega
  have h121 : ptmp + 24 + 24 + 24 + 24 + 25 = ptmp + 121 := by omega
  have htakeM : (tmps.take 24).take M = tmps.take M := by rw [List.take_take, Nat.min_eq_left hM]
  rw [dict_list_split ptmp (xs := tmps) (h := 24) (by omega),
    dict_list_split (ptmp + 24) (xs := tmps.drop 24) (h := 24) (by simp [hlen]),
    dict_list_split (ptmp + 24 + 24) (xs := (tmps.drop 24).drop 24) (h := 24) (by simp [hlen]),
    dict_list_split (ptmp + 24 + 24 + 24) (xs := ((tmps.drop 24).drop 24).drop 24) (h := 24) (by simp [hlen]),
    dict_list_split (ptmp + 24 + 24 + 24 + 24) (xs := (((tmps.drop 24).drop 24).drop 24).drop 24) (h := 25) (by simp [hlen]),
    h48, h72, h96, h121,
    dict_list_split ptmp (xs := tmps.take 24) (h := M) (by simp [hlen]; omega), htakeM,
    dict_list_split (ptmp + 24) (xs := (tmps.drop 24).take 24) (h := M) (by simp [hlen]; omega),
    dict_list_split (ptmp + 48) (xs := ((tmps.drop 24).drop 24).take 24) (h := M) (by simp [hlen]; omega),
    dict_list_split (ptmp + 72) (xs := (((tmps.drop 24).drop 24).drop 24).take 24) (h := M) (by simp [hlen]; omega),
    dict_list_split (ptmp + 96) (xs := ((((tmps.drop 24).drop 24).drop 24).drop 24).take 25) (h := M + 1) (by simp [hlen]; omega),
    dict_list_split (ptmp + 121) (xs := ((((tmps.drop 24).drop 24).drop 24).drop 24).drop 25) (h := 12 * M + 4) (by simp [hlen]; omega)]
  ac_rfl

private lemma tryPrimeCand_rejoin_tmps (ptmp M : ℕ)
    (p0 nm1s' ds' wits' mus' tmps' t0 t1 t2 t3 t4 t5 : List ℕ)
    (hM : M ≤ 24)
    (hp0 : p0.length = M) (hnm1 : nm1s'.length = M) (hds : ds'.length = M)
    (hwits : wits'.length = M) (hmus : mus'.length = M + 1) (htmps : tmps'.length = 12 * M + 4)
    (ht0 : t0.length = 24 - M) (ht1 : t1.length = 24 - M) (ht2 : t2.length = 24 - M)
    (ht3 : t3.length = 24 - M) (ht4 : t4.length = 25 - (M + 1)) (ht5 : t5.length = 300 - (12 * M + 4)) :
    ∃ tmpsOut : List ℕ, tmpsOut.length = 421 ∧
      Assn.list ptmp p0 * Assn.list (ptmp + M) t0 *
      Assn.list (ptmp + 24) nm1s' * Assn.list (ptmp + 24 + M) t1 *
      Assn.list (ptmp + 48) ds' * Assn.list (ptmp + 48 + M) t2 *
      Assn.list (ptmp + 72) wits' * Assn.list (ptmp + 72 + M) t3 *
      Assn.list (ptmp + 96) mus' * Assn.list (ptmp + 96 + (M + 1)) t4 *
      Assn.list (ptmp + 121) tmps' * Assn.list (ptmp + 121 + (12 * M + 4)) t5 =
      Assn.list ptmp tmpsOut := by
  set b0 := p0 ++ t0
  set b1 := nm1s' ++ t1
  set b2 := ds' ++ t2
  set b3 := wits' ++ t3
  set b4 := mus' ++ t4
  set b5 := tmps' ++ t5
  have lb0 : b0.length = 24 := by simp [b0, hp0, ht0]; omega
  have lb1 : b1.length = 24 := by simp [b1, hnm1, ht1]; omega
  have lb2 : b2.length = 24 := by simp [b2, hds, ht2]; omega
  have lb3 : b3.length = 24 := by simp [b3, hwits, ht3]; omega
  have lb4 : b4.length = 25 := by simp [b4, hmus, ht4]; omega
  have lb5 : b5.length = 300 := by simp [b5, htmps, ht5]; omega
  refine ⟨b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5, by simp [lb0, lb1, lb2, lb3, lb4, lb5], ?_⟩
  have j0 : Assn.list ptmp p0 * Assn.list (ptmp + M) t0 = Assn.list ptmp b0 := dict_list_join ptmp hp0
  have j1 : Assn.list (ptmp + 24) nm1s' * Assn.list (ptmp + 24 + M) t1 = Assn.list (ptmp + 24) b1 :=
    dict_list_join (ptmp + 24) hnm1
  have j2 : Assn.list (ptmp + 48) ds' * Assn.list (ptmp + 48 + M) t2 = Assn.list (ptmp + 48) b2 :=
    dict_list_join (ptmp + 48) hds
  have j3 : Assn.list (ptmp + 72) wits' * Assn.list (ptmp + 72 + M) t3 = Assn.list (ptmp + 72) b3 :=
    dict_list_join (ptmp + 72) hwits
  have j4 : Assn.list (ptmp + 96) mus' * Assn.list (ptmp + 96 + (M + 1)) t4 = Assn.list (ptmp + 96) b4 :=
    dict_list_join (ptmp + 96) hmus
  have j5 : Assn.list (ptmp + 121) tmps' * Assn.list (ptmp + 121 + (12 * M + 4)) t5 = Assn.list (ptmp + 121) b5 :=
    dict_list_join (ptmp + 121) htmps
  have hcalc : Assn.list ptmp p0 * Assn.list (ptmp + M) t0 *
      Assn.list (ptmp + 24) nm1s' * Assn.list (ptmp + 24 + M) t1 *
      Assn.list (ptmp + 48) ds' * Assn.list (ptmp + 48 + M) t2 *
      Assn.list (ptmp + 72) wits' * Assn.list (ptmp + 72 + M) t3 *
      Assn.list (ptmp + 96) mus' * Assn.list (ptmp + 96 + (M + 1)) t4 *
      Assn.list (ptmp + 121) tmps' * Assn.list (ptmp + 121 + (12 * M + 4)) t5 =
      Assn.list ptmp b0 * Assn.list (ptmp + 24) b1 * Assn.list (ptmp + 48) b2 *
      Assn.list (ptmp + 72) b3 * Assn.list (ptmp + 96) b4 * Assn.list (ptmp + 121) b5 := by
    rw [← j0, ← j1, ← j2, ← j3, ← j4, ← j5]; ac_rfl
  rw [hcalc]
  simp only [Assn.list_append, List.length_append, lb0, lb1, lb2, lb3, lb4]

private theorem tryPrimeCand_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f cp tpc Kcp Ktpc : ℕ}
    (hp : p.procs[f]? = some (tryPrimeCand cp tpc))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit))
    (htpc : OMeets (Oracle.priv isPriv) w p tpc (((testPrimeCandSpec w).withCost fun x _ =>
      Ktpc * ((x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1)))).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((tryPrimeCandSpec w).withCost fun x _ =>
      (51 * Kcp + 14000 * Ktpc + 80) * ((x.2.2.1 + 1) * (x.1 + 1))).toOSpec Unit) := by
  sep_enter ⟨b, logp, mrRounds, M, ps, mus, tmps⟩
  sep_words
  have htmps_w : ptmp + tmps.length ≤ 2 ^ w := hwords (List.ne_nil_of_length_pos (by omega))
  sep_apply tryPrimeCand_split_tmps ptmp M tmps h_1 h_4
  have hlenM : (tmps.take M).length = M := by simp; omega
  have h_8' : b * (2 * (tmps.take M).length + 1) < 2 ^ w := by rw [hlenM]; exact h_8
  have h_9' : logp + 1 ≤ b * (tmps.take M).length := by rw [hlenM]; exact h_9
  have h_13' : (2 ^ b) ^ ((tmps.take M).length - 1) < Nat.ofDigits (2 ^ b) (tmps.take M) := by
    rw [hlenM]; exact h_13
  set t1_tail := ((tmps.drop 24).take 24).drop M
  set t2_tail := (((tmps.drop 24).drop 24).take 24).drop M
  set t3_tail := ((((tmps.drop 24).drop 24).drop 24).take 24).drop M
  set t4_tail := (((((tmps.drop 24).drop 24).drop 24).drop 24).take 25).drop (M + 1)
  set t5_tail := (((((tmps.drop 24).drop 24).drop 24).drop 24).drop 25).drop (12 * M + 4)
  have ht0_len : ((tmps.take 24).drop M).length = 24 - M := by simp; omega
  have ht1_len : t1_tail.length = 24 - M := by simp [t1_tail]; omega
  have ht2_len : t2_tail.length = 24 - M := by simp [t2_tail]; omega
  have ht3_len : t3_tail.length = 24 - M := by simp [t3_tail]; omega
  have ht4_len : t4_tail.length = 25 - (M + 1) := by simp [t4_tail]; omega
  have ht5_len : t5_tail.length = 300 - (12 * M + 4) := by simp [t5_tail]; omega
  sep_step -- ok := tpc(...)
  have hmus'_len : mus'.length = (tmps.take M).length + 1 := by assumption
  have hnm1s'_len : nm1s'.length = (tmps.take M).length := by assumption
  have hds'_len : ds'.length = (tmps.take M).length := by assumption
  have hwits'_len : wits'.length = (tmps.take M).length := by assumption
  have htmps'_len : tmps'.length = 12 * (tmps.take M).length + 4 := by assumption
  have hmus'_lim : Limbs b mus' := by assumption
  have hmus'_val : Nat.ofDigits (2 ^ b) mus' =
      (2 ^ b) ^ (2 * (tmps.take M).length) / Nat.ofDigits (2 ^ b) (tmps.take M) := by assumption
  sep_step -- if ok
  · -- ok ≠ 0 => ok = 1, copy to pp and pmu
    have hok1 : ok = 1 := by omega
    sep_apply dict_list_split pp (xs := ps) (h := M) (by omega)
    sep_apply dict_list_split pmu (xs := mus) (h := M + 1) (by omega)
    sep_step -- reassociate seq
    sep_step -- cp(ptmp, pp, M)
    sep_step -- cp(ptmp + 96, pmu, M + 1)
    sep_apply dict_list_join pp (xs := tmps.take M) (ys := ps.drop M) (h := M) hlenM
    sep_apply dict_list_join pmu (xs := mus') (ys := mus.drop (M + 1)) (h := M + 1) (by omega)
    obtain ⟨tmpsOut, htmpsOut_len, hrejoin⟩ := tryPrimeCand_rejoin_tmps ptmp M
      (tmps.take M) nm1s' ds' wits' mus' tmps' ((tmps.take 24).drop M)
      t1_tail t2_tail t3_tail t4_tail t5_tail h_1 hlenM
      (by rw [hnm1s'_len, hlenM]) (by rw [hds'_len, hlenM]) (by rw [hwits'_len, hlenM])
      (by rw [hmus'_len, hlenM]) (by rw [htmps'_len, hlenM])
      ht0_len ht1_len ht2_len ht3_len ht4_len ht5_len
    sep_apply hrejoin
    sep_run
    · have htc := tryPrimeCand_cost Kcp Ktpc b mrRounds M h_1
      rw [hmus'_len, hlenM]
      clear * - htc
      push_cast at htc ⊢; linarith
    · rw [hlenM] at hmus'_val
      rw [List.take_left' hlenM, List.take_left' (by omega)]
      exact fun _ => ⟨rfl, hmus'_lim, hmus'_val⟩
  · -- ok = 0
    obtain ⟨tmpsOut, htmpsOut_len, hrejoin⟩ := tryPrimeCand_rejoin_tmps ptmp M
      (tmps.take M) nm1s' ds' wits' mus' tmps' ((tmps.take 24).drop M)
      t1_tail t2_tail t3_tail t4_tail t5_tail h_1 hlenM
      (by rw [hnm1s'_len, hlenM]) (by rw [hds'_len, hlenM]) (by rw [hwits'_len, hlenM])
      (by rw [hmus'_len, hlenM]) (by rw [htmps'_len, hlenM])
      ht0_len ht1_len ht2_len ht3_len ht4_len ht5_len
    sep_apply hrejoin
    sep_run
    have htc := tryPrimeCand_cost Kcp Ktpc b mrRounds M h_1
    rw [hlenM]
    have hcp_nn : (0 : ℤ) ≤ (Kcp : ℤ) * ((M : ℤ) + 1) + (Kcp : ℤ) * ((M : ℤ) + 2) := by positivity
    clear * - htc hcp_nn
    push_cast at htc ⊢; linarith

theorem tryPrimeCand_meetsPriv {w : ℕ} {p : Program} {f cp tpc Kcp Ktpc : ℕ}
    (hp : p.procs[f]? = some (tryPrimeCand cp tpc))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (htpc : MeetsPriv w p tpc ((testPrimeCandSpec w).withCost fun x _ =>
      Ktpc * ((x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))))) :
    MeetsPriv w p f ((tryPrimeCandSpec w).withCost fun x _ =>
      (51 * Kcp + 14000 * Ktpc + 80) * ((x.2.2.1 + 1) * (x.1 + 1))) :=
  fun isPriv => tryPrimeCand_omeets isPriv hp (hcp isPriv) (htpc isPriv)

theorem tryPrimeCand_meetsPrivO {w : ℕ} {p : Program} {f cp tpc : ℕ}
    (hp : p.procs[f]? = some (tryPrimeCand cp tpc))
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (htpc : MeetsPrivO w p tpc (testPrimeCandSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))) :
    MeetsPrivO w p f (tryPrimeCandSpec w) fun x _ => (x.2.2.1 + 1) * (x.1 + 1) := by
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Ktpc, hKtpc⟩ := htpc
  exact MeetsPrivO.of_meetsPriv (tryPrimeCand_meetsPriv hp hKcp hKtpc)
    ⟨51 * Kcp + 14000 * Ktpc + 80, fun _ => le_rfl⟩

theorem tryPrimeCand_meets {w : ℕ} {p : Program} {f cp tpc Kcp Ktpc : ℕ}
    (hp : p.procs[f]? = some (tryPrimeCand cp tpc))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (htpc : Meets w p tpc ((testPrimeCandSpec w).withCost fun x _ =>
      Ktpc * ((x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))))) :
    Meets w p f ((tryPrimeCandSpec w).withCost fun x _ =>
      (51 * Kcp + 14000 * Ktpc + 80) * ((x.2.2.1 + 1) * (x.1 + 1))) :=
  meets_iff_omeets_none.mpr <| tryPrimeCand_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hcp) (meets_iff_omeets_none.mp htpc)

theorem tryPrimeCand_meetsO {w : ℕ} {p : Program} {f cp tpc : ℕ}
    (hp : p.procs[f]? = some (tryPrimeCand cp tpc))
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (htpc : MeetsO w p tpc (testPrimeCandSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))) :
    MeetsO w p f (tryPrimeCandSpec w) fun x _ => (x.2.2.1 + 1) * (x.1 + 1) := by
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Ktpc, hKtpc⟩ := htpc
  exact MeetsO.of_meets (tryPrimeCand_meets hp hKcp hKtpc) ⟨51 * Kcp + 14000 * Ktpc + 80, fun _ => le_rfl⟩

/-- Find a probable prime `p ∈ [2^q, 2^(q + 3))` by testing up to `cands` random odd numbers in
`[0, 2^(q + 3))`. On success, writes `p` (`M = logp / b + 1` limbs) to `pp`, `μ` (`M + 1` limbs)
to `pmu`, and returns `logp ∈ {q, q + 1, q + 2}`; on failure returns `0`. -/
wram_def findPrime (rl tryc : ℕ) (pp, pmu, ptmp, b, q, cands, mrRounds) {
  foundLog := 0
  t := 0
  while t < cands {
    if foundLog == 0 {
      u := rl(ptmp, 24, b, q + 3)
      mem[ptmp] := mem[ptmp] ||| 1
      b2 := (mem[ptmp + (q + 2) / b] >>> ((q + 2) % b)) % 2
      b1 := (mem[ptmp + (q + 1) / b] >>> ((q + 1) % b)) % 2
      b0 := (mem[ptmp + q / b] >>> (q % b)) % 2
      inBand := 0
      logp := q
      if b2 {
        inBand := 1
        logp := q + 2
      } else {
        if b1 {
          inBand := 1
          logp := q + 1
        } else {
          if b0 {
            inBand := 1
            logp := q
          }
        }
      }
      if inBand {
        M := logp / b + 1
        ok := tryc(ptmp, pp, pmu, M, b, logp, mrRounds)
        if ok {
          foundLog := logp
        }
      }
    }
    t := t + 1
  }
  return foundLog
}

def findPrimeSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, q, cands, mrRounds, ps, mus, tmps) args =>
    ⨆ (pp : ℕ) (pmu : ℕ) (ptmp : ℕ),
      ⌜args = [pp, pmu, ptmp, b, q, cands, mrRounds] ∧
        ps.length = 24 ∧ mus.length = 25 ∧ tmps.length = 421 ∧
        1 ≤ b ∧ 2 * b ≤ w ∧ 2 ≤ q ∧ q + 3 < 24 * b ∧
        49 * b < 2 ^ w ∧ 421 < 2 ^ w⌝ *
      Assn.list pp ps * Assn.list pmu mus * Assn.list ptmp tmps
  post := fun (b, q, cands, mrRounds, _, _, _) args v =>
    ⨆ (pp : ℕ) (pmu : ℕ) (ptmp : ℕ) (ps' : List ℕ) (mus' : List ℕ) (tmps' : List ℕ),
      ⌜args = [pp, pmu, ptmp, b, q, cands, mrRounds] ∧
        ps'.length = 24 ∧ mus'.length = 25 ∧ tmps'.length = 421 ∧
        (v = 0 ∨ (q ≤ v ∧ v ≤ q + 2 ∧
          let M := v / b + 1
          1 ≤ M ∧ M ≤ 24 ∧ v + 1 ≤ b * M ∧
          Limbs b (ps'.take M) ∧ Limbs b (mus'.take (M + 1)) ∧
          2 ^ v ≤ Nat.ofDigits (2 ^ b) (ps'.take M) ∧
          Nat.ofDigits (2 ^ b) (ps'.take M) < 2 ^ (v + 1) ∧
          Odd (Nat.ofDigits (2 ^ b) (ps'.take M)) ∧
          (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (ps'.take M) ∧
          Nat.ofDigits (2 ^ b) (mus'.take (M + 1)) =
            (2 ^ b) ^ (2 * M) / Nat.ofDigits (2 ^ b) (ps'.take M)))⌝ *
      Assn.list pp ps' * Assn.list pmu mus' * Assn.list ptmp tmps'

private lemma set_bit0_odd_limbs {b q : ℕ} {xs : List ℕ} (hb : 1 ≤ b) (hxs : Limbs b xs)
    (hlen : 1 ≤ xs.length) (hlt : Nat.ofDigits (2 ^ b) xs < 2 ^ (q + 3)) :
    let ys := xs.set 0 (xs[0]'(by omega) ||| 1)
    Limbs b ys ∧
    Odd (Nat.ofDigits (2 ^ b) ys) ∧
    Nat.ofDigits (2 ^ b) ys < 2 ^ (q + 3) := by
  intro ys
  have hx0 : xs[0]'(by omega) < 2 ^ b := hxs _ (List.getElem_mem (by omega))
  have hor_eq : xs[0]'(by omega) ||| 1 =
      if xs[0]'(by omega) % 2 = 0 then xs[0]'(by omega) + 1 else xs[0]'(by omega) := by
    have hbit : ∀ n : ℕ, n ||| 1 = if n % 2 = 0 then n + 1 else n := by
      intro n
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or]
      cases i with
      | zero =>
        simp only [Nat.testBit_zero, decide_true, Bool.or_true]
        split_ifs with h <;> simp <;> omega
      | succ j =>
        simp only [Nat.testBit_succ, show (1 : ℕ) / 2 = 0 by omega, Nat.zero_testBit, Bool.or_false]
        split_ifs with h
        · have hdiv : (n + 1) / 2 = n / 2 := by omega
          rw [hdiv]
        · rfl
    exact hbit _
  have hor_lt : xs[0]'(by omega) ||| 1 < 2 ^ b := by
    rw [hor_eq]
    split_ifs with h
    · obtain ⟨c, hc⟩ := dvd_pow_self 2 (show b ≠ 0 by omega); omega
    · exact hx0
  have hys_lim : Limbs b ys := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hj0 : j = 0
    · subst hj0; rw [List.getElem_set_self]; exact hor_lt
    · rw [List.getElem_set_ne (Ne.symm hj0)]
      exact hxs _ (List.getElem_mem (by simp [ys] at hj; omega))
  cases xs with
  | nil => simp at hlen
  | cons x0 rest =>
    simp only [ys, List.getElem_cons_zero, List.set_cons_zero, Nat.ofDigits_cons] at hys_lim hor_eq hlt ⊢
    obtain ⟨c, hc⟩ := dvd_pow_self 2 (show b ≠ 0 by omega)
    have hval_eq : (x0 ||| 1) + 2 ^ b * Nat.ofDigits (2 ^ b) rest =
        if x0 % 2 = 0 then (x0 + 2 ^ b * Nat.ofDigits (2 ^ b) rest) + 1
        else x0 + 2 ^ b * Nat.ofDigits (2 ^ b) rest := by
      rw [hor_eq]; split_ifs <;> omega
    have hev_prod : (2 ^ b * Nat.ofDigits (2 ^ b) rest) % 2 = 0 := by
      rw [hc, mul_assoc]; exact Nat.mul_mod_right 2 _
    refine ⟨hys_lim, ?_, ?_⟩
    · rw [hval_eq]; split_ifs with h <;> rw [Nat.odd_iff] <;> omega
    · rw [hval_eq]
      split_ifs with h
      · obtain ⟨d, hd⟩ := dvd_pow_self 2 (show q + 3 ≠ 0 by omega)
        omega
      · exact hlt

private lemma findPrime_bit_band {b q : ℕ} {ys : List ℕ} (hb : 1 ≤ b) (hys : Limbs b ys)
    (hlen : ys.length = 24) (hq : 2 ≤ q) (hq24 : q + 3 < 24 * b)
    (hodd : Odd (Nat.ofDigits (2 ^ b) ys))
    {k : ℕ} (hk : k ≤ 2)
    (hbit : (ys[(q + k) / b]'(by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (show q + k < 24 * b by omega)
        omega) >>> ((q + k) % b)) % 2 = 1)
    (hupper : Nat.ofDigits (2 ^ b) ys < 2 ^ (q + k + 1)) :
    let M := (q + k) / b + 1
    1 ≤ M ∧ M ≤ 24 ∧ q + k + 1 ≤ b * M ∧
    2 ^ (q + k) ≤ Nat.ofDigits (2 ^ b) ys ∧
    (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) ys ∧
    Nat.ofDigits (2 ^ b) (ys.take M) = Nat.ofDigits (2 ^ b) ys := by
  intro M
  set N := Nat.ofDigits (2 ^ b) ys
  have hdiv_lt : (q + k) / b < 24 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by omega)
  have hbit_val : (N / 2 ^ (q + k)) % 2 = 1 := by
    have ht : (q + k) / b < ys.length := by omega
    have h1 : q + k = b * ((q + k) / b) + (q + k) % b := (Nat.div_add_mod (q + k) b).symm
    have h2 : N / 2 ^ (q + k) = Nat.ofDigits (2 ^ b) (ys.drop ((q + k) / b)) / 2 ^ ((q + k) % b) := by
      conv_lhs => rw [h1, pow_add, pow_mul, ← Nat.div_div_eq_div_mul, ← ofDigits_drop_eq_div hys ((q + k) / b)]
    rw [h2, List.drop_eq_getElem_cons ht, Nat.ofDigits_cons]
    have hltm : (q + k) % b < b := Nat.mod_lt _ (by omega)
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show (q + k) % b + 1 ≤ b by omega)
    have hpow : 2 ^ b = 2 ^ ((q + k) % b) * (2 * c) := by rw [hc, pow_succ]; ring
    set R := Nat.ofDigits (2 ^ b) (ys.drop ((q + k) / b + 1))
    rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      show 2 * c * R = 2 * (c * R) by ring, Nat.add_mul_mod_self_left]
    rwa [Nat.shiftRight_eq_div_pow] at hbit
  have hge_qk : 2 ^ (q + k) ≤ N := by
    by_contra hlt2
    have h0 : N / 2 ^ (q + k) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0] at hbit_val; simp at hbit_val
  have hbm_ge : q + k + 1 ≤ b * M := by
    have := Nat.lt_mul_div_succ (q + k) (show 0 < b by omega); simp only [M]; omega
  have hpow_lo : (2 ^ b) ^ (M - 1) < N := by
    have h1 : b * (M - 1) ≤ q + k := by
      simp only [M, Nat.add_sub_cancel]; exact Nat.mul_div_le (q + k) b
    have hle : (2 ^ b) ^ (M - 1) ≤ 2 ^ (q + k) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) h1
    have hne : N ≠ (2 ^ b) ^ (M - 1) := by
      intro heq
      by_cases hm1 : M - 1 = 0
      · rw [hm1, pow_zero] at heq
        have : 4 ≤ 2 ^ (q + k) := calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (q + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · obtain ⟨j, hj⟩ := hodd
        obtain ⟨c, hc⟩ := dvd_pow (dvd_pow_self 2 (show b ≠ 0 by omega)) hm1
        rw [heq] at hj; omega
    omega
  have hpow_hi : N < (2 ^ b) ^ M := by
    calc N < 2 ^ (q + k + 1) := hupper
      _ ≤ 2 ^ (b * M) := Nat.pow_le_pow_right (by norm_num) hbm_ge
      _ = (2 ^ b) ^ M := by rw [pow_mul]
  have hM_le24 : M ≤ 24 := Nat.succ_le_of_lt hdiv_lt
  exact ⟨Nat.succ_pos _, hM_le24, hbm_ge, hge_qk, hpow_lo,
    ofDigits_take_eq_of_lt (by omega) hpow_hi⟩

private lemma findPrime_bit_zero_lt {b q : ℕ} {ys : List ℕ} (hb : 1 ≤ b) (hys : Limbs b ys)
    (hlen : ys.length = 24) (hq24 : q + 3 < 24 * b)
    {k : ℕ} (hk : k ≤ 2)
    (hupper : Nat.ofDigits (2 ^ b) ys < 2 ^ (q + k + 1))
    (hbit0 : (ys[(q + k) / b]'(by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (show q + k < 24 * b by omega)
        omega) >>> ((q + k) % b)) % 2 = 0) :
    Nat.ofDigits (2 ^ b) ys < 2 ^ (q + k) := by
  set N := Nat.ofDigits (2 ^ b) ys
  have ht : (q + k) / b < ys.length := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (show q + k < 24 * b by omega)
    omega
  have h1 : q + k = b * ((q + k) / b) + (q + k) % b := (Nat.div_add_mod (q + k) b).symm
  have h2 : N / 2 ^ (q + k) = Nat.ofDigits (2 ^ b) (ys.drop ((q + k) / b)) / 2 ^ ((q + k) % b) := by
    conv_lhs => rw [h1, pow_add, pow_mul, ← Nat.div_div_eq_div_mul, ← ofDigits_drop_eq_div hys ((q + k) / b)]
  have hbit_val : (N / 2 ^ (q + k)) % 2 = 0 := by
    rw [h2, List.drop_eq_getElem_cons ht, Nat.ofDigits_cons]
    have hltm : (q + k) % b < b := Nat.mod_lt _ (by omega)
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show (q + k) % b + 1 ≤ b by omega)
    have hpow : 2 ^ b = 2 ^ ((q + k) % b) * (2 * c) := by rw [hc, pow_succ]; ring
    set R := Nat.ofDigits (2 ^ b) (ys.drop ((q + k) / b + 1))
    rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      show 2 * c * R = 2 * (c * R) by ring, Nat.add_mul_mod_self_left]
    rwa [Nat.shiftRight_eq_div_pow] at hbit0
  have hdiv_lt2 : N / 2 ^ (q + k) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    rwa [← pow_succ']
  by_contra hge
  have : 1 ≤ N / 2 ^ (q + k) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hge)
  omega

private lemma findPrime_entry_cost (Krl Ktr cands mrRounds b : ℕ) :
    (0 : ℤ) ≤
      (((25 * Krl + Ktr + 260) * ((cands + 1) * ((mrRounds + 1) * (b + 1))) : ℕ) : ℤ) - 10 -
      ((cands : ℤ) * (25 * (Krl : ℤ) + (Ktr : ℤ) * (((mrRounds + 1) * (b + 1) : ℕ) : ℤ) + 200) + 10) := by
  set Z : ℕ := (mrRounds + 1) * (b + 1)
  have hZ : 1 ≤ Z := Nat.mul_pos (by omega) (by omega)
  set CZ : ℕ := cands * Z
  have hc_le : (cands : ℤ) ≤ (CZ : ℤ) := by
    have : cands * 1 ≤ cands * Z := Nat.mul_le_mul_left cands hZ
    simp only [mul_one] at this; exact_mod_cast this
  have h1 : (cands : ℤ) * (25 * (Krl : ℤ) + (Ktr : ℤ) * (Z : ℤ) + 200) ≤
      (25 * (Krl : ℤ) + (Ktr : ℤ) + 200) * (CZ : ℤ) := by
    have hstep : 25 * (Krl : ℤ) + (Ktr : ℤ) * (Z : ℤ) + 200 ≤
        (25 * (Krl : ℤ) + (Ktr : ℤ) + 200) * (Z : ℤ) := by
      have hZ_z : (1 : ℤ) ≤ (Z : ℤ) := by exact_mod_cast hZ
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg cands)
    have hCZ : (cands : ℤ) * ((25 * (Krl : ℤ) + (Ktr : ℤ) + 200) * (Z : ℤ)) =
        (25 * (Krl : ℤ) + (Ktr : ℤ) + 200) * (CZ : ℤ) := by
      simp only [CZ, Nat.cast_mul]; ring
    linarith
  have hLHS : (25 * (Krl : ℤ) + (Ktr : ℤ) + 260) * (((cands : ℤ) + 1) * (Z : ℤ)) =
      (25 * (Krl : ℤ) + (Ktr : ℤ) + 260) * ((CZ : ℤ) + (Z : ℤ)) := by
    simp only [CZ, Nat.cast_mul]; ring
  have hEqZ : (((mrRounds + 1) * (b + 1) : ℕ) : ℤ) = (Z : ℤ) := rfl
  rw [show (((25 * Krl + Ktr + 260) * ((cands + 1) * Z) : ℕ) : ℤ) =
    (25 * (Krl : ℤ) + (Ktr : ℤ) + 260) * (((cands : ℤ) + 1) * (Z : ℤ)) by push_cast; rfl]
  rw [hLHS, hEqZ]
  have hZ_z : (1 : ℤ) ≤ (Z : ℤ) := by exact_mod_cast hZ
  have hCZ_nn : (0 : ℤ) ≤ (CZ : ℤ) := Nat.cast_nonneg _
  nlinarith

private def findPrimeTryBand (tryc : ℕ) : Stmt :=
  .seq (.cond (.reg 13)
    (.seq (.assign 15 (.bin .add (.bin .div (.reg 14) (.reg 3)) (.const 1)))
      (.seq (.call 16 tryc [.reg 2, .reg 0, .reg 1, .reg 15, .reg 3, .reg 14, .reg 6])
        (.cond (.reg 16) (.assign 7 (.reg 14)) .nop)))
    .nop)
  (.assign 8 (.bin .add (.reg 8) (.const 1)))

private theorem findPrime_band_ose (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {names : List String}
    {tryc Ktr pp pmu ptmp b q cands mrRounds t b2 b1 b0 rM rok logp : ℕ}
    {pcur mcur ts1 : List ℕ} {c_in : ℤ}
    {Q : Outcome → Regs → Unit → Assn}
    (htry : OMeets (Oracle.priv isPriv) w p tryc (((tryPrimeCandSpec w).withCost fun x _ =>
      Ktr * ((x.2.2.1 + 1) * (x.1 + 1))).toOSpec Unit))
    (hpcur_len : pcur.length = 24) (hmcur_len : mcur.length = 25) (hts1_len : ts1.length = 421)
    (hb1 : 1 ≤ b) (h2bw : 2 * b ≤ w) (h421 : 421 < 2 ^ w)
    (ht : t < cands) (hcands_w : cands < 2 ^ w)
    (hlogp_lo : q ≤ logp) (hlogp_hi : logp ≤ q + 2) (_hlogp_w : logp < 2 ^ w)
    (hM1 : 1 ≤ logp / b + 1) (hM24 : logp / b + 1 ≤ 24)
    (hbm : logp + 1 ≤ b * (logp / b + 1))
    (hb2M1 : b * (2 * (logp / b + 1) + 1) < 2 ^ w)
    (hlimM : Limbs b (ts1.take (logp / b + 1)))
    (hge : 2 ^ logp ≤ Nat.ofDigits (2 ^ b) (ts1.take (logp / b + 1)))
    (hup : Nat.ofDigits (2 ^ b) (ts1.take (logp / b + 1)) < 2 ^ (logp + 1))
    (h3le : 3 ≤ Nat.ofDigits (2 ^ b) (ts1.take (logp / b + 1)))
    (hoddM : Odd (Nat.ofDigits (2 ^ b) (ts1.take (logp / b + 1))))
    (hlo : (2 ^ b) ^ (logp / b + 1 - 1) < Nat.ofDigits (2 ^ b) (ts1.take (logp / b + 1)))
    (hc_ok : ∀ (flg' rok' : ℕ) (pcur' mcur' tcur' : List ℕ),
      pcur'.length = 24 → mcur'.length = 25 → tcur'.length = 421 →
      (flg' = 0 ∨ (q ≤ flg' ∧ flg' ≤ q + 2 ∧
        let M := flg' / b + 1
        1 ≤ M ∧ M ≤ 24 ∧ flg' + 1 ≤ b * M ∧
        Limbs b (pcur'.take M) ∧ Limbs b (mcur'.take (M + 1)) ∧
        2 ^ flg' ≤ Nat.ofDigits (2 ^ b) (pcur'.take M) ∧
        Nat.ofDigits (2 ^ b) (pcur'.take M) < 2 ^ (flg' + 1) ∧
        Odd (Nat.ofDigits (2 ^ b) (pcur'.take M)) ∧
        (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (pcur'.take M) ∧
        Nat.ofDigits (2 ^ b) (mcur'.take (M + 1)) =
          (2 ^ b) ^ (2 * M) / Nat.ofDigits (2 ^ b) (pcur'.take M))) →
      ∀ (c_out : ℤ),
        c_in - (Ktr * ((mrRounds + 1) * (b + 1)) : ℕ) - 30 ≤ c_out →
        Assn.credits c_out *
          (Assn.list ptmp tcur' * (Assn.list pp pcur' * Assn.list pmu mcur')) ≤
        Q Outcome.normal (argRegs [pp, pmu, ptmp, b, q, cands, mrRounds, flg', t + 1, 0,
          b2, b1, b0, 1, logp, logp / b + 1, rok']) () * Assn.gc) :
    OSE (Oracle.priv isPriv) w p names
      [pp, pmu, ptmp, b, q, cands, mrRounds, 0, t, 0, b2, b1, b0, 1, logp, rM, rok] () c_in
      [Assn.list pp pcur, Assn.list pmu mcur, Assn.list ptmp ts1]
      (findPrimeTryBand tryc) Q := by
  unfold findPrimeTryBand
  have h1w : 1 < 2 ^ w := by omega
  have htw : t + 1 < 2 ^ w := by omega
  have hMw : logp / b + 1 < 2 ^ w := by omega
  sep_step -- if inBand (auto-selects then since inBand = 1)
  sep_step; sep_step -- reassoc; M := logp / b + 1
  subst hx
  sep_step; sep_step -- reassoc; ok := tryc(...)
  sep_step -- if ok
  · obtain ⟨hp_eq, hmu_lim, hmu_val⟩ := h_5 (by omega)
    sep_step -- foundLog := logp
    sep_step -- t := t + 1
    have hinv_ok : logp = 0 ∨ (q ≤ logp ∧ logp ≤ q + 2 ∧
        let M := logp / b + 1
        1 ≤ M ∧ M ≤ 24 ∧ logp + 1 ≤ b * M ∧
        Limbs b (ps'.take M) ∧ Limbs b (mus'.take (M + 1)) ∧
        2 ^ logp ≤ Nat.ofDigits (2 ^ b) (ps'.take M) ∧
        Nat.ofDigits (2 ^ b) (ps'.take M) < 2 ^ (logp + 1) ∧
        Odd (Nat.ofDigits (2 ^ b) (ps'.take M)) ∧
        (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (ps'.take M) ∧
        Nat.ofDigits (2 ^ b) (mus'.take (M + 1)) =
          (2 ^ b) ^ (2 * M) / Nat.ofDigits (2 ^ b) (ps'.take M)) := by
      right; refine ⟨hlogp_lo, hlogp_hi, hM1, hM24, hbm, ?_, hmu_lim, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first | (rw [hp_eq]; exact hlimM) | (rw [hp_eq]; exact hge) |
        (rw [hp_eq]; exact hup) | (rw [hp_eq]; exact hoddM) | (rw [hp_eq]; exact hlo) |
        (rw [hp_eq]; exact hmu_val)
    refine hc_ok logp x ps' mus' tmps' h_1 h_2 h_3 hinv_ok _ ?_
    omega
  · sep_step -- skip nop
    sep_step -- t := t + 1
    refine hc_ok 0 x ps' mus' tmps' h_1 h_2 h_3 (Or.inl rfl) _ ?_
    omega

private theorem findPrime_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f rl tryc Krl Ktr : ℕ}
    (hp : p.procs[f]? = some (findPrime rl tryc))
    (hrl : OMeets (Oracle.priv isPriv) w p rl
      (((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)).toOSpec Unit))
    (htry : OMeets (Oracle.priv isPriv) w p tryc (((tryPrimeCandSpec w).withCost fun x _ =>
      Ktr * ((x.2.2.1 + 1) * (x.1 + 1))).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((findPrimeSpec w).withCost fun x _ =>
      (25 * Krl + Ktr + 260) * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)))).toOSpec Unit) := by
  sep_enter ⟨b, q, cands, mrRounds, ps, mus, tmps⟩
  set StepCost : ℕ := 25 * Krl + Ktr * ((mrRounds + 1) * (b + 1)) + 200
  have hbw : b < w := by omega
  have h24b_lt : 24 * b < 2 ^ w := by omega
  have hq3_lt : q + 3 < 2 ^ w := by omega
  sep_step -- foundLog := 0
  sep_step -- t := 0
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pp, pmu, ptmp, b, q, cands, mrRounds, st.2.1, st.1, 0,
        st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2], (),
      st.1 ≤ cands ∧
        st.2.2.1.length = 24 ∧ st.2.2.2.1.length = 25 ∧ st.2.2.2.2.1.length = 421 ∧
        (st.2.1 = 0 ∨ (q ≤ st.2.1 ∧ st.2.1 ≤ q + 2 ∧
          let M := st.2.1 / b + 1
          1 ≤ M ∧ M ≤ 24 ∧ st.2.1 + 1 ≤ b * M ∧
          Limbs b (st.2.2.1.take M) ∧ Limbs b (st.2.2.2.1.take (M + 1)) ∧
          2 ^ st.2.1 ≤ Nat.ofDigits (2 ^ b) (st.2.2.1.take M) ∧
          Nat.ofDigits (2 ^ b) (st.2.2.1.take M) < 2 ^ (st.2.1 + 1) ∧
          Odd (Nat.ofDigits (2 ^ b) (st.2.2.1.take M)) ∧
          (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (st.2.2.1.take M) ∧
          Nat.ofDigits (2 ^ b) (st.2.2.2.1.take (M + 1)) =
            (2 ^ b) ^ (2 * M) / Nat.ofDigits (2 ^ b) (st.2.2.1.take M))),
      (cands - st.1) * StepCost + 10,
      [Assn.list pp st.2.2.1, Assn.list pmu st.2.2.2.1, Assn.list ptmp st.2.2.2.2.1]⟩ : OSInv Unit))
    (fun st => cands - st.1) from (0, 0, ps, mus, tmps, 0, 0, 0, 0, 0, 0, 0)
    with ⟨t, flg, pcur, mcur, tcur, rb2, rb1, rb0, rinb, rlp, rM, rok⟩
  · have ht : t < cands := by omega
    sep_step -- if foundLog == 0
    · -- flg = 0
      subst hcond_1
      sep_words
      have htcur_w : ptmp + tcur.length ≤ 2 ^ w := hwords_3 (List.ne_nil_of_length_pos (by omega))
      sep_apply dict_list_split ptmp (xs := tcur) (h := 24) (by omega)
      have ht24_len : (tcur.take 24).length = 24 := by simp [hinv_3]
      have hq3_bm : q + 3 ≤ b * (tcur.take 24).length := by rw [ht24_len]; omega
      sep_step; sep_step -- reassoc; rl(ptmp, 24, b, q + 3)
      have hxs_len0 : xs.length = (tcur.take 24).length := by assumption
      have hxs_lim0 : Limbs b xs := by assumption
      have hxs_lt0 : Nat.ofDigits (2 ^ b) xs < 2 ^ (q + 3) := by assumption
      sep_step; sep_step -- reassoc; mem[ptmp] := mem[ptmp] ||| 1
      set ys := xs.set 0 (xs[0]'(by omega) ||| 1)
      have hxs_len : xs.length = 24 := by rw [hxs_len0, ht24_len]
      have hys_len : ys.length = 24 := by simp [ys, hxs_len]
      obtain ⟨hys_lim, hys_odd, hys_lt⟩ := set_bit0_odd_limbs h_3 hxs_lim0 (by omega) hxs_lt0
      sep_apply dict_list_join ptmp (xs := ys) (ys := tcur.drop 24) (h := 24) hys_len
      set ts1 := ys ++ tcur.drop 24
      have hts1_len : ts1.length = 421 := by simp [ts1, hys_len]; omega
      have hts1_take24 : ts1.take 24 = ys := List.take_left' hys_len
      have hidx2 : (q + 2) / b < 24 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hidx1 : (q + 1) / b < 24 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hidx0 : q / b < 24 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hts1_get : ∀ i (hi : i < 24), ts1[i]'(by omega) = ys[i]'(by omega) := fun i hi =>
        List.getElem_append_left (by omega)
      sep_step; sep_step -- reassoc; b2
      sep_step; sep_step -- reassoc; b1
      sep_step; sep_step -- reassoc; b0
      sep_step; sep_step -- reassoc; inBand := 0
      sep_step; sep_step -- reassoc; logp := q
      -- Extract the bit conditions from `b2`, `b1`, `b0`.
      have htry_close : ∀ (k0 : ℕ) (hk0 : k0 ≤ 2),
          (ys[(q + k0) / b]'(by
              have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (show q + k0 < 24 * b by omega)
              omega) >>> ((q + k0) % b)) % 2 = 1 →
          Nat.ofDigits (2 ^ b) ys < 2 ^ (q + k0 + 1) →
          let M := (q + k0) / b + 1
          1 ≤ M ∧ M ≤ 24 ∧ q + k0 + 1 ≤ b * M ∧
          b * (2 * M + 1) < 2 ^ w ∧
          Limbs b (ts1.take M) ∧
          2 ^ (q + k0) ≤ Nat.ofDigits (2 ^ b) (ts1.take M) ∧
          Nat.ofDigits (2 ^ b) (ts1.take M) < 2 ^ (q + k0 + 1) ∧
          3 ≤ Nat.ofDigits (2 ^ b) (ts1.take M) ∧
          Odd (Nat.ofDigits (2 ^ b) (ts1.take M)) ∧
          (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (ts1.take M) := by
        intro k0 hk0 hbit hup
        obtain ⟨hM1, hM24, hbm, hge, hlo, htv⟩ :=
          findPrime_bit_band h_3 hys_lim hys_len h_5 h_6 hys_odd hk0 hbit hup
        dsimp only
        set M := (q + k0) / b + 1
        have htsM : ts1.take M = ys.take M := by rw [← hts1_take24, List.take_take, Nat.min_eq_left hM24]
        rw [htsM, htv]
        have h4q : 4 ≤ 2 ^ (q + k0) := calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (q + k0) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hb2M1 : b * (2 * M + 1) < 2 ^ w := by
          have : b * (2 * M + 1) ≤ 49 * b :=
            calc b * (2 * M + 1) ≤ b * 49 := Nat.mul_le_mul_left b (by omega)
              _ = 49 * b := Nat.mul_comm b 49
          omega
        exact ⟨hM1, hM24, hbm, hb2M1, fun x hx => hys_lim x (List.mem_of_mem_take hx),
          hge, hup, by omega, hys_odd, hlo⟩
      have hclose_band : ∀ (logp : ℕ) (c_in : ℤ),
          ((cands - t) * StepCost + 10 : ℤ) - 25 * (Krl : ℤ) - 120 ≤ c_in →
          ∀ (flg' rok' : ℕ) (pcur' mcur' tcur' : List ℕ),
            pcur'.length = 24 → mcur'.length = 25 → tcur'.length = 421 →
            (flg' = 0 ∨ (q ≤ flg' ∧ flg' ≤ q + 2 ∧
              let M := flg' / b + 1
              1 ≤ M ∧ M ≤ 24 ∧ flg' + 1 ≤ b * M ∧
              Limbs b (pcur'.take M) ∧ Limbs b (mcur'.take (M + 1)) ∧
              2 ^ flg' ≤ Nat.ofDigits (2 ^ b) (pcur'.take M) ∧
              Nat.ofDigits (2 ^ b) (pcur'.take M) < 2 ^ (flg' + 1) ∧
              Odd (Nat.ofDigits (2 ^ b) (pcur'.take M)) ∧
              (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (pcur'.take M) ∧
              Nat.ofDigits (2 ^ b) (mcur'.take (M + 1)) =
                (2 ^ b) ^ (2 * M) / Nat.ofDigits (2 ^ b) (pcur'.take M))) →
            ∀ (c_out : ℤ),
              c_in - (Ktr * ((mrRounds + 1) * (b + 1)) : ℕ) - 30 ≤ c_out →
              Assn.credits c_out *
                (Assn.list ptmp tcur' * (Assn.list pp pcur' * Assn.list pmu mcur')) ≤
              (⨆ st' : ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
                ⌜cands - st'.1 < cands - t⌝ *
                ((⟨[pp, pmu, ptmp, b, q, cands, mrRounds, st'.2.1, st'.1, 0,
                    st'.2.2.2.2.2.1, st'.2.2.2.2.2.2.1, st'.2.2.2.2.2.2.2.1, st'.2.2.2.2.2.2.2.2.1,
                    st'.2.2.2.2.2.2.2.2.2.1, st'.2.2.2.2.2.2.2.2.2.2.1, st'.2.2.2.2.2.2.2.2.2.2.2], (),
                  st'.1 ≤ cands ∧
                    st'.2.2.1.length = 24 ∧ st'.2.2.2.1.length = 25 ∧ st'.2.2.2.2.1.length = 421 ∧
                    (st'.2.1 = 0 ∨ (q ≤ st'.2.1 ∧ st'.2.1 ≤ q + 2 ∧
                      let M := st'.2.1 / b + 1
                      1 ≤ M ∧ M ≤ 24 ∧ st'.2.1 + 1 ≤ b * M ∧
                      Limbs b (st'.2.2.1.take M) ∧ Limbs b (st'.2.2.2.1.take (M + 1)) ∧
                      2 ^ st'.2.1 ≤ Nat.ofDigits (2 ^ b) (st'.2.2.1.take M) ∧
                      Nat.ofDigits (2 ^ b) (st'.2.2.1.take M) < 2 ^ (st'.2.1 + 1) ∧
                      Odd (Nat.ofDigits (2 ^ b) (st'.2.2.1.take M)) ∧
                      (2 ^ b) ^ (M - 1) < Nat.ofDigits (2 ^ b) (st'.2.2.1.take M) ∧
                      Nat.ofDigits (2 ^ b) (st'.2.2.2.1.take (M + 1)) =
                        (2 ^ b) ^ (2 * M) / Nat.ofDigits (2 ^ b) (st'.2.2.1.take M))),
                  (cands - st'.1) * StepCost + 10,
                  [Assn.list pp st'.2.2.1, Assn.list pmu st'.2.2.2.1, Assn.list ptmp st'.2.2.2.2.1]⟩ :
                  OSInv Unit).assn
                  (argRegs [pp, pmu, ptmp, b, q, cands, mrRounds, flg', t + 1, 0,
                    b2, b1, b0, 1, logp, logp / b + 1, rok']) ())) * Assn.gc := by
        intro logp c_in hc_in flg' rok' pcur' mcur' tcur' hp' hm' ht' hflg' c_out hc_out
        have hstep_le : (((cands : ℤ) - ((t + 1 : ℕ) : ℤ)) * (StepCost : ℤ) + 10) ≤ c_out := by
          simp only [StepCost] at hc_in ⊢
          push_cast at hc_in hc_out ⊢; linarith
        rw [show c_out = (((cands : ℤ) - ((t + 1 : ℕ) : ℤ)) * (StepCost : ℤ) + 10) +
            (c_out - (((cands : ℤ) - ((t + 1 : ℕ) : ℤ)) * (StepCost : ℤ) + 10)) by ring, Assn.credits_add]
        have hperm : Assn.credits (((cands : ℤ) - ((t + 1 : ℕ) : ℤ)) * (StepCost : ℤ) + 10) *
            Assn.credits (c_out - (((cands : ℤ) - ((t + 1 : ℕ) : ℤ)) * (StepCost : ℤ) + 10)) *
            (Assn.list ptmp tcur' * (Assn.list pp pcur' * Assn.list pmu mcur')) =
            (Assn.credits (((cands : ℤ) - ((t + 1 : ℕ) : ℤ)) * (StepCost : ℤ) + 10) *
              [Assn.list pp pcur', Assn.list pmu mcur', Assn.list ptmp tcur'].prod) *
            Assn.credits (c_out - (((cands : ℤ) - ((t + 1 : ℕ) : ℤ)) * (StepCost : ℤ) + 10)) := by
          simp only [List.prod_cons, List.prod_nil, mul_one]; ac_rfl
        rw [hperm]
        refine Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc (by linarith))
        refine Assn.le_iSup_of (t + 1, flg', pcur', mcur', tcur', b2, b1, b0, 1, logp,
            logp / b + 1, rok') ?_
        refine Assn.le_pure_mul (by omega) ?_
        dsimp only [OSInv.assn]
        rw [mul_assoc]
        refine Assn.le_pure_mul ⟨⟨rfl, rfl⟩, by omega, hp', hm', ht', hflg'⟩ le_rfl
      sep_step; sep_step -- reassoc; if b2
      · -- b2 ≠ 0 => bit (q+2) = 1
        have hb2_1 : (ys[(q + 2) / b] >>> ((q + 2) % b)) % 2 = 1 := by
          rw [hb2, hts1_get _ hidx2] at hcond_1; omega
        obtain ⟨hM1, hM24, hbm, hb2M1, hlimM, hge, hup, h3le, hoddM, hlo⟩ := htry_close 2 le_rfl hb2_1 hys_lt
        sep_step; sep_step; sep_step -- reassoc; inBand := 1; logp := q + 2
        refine findPrime_band_ose isPriv (logp := q + 2) htry hinv_1 hinv_2 hts1_len h_3 h_4 h_8 ht (by omega)
          (by omega) le_rfl (by omega) hM1 hM24 hbm hb2M1 hlimM hge hup h3le hoddM hlo ?_
        exact hclose_band (q + 2) _ (by rw [ht24_len]; push_cast; linarith)
      · -- b2 = 0
        have hb2_0 : (ys[(q + 2) / b] >>> ((q + 2) % b)) % 2 = 0 := by
          rw [hb2, hts1_get _ hidx2] at hcond_1; exact hcond_1
        have hlt2 : Nat.ofDigits (2 ^ b) ys < 2 ^ (q + 2) :=
          findPrime_bit_zero_lt h_3 hys_lim hys_len h_6 (k := 2) le_rfl hys_lt hb2_0
        sep_step -- if b1
        · -- b1 ≠ 0 => bit (q+1) = 1
          have hb1_1 : (ys[(q + 1) / b] >>> ((q + 1) % b)) % 2 = 1 := by
            rw [hb1, hts1_get _ hidx1] at hcond_2; omega
          obtain ⟨hM1, hM24, hbm, hb2M1, hlimM, hge, hup, h3le, hoddM, hlo⟩ := htry_close 1 (by omega) hb1_1 hlt2
          sep_step; sep_step; sep_step -- reassoc; inBand := 1; logp := q + 1
          refine findPrime_band_ose isPriv (logp := q + 1) htry hinv_1 hinv_2 hts1_len h_3 h_4 h_8 ht (by omega)
            (by omega) (by omega) (by omega) hM1 hM24 hbm hb2M1 hlimM hge hup h3le hoddM hlo ?_
          exact hclose_band (q + 1) _ (by rw [ht24_len]; push_cast; linarith)
        · -- b1 = 0
          have hb1_0 : (ys[(q + 1) / b] >>> ((q + 1) % b)) % 2 = 0 := by
            rw [hb1, hts1_get _ hidx1] at hcond_2; exact hcond_2
          have hlt1 : Nat.ofDigits (2 ^ b) ys < 2 ^ (q + 1) :=
            findPrime_bit_zero_lt h_3 hys_lim hys_len h_6 (k := 1) (by omega) hlt2 hb1_0
          sep_step -- if b0
          · -- b0 ≠ 0 => bit q = 1
            have hb0_1 : (ys[(q + 0) / b]'(by simp; omega) >>> ((q + 0) % b)) % 2 = 1 := by
              rw [hb0, hts1_get _ hidx0] at hcond_3; simpa using (show _ = 1 by omega)
            obtain ⟨hM1, hM24, hbm, hb2M1, hlimM, hge, hup, h3le, hoddM, hlo⟩ :=
              htry_close 0 (by omega) hb0_1 hlt1
            simp only [add_zero] at hM1 hM24 hbm hb2M1 hlimM hge hup h3le hoddM hlo
            sep_step; sep_step; sep_step -- reassoc; inBand := 1; logp := q
            refine findPrime_band_ose isPriv (logp := q) htry hinv_1 hinv_2 hts1_len h_3 h_4 h_8 ht (by omega)
              le_rfl (by omega) (by omega) hM1 hM24 hbm hb2M1 hlimM hge hup h3le hoddM hlo ?_
            exact hclose_band q _ (by rw [ht24_len]; push_cast; linarith)
          · -- b0 = 0 => inBand = 0, skip tryc
            sep_run
            rw [ht24_len]; simp only [StepCost]; clear * - ht
            have hktr_nn : (0 : ℤ) ≤ (Ktr : ℤ) * (((mrRounds : ℤ) + 1) * ((b : ℤ) + 1)) := by positivity
            push_cast; nlinarith
    · -- flg ≠ 0 => skip
      sep_run
  · have hteq : t = cands := by omega
    subst hteq
    sep_run
  · have hcost := findPrime_entry_cost Krl Ktr cands mrRounds b
    clear * - hcost
    simp only [StepCost]
    push_cast at hcost ⊢; linarith

theorem findPrime_meetsPriv {w : ℕ} {p : Program} {f rl tryc Krl Ktr : ℕ}
    (hp : p.procs[f]? = some (findPrime rl tryc))
    (hrl : MeetsPriv w p rl ((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)))
    (htry : MeetsPriv w p tryc ((tryPrimeCandSpec w).withCost fun x _ =>
      Ktr * ((x.2.2.1 + 1) * (x.1 + 1)))) :
    MeetsPriv w p f ((findPrimeSpec w).withCost fun x _ =>
      (25 * Krl + Ktr + 260) * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)))) :=
  fun isPriv => findPrime_omeets isPriv hp (hrl isPriv) (htry isPriv)

theorem findPrime_meetsPrivO {w : ℕ} {p : Program} {f rl tryc : ℕ}
    (hp : p.procs[f]? = some (findPrime rl tryc))
    (hrl : MeetsPrivO w p rl (randBitsSpec w) fun x _ => x.2.2.length + 1)
    (htry : MeetsPrivO w p tryc (tryPrimeCandSpec w) fun x _ => (x.2.2.1 + 1) * (x.1 + 1)) :
    MeetsPrivO w p f (findPrimeSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)) := by
  obtain ⟨Krl, hKrl⟩ := hrl
  obtain ⟨Ktr, hKtr⟩ := htry
  exact MeetsPrivO.of_meetsPriv (findPrime_meetsPriv hp hKrl hKtr)
    ⟨25 * Krl + Ktr + 260, fun _ => le_rfl⟩

theorem findPrime_meets {w : ℕ} {p : Program} {f rl tryc Krl Ktr : ℕ}
    (hp : p.procs[f]? = some (findPrime rl tryc))
    (hrl : Meets w p rl ((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)))
    (htry : Meets w p tryc ((tryPrimeCandSpec w).withCost fun x _ =>
      Ktr * ((x.2.2.1 + 1) * (x.1 + 1)))) :
    Meets w p f ((findPrimeSpec w).withCost fun x _ =>
      (25 * Krl + Ktr + 260) * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)))) :=
  meets_iff_omeets_none.mpr <| findPrime_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hrl) (meets_iff_omeets_none.mp htry)

theorem findPrime_meetsO {w : ℕ} {p : Program} {f rl tryc : ℕ}
    (hp : p.procs[f]? = some (findPrime rl tryc))
    (hrl : MeetsO w p rl (randBitsSpec w) fun x _ => x.2.2.length + 1)
    (htry : MeetsO w p tryc (tryPrimeCandSpec w) fun x _ => (x.2.2.1 + 1) * (x.1 + 1)) :
    MeetsO w p f (findPrimeSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)) := by
  obtain ⟨Krl, hKrl⟩ := hrl
  obtain ⟨Ktr, hKtr⟩ := htry
  exact MeetsO.of_meets (findPrime_meets hp hKrl hKtr) ⟨25 * Krl + Ktr + 260, fun _ => le_rfl⟩

/-- Module packaging randomized initialization helpers (callers before callees). -/
def dictCreateMod : Module String :=
  ⟨[("findPrime", fun idx => findPrime (idx "randBits") (idx "tryPrimeCand")),
    ("tryPrimeCand", fun idx => tryPrimeCand (idx "copy") (idx "testPrimeCand")),
    ("testPrimeCand", fun idx => testPrimeCand (idx "computeBarrettMu") (idx "limbsDecompMR")
      (idx "randBits") (idx "mrWitnessTest")),
    ("samplePolyCoeffs", fun idx => samplePolyCoeffs (idx "samplePolyCoeff")),
    ("samplePolyCoeff", fun idx => samplePolyCoeff (idx "randBits") (idx "limbsCmp")
      (idx "copy"))]⟩

end Vizing.Dict
