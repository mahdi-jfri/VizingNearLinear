module

public import Vizing.Dict.ProgArith
import Mathlib.Tactic

/-!
# WordRAM hash evaluation procedures (`ProgHash`)

Deterministic `O(1)`-time (for fixed `M ≤ 24, d ≤ 68`) WordRAM procedures implementing all
hash functions of Proposition 5.6:
1. `mulModBarrett`: `(A * B) % p` in `M` limbs via `limbsMul` + `barrettReduce` (`O(M^2 + 1)`).
2. `polyEvalMod`: Horner evaluation `(∑_{j=0}^{d-1} a_j z^j) % p` in `M` limbs (`O(d * (M^2 + 1))`).
3. `evalMulShift`: `mulShift (mL * b) q a x` via `limbsMul` + `limbsShr` (`O(mL^2 + 1)`).
4. `evalMulShiftPair`: `mulShiftPair (mL * b) q a1 a2 k1 k2` via two `limbsMul` + `limbsAdd` +
   `limbsShr` (`O(mL^2 + 1)`).
5. `rebaseLimbs`: base conversion from `nSrc` base-`2^{bSrc}` limbs to `nDst` base-`2^{bDst}` limbs
   when `bDst < bSrc` (`O(nDst * (nSrc + 1))`).

All procedures are non-recursive and packaged in `dictHashMod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### 1. `mulModBarrett`: `(A * B) % p` in `O(M^2)` steps -/

/-- Compute `(A * B) % p` (`M` limbs each) into `pdst` (`M` limbs), using scratch `ptmp`
of length `8 * M + 4` (`2 * M` for product + `6 * M + 4` for `barrettReduce`). -/
wram_def mulModBarrett (fl mul bar : ℕ) (pa, pb, pp, pmu, pdst, ptmp, M, b) {
  m2 := M + M
  u := fl(ptmp, m2, 0)
  u := mul(pa, pb, ptmp, M, M, b)
  u := bar(ptmp, pp, pmu, pdst, ptmp + m2, M, b)
  return 0
}

def mulModBarrettSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, as, bs, ps, mus, dsts, tmps) args =>
    ⨆ (pa : ℕ) (pb : ℕ) (pp : ℕ) (pmu : ℕ) (pdst : ℕ) (ptmp : ℕ),
      ⌜args = [pa, pb, pp, pmu, pdst, ptmp, ps.length, b] ∧
        1 ≤ ps.length ∧ as.length = ps.length ∧ bs.length = ps.length ∧
        mus.length = ps.length + 1 ∧ dsts.length = ps.length ∧ tmps.length = 8 * ps.length + 4 ∧
        Limbs b as ∧ Limbs b bs ∧ Limbs b ps ∧ Limbs b mus ∧ 1 ≤ b ∧ 2 * b ≤ w ∧
        (2 ^ b) ^ (ps.length - 1) < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) mus = (2 ^ b) ^ (2 * ps.length) / Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list pa as * Assn.list pb bs * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pdst dsts * Assn.list ptmp tmps
  post := fun (b, as, bs, ps, mus, _, _) args v =>
    ⨆ (pa : ℕ) (pb : ℕ) (pp : ℕ) (pmu : ℕ) (pdst : ℕ) (ptmp : ℕ) (res : List ℕ) (tmps' : List ℕ),
      ⌜args = [pa, pb, pp, pmu, pdst, ptmp, ps.length, b] ∧ v = 0 ∧
        res.length = ps.length ∧ tmps'.length = 8 * ps.length + 4 ∧ Limbs b res ∧
        Nat.ofDigits (2 ^ b) res =
          (Nat.ofDigits (2 ^ b) as * Nat.ofDigits (2 ^ b) bs) % Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list pa as * Assn.list pb bs * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pdst res * Assn.list ptmp tmps'

private theorem mulModBarrett_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f fl mul bar Kfl Kmul Kbar : ℕ}
    (hp : p.procs[f]? = some (mulModBarrett fl mul bar))
    (hfl : OMeets (Oracle.priv isPriv) w p fl
      (((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)).toOSpec Unit))
    (hmul : OMeets (Oracle.priv isPriv) w p mul
      (((limbsMulSpec w).withCost fun x _ =>
        Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)).toOSpec Unit))
    (hbar : OMeets (Oracle.priv isPriv) w p bar
      (((barrettReduceSpec w).withCost fun x _ =>
        Kbar * (x.2.2.1.length ^ 2 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((mulModBarrettSpec w).withCost fun x _ =>
        (4 * Kfl + 4 * Kmul + Kbar + 80) * (x.2.2.2.1.length ^ 2 + 1)).toOSpec Unit) := by
  sep_enter ⟨b, as, bs, ps, mus, dsts, tmps⟩
  set M := ps.length
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  sep_step -- m2 := M + M
  sep_apply dict_list_split ptmp (xs := tmps) (h := 2 * M) (by omega)
  sep_step -- fl
  sep_step -- mul
  set prod := mulLimbsAll b as bs
  have hprod_len : prod.length = 2 * M := by
    simp only [prod, mulLimbsAll, (mulAcc_spec h_10 h_6 h_7 bs.length le_rfl).1]; omega
  have hdrop_len : (tmps.drop (2 * M)).length = 6 * M + 4 := by simp; omega
  sep_step -- bar
  sep_apply dict_list_join ptmp (xs := prod) (ys := tmps') (h := 2 * M) hprod_len
  sep_run
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  have hlt1 : (tmps.take (2 * M)).length = 2 * M := by simp; omega
  have hM_eq : ps.length = M := rfl
  rw [hlt1, h_1, h_2, hM_eq]
  clear * - h hM2
  push_cast; nlinarith

theorem mulModBarrett_meetsPriv {w : ℕ} {p : Program} {f fl mul bar Kfl Kmul Kbar : ℕ}
    (hp : p.procs[f]? = some (mulModBarrett fl mul bar))
    (hfl : MeetsPriv w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hmul : MeetsPriv w p mul ((limbsMulSpec w).withCost fun x _ =>
      Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)))
    (hbar : MeetsPriv w p bar ((barrettReduceSpec w).withCost fun x _ =>
      Kbar * (x.2.2.1.length ^ 2 + 1))) :
    MeetsPriv w p f ((mulModBarrettSpec w).withCost fun x _ =>
      (4 * Kfl + 4 * Kmul + Kbar + 80) * (x.2.2.2.1.length ^ 2 + 1)) :=
  fun isPriv => mulModBarrett_omeets isPriv hp (hfl isPriv) (hmul isPriv) (hbar isPriv)

theorem mulModBarrett_meets {w : ℕ} {p : Program} {f fl mul bar Kfl Kmul Kbar : ℕ}
    (hp : p.procs[f]? = some (mulModBarrett fl mul bar))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hmul : Meets w p mul ((limbsMulSpec w).withCost fun x _ =>
      Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)))
    (hbar : Meets w p bar ((barrettReduceSpec w).withCost fun x _ =>
      Kbar * (x.2.2.1.length ^ 2 + 1))) :
    Meets w p f ((mulModBarrettSpec w).withCost fun x _ =>
      (4 * Kfl + 4 * Kmul + Kbar + 80) * (x.2.2.2.1.length ^ 2 + 1)) :=
  meets_iff_omeets_none.mpr <|
    mulModBarrett_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfl)
      (meets_iff_omeets_none.mp hmul) (meets_iff_omeets_none.mp hbar)

theorem mulModBarrett_meetsPrivO {w : ℕ} {p : Program} {f fl mul bar : ℕ}
    (hp : p.procs[f]? = some (mulModBarrett fl mul bar))
    (hfl : MeetsPrivO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hmul : MeetsPrivO w p mul (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1)
    (hbar : MeetsPrivO w p bar (barrettReduceSpec w) fun x _ => x.2.2.1.length ^ 2 + 1) :
    MeetsPrivO w p f (mulModBarrettSpec w) fun x _ => x.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kmul, hKmul⟩ := hmul
  obtain ⟨Kbar, hKbar⟩ := hbar
  exact MeetsPrivO.of_meetsPriv (mulModBarrett_meetsPriv hp hKfl hKmul hKbar)
    ⟨4 * Kfl + 4 * Kmul + Kbar + 80, fun _ => le_rfl⟩

theorem mulModBarrett_meetsO {w : ℕ} {p : Program} {f fl mul bar : ℕ}
    (hp : p.procs[f]? = some (mulModBarrett fl mul bar))
    (hfl : MeetsO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hmul : MeetsO w p mul (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1)
    (hbar : MeetsO w p bar (barrettReduceSpec w) fun x _ => x.2.2.1.length ^ 2 + 1) :
    MeetsO w p f (mulModBarrettSpec w) fun x _ => x.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kmul, hKmul⟩ := hmul
  obtain ⟨Kbar, hKbar⟩ := hbar
  exact MeetsO.of_meets (mulModBarrett_meets hp hKfl hKmul hKbar)
    ⟨4 * Kfl + 4 * Kmul + Kbar + 80, fun _ => le_rfl⟩

/-! ### 2. `hornerStepClean`: one Horner polynomial evaluation step mod `p` -/

/-- One Horner step: replaces `acc` (`M` limbs at `pacc`) with `(acc * z + c) % p`,
where `c` is `M` limbs at `pc`, using `8 * M + 4`-word scratch `ptmp`. -/
wram_def hornerStepClean (fl cp mul add bar : ℕ) (pacc, pz, pc, pp, pmu, ptmp, M, b) {
  m2 := M + M
  t1 := ptmp + m2
  t2 := ptmp + m2 + m2
  u := fl(t1, m2, 0)
  u := mul(pacc, pz, t1, M, M, b)
  u := fl(t2, m2, 0)
  u := cp(pc, t2, M)
  u := add(t1, t2, ptmp, m2, b)
  u := bar(ptmp, pp, pmu, pacc, t1, M, b)
  return 0
}

def hornerStepSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, acc, zs, cs, ps, mus, tmps) args =>
    ⨆ (pacc : ℕ) (pz : ℕ) (pc : ℕ) (pp : ℕ) (pmu : ℕ) (ptmp : ℕ),
      ⌜args = [pacc, pz, pc, pp, pmu, ptmp, ps.length, b] ∧
        1 ≤ ps.length ∧ acc.length = ps.length ∧ zs.length = ps.length ∧ cs.length = ps.length ∧
        mus.length = ps.length + 1 ∧ tmps.length = 8 * ps.length + 4 ∧
        Limbs b acc ∧ Limbs b zs ∧ Limbs b cs ∧ Limbs b ps ∧ Limbs b mus ∧
        1 ≤ b ∧ 2 * b ≤ w ∧
        (2 ^ b) ^ (ps.length - 1) < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) acc < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) zs < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) cs < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) mus = (2 ^ b) ^ (2 * ps.length) / Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list pacc acc * Assn.list pz zs * Assn.list pc cs *
      Assn.list pp ps * Assn.list pmu mus * Assn.list ptmp tmps
  post := fun (b, acc, zs, cs, ps, mus, _) args v =>
    ⨆ (pacc : ℕ) (pz : ℕ) (pc : ℕ) (pp : ℕ) (pmu : ℕ) (ptmp : ℕ)
      (acc' : List ℕ) (tmps' : List ℕ),
      ⌜args = [pacc, pz, pc, pp, pmu, ptmp, ps.length, b] ∧ v = 0 ∧
        acc'.length = ps.length ∧ tmps'.length = 8 * ps.length + 4 ∧ Limbs b acc' ∧
        Nat.ofDigits (2 ^ b) acc' =
          (Nat.ofDigits (2 ^ b) acc * Nat.ofDigits (2 ^ b) zs + Nat.ofDigits (2 ^ b) cs) %
            Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list pacc acc' * Assn.list pz zs * Assn.list pc cs *
      Assn.list pp ps * Assn.list pmu mus * Assn.list ptmp tmps'

private theorem hornerStepClean_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f fl cp mul add bar Kfl Kcp Kmul Kadd Kbar : ℕ}
    (hp : p.procs[f]? = some (hornerStepClean fl cp mul add bar))
    (hfl : OMeets (Oracle.priv isPriv) w p fl
      (((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)).toOSpec Unit))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit))
    (hmul : OMeets (Oracle.priv isPriv) w p mul
      (((limbsMulSpec w).withCost fun x _ =>
        Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)).toOSpec Unit))
    (hadd : OMeets (Oracle.priv isPriv) w p add
      (((limbsAddSpec w).withCost fun x _ => Kadd * (x.2.1.length + 1)).toOSpec Unit))
    (hbar : OMeets (Oracle.priv isPriv) w p bar
      (((barrettReduceSpec w).withCost fun x _ =>
        Kbar * (x.2.2.1.length ^ 2 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((hornerStepSpec w).withCost fun x _ =>
        (8 * Kfl + 4 * Kcp + 4 * Kmul + 4 * Kadd + Kbar + 120) * (x.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit) := by
  sep_enter ⟨b, acc, zs, cs, ps, mus, tmps⟩
  set M := ps.length
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hP_lt : Nat.ofDigits (2 ^ b) ps < (2 ^ b) ^ M := by
    have := ofDigits_lt_pow h_9; rwa [pow_mul] at this
  sep_step; sep_step; sep_step -- m2, t1, t2 (before split, uses `ptmp + 8*M + 4 ≤ 2^w`)
  sep_apply dict_list_split ptmp (xs := tmps) (h := 2 * M) (by omega)
  sep_apply dict_list_split (ptmp + 2 * M) (xs := tmps.drop (2 * M)) (h := 2 * M) (by simp; omega)
  sep_apply dict_list_split (ptmp + 2 * M + 2 * M) (xs := (tmps.drop (2 * M)).drop (2 * M))
    (h := 2 * M) (by simp; omega)
  sep_step -- fl(t1, m2, 0)
  sep_step -- mul(pacc, pz, t1, M, M, b)
  set prod := mulLimbsAll b acc zs
  have hprod_val : Nat.ofDigits (2 ^ b) prod =
      Nat.ofDigits (2 ^ b) acc * Nat.ofDigits (2 ^ b) zs := by assumption
  have hprod_len : prod.length = 2 * M := by
    simp only [prod, mulLimbsAll, (mulAcc_spec h_11 h_6 h_7 zs.length le_rfl).1]; omega
  sep_step -- fl(t2, m2, 0)
  sep_apply dict_list_split (ptmp + 2 * M + 2 * M) (xs := List.replicate (2 * M) 0) (h := M) (by simp; omega)
  sep_step -- cp(pc, t2, M)
  sep_apply dict_list_join (ptmp + 2 * M + 2 * M)
    (xs := cs) (ys := (List.replicate (2 * M) 0).drop M) (h := M) h_3
  have hpad_eq : cs ++ (List.replicate (2 * M) 0).drop M = cs ++ List.replicate M 0 := by
    rw [List.drop_replicate]; congr 2; omega
  sep_apply congrArg (Assn.list (ptmp + 2 * M + 2 * M)) hpad_eq
  have hpad_len : (cs ++ List.replicate M 0).length = 2 * M := by simp; omega
  have hpad_lim : Limbs b (cs ++ List.replicate M 0) := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact h_8 x h1
    · rw [(List.mem_replicate.mp h2).2]; exact Nat.two_pow_pos b
  have hpad_val : Nat.ofDigits (2 ^ b) (cs ++ List.replicate M 0) = Nat.ofDigits (2 ^ b) cs :=
    ofDigits_append_zeros (2 ^ b) cs M
  sep_step -- add(t1, t2, ptmp, m2, b)
  set sumL := addLimbs b prod (cs ++ List.replicate M 0)
  have hadd_eq : Nat.ofDigits (2 ^ b) sumL + addCarry b prod (cs ++ List.replicate M 0) * (2 ^ b) ^ prod.length =
      Nat.ofDigits (2 ^ b) prod + Nat.ofDigits (2 ^ b) (cs ++ List.replicate M 0) := by assumption
  have hsum_len : sumL.length = 2 * M := by simp [sumL, addLimbs, length_carryRun, hprod_len]
  -- Carry is 0 because `acc * z + c ≤ (p - 1)^2 + (p - 1) = p^2 - p < p^2 < B^(2*M)`.
  have hsum_lt : Nat.ofDigits (2 ^ b) acc * Nat.ofDigits (2 ^ b) zs + Nat.ofDigits (2 ^ b) cs <
      (2 ^ b) ^ (2 * M) := by
    have hp1 : Nat.ofDigits (2 ^ b) acc ≤ Nat.ofDigits (2 ^ b) ps - 1 := by omega
    have hp2 : Nat.ofDigits (2 ^ b) zs ≤ Nat.ofDigits (2 ^ b) ps - 1 := by omega
    have hp3 : Nat.ofDigits (2 ^ b) cs ≤ Nat.ofDigits (2 ^ b) ps - 1 := by omega
    have hmul : Nat.ofDigits (2 ^ b) acc * Nat.ofDigits (2 ^ b) zs ≤
        (Nat.ofDigits (2 ^ b) ps - 1) * (Nat.ofDigits (2 ^ b) ps - 1) := Nat.mul_le_mul hp1 hp2
    have hpp : (Nat.ofDigits (2 ^ b) ps - 1) * (Nat.ofDigits (2 ^ b) ps - 1) +
        (Nat.ofDigits (2 ^ b) ps - 1) < Nat.ofDigits (2 ^ b) ps * Nat.ofDigits (2 ^ b) ps := by
      obtain ⟨P, hP⟩ : ∃ P, Nat.ofDigits (2 ^ b) ps = P + 1 :=
        ⟨Nat.ofDigits (2 ^ b) ps - 1, by omega⟩
      rw [hP, Nat.add_sub_cancel]
      have hsq : (P + 1) * (P + 1) = P * P + P + (P + 1) := by ring
      omega
    have hps2 : Nat.ofDigits (2 ^ b) ps * Nat.ofDigits (2 ^ b) ps < (2 ^ b) ^ (2 * M) := by
      rw [show (2 ^ b) ^ (2 * M) = (2 ^ b) ^ M * (2 ^ b) ^ M by rw [← pow_add, two_mul]]
      exact Nat.mul_lt_mul'' hP_lt hP_lt
    omega
  have hcarry0 : addCarry b prod (cs ++ List.replicate M 0) = 0 := by
    rw [hprod_len, hprod_val, hpad_val] at hadd_eq
    by_contra hne
    have h1 : 1 ≤ addCarry b prod (cs ++ List.replicate M 0) := Nat.pos_of_ne_zero hne
    have h2 : (2 ^ b) ^ (2 * M) ≤ addCarry b prod (cs ++ List.replicate M 0) * (2 ^ b) ^ (2 * M) :=
      Nat.le_mul_of_pos_left _ h1
    omega
  have hsum_val : Nat.ofDigits (2 ^ b) sumL =
      Nat.ofDigits (2 ^ b) acc * Nat.ofDigits (2 ^ b) zs + Nat.ofDigits (2 ^ b) cs := by
    rw [hprod_len, hprod_val, hpad_val, hcarry0, zero_mul, add_zero] at hadd_eq; exact hadd_eq
  -- Rejoin `t1 ++ t2 ++ tail` into `6 * M + 4` words at `ptmp + 2 * M` for `barrettReduce`!
  sep_apply dict_list_join (ptmp + 2 * M + 2 * M)
    (xs := cs ++ List.replicate M 0) (ys := ((tmps.drop (2 * M)).drop (2 * M)).drop (2 * M))
    (h := 2 * M) hpad_len
  sep_apply dict_list_join (ptmp + 2 * M)
    (xs := prod) (ys := (cs ++ List.replicate M 0) ++ ((tmps.drop (2 * M)).drop (2 * M)).drop (2 * M))
    (h := 2 * M) hprod_len
  sep_step -- bar(ptmp, pp, pmu, pacc, t1, M, b)
  sep_apply dict_list_join ptmp (xs := sumL) (ys := tmps') (h := 2 * M) hsum_len
  sep_run
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  have hl1 : ((tmps.drop (2 * M)).take (2 * M)).length = 2 * M := by simp; omega
  have hl2 : (((tmps.drop (2 * M)).drop (2 * M)).take (2 * M)).length = 2 * M := by simp; omega
  have hM_eq : ps.length = M := rfl
  rw [hl1, hl2, h_1, h_2, h_3, hprod_len, hM_eq]
  clear * - h hM2
  push_cast; nlinarith

theorem hornerStepClean_meetsPriv {w : ℕ} {p : Program}
    {f fl cp mul add bar Kfl Kcp Kmul Kadd Kbar : ℕ}
    (hp : p.procs[f]? = some (hornerStepClean fl cp mul add bar))
    (hfl : MeetsPriv w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hmul : MeetsPriv w p mul ((limbsMulSpec w).withCost fun x _ =>
      Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)))
    (hadd : MeetsPriv w p add ((limbsAddSpec w).withCost fun x _ => Kadd * (x.2.1.length + 1)))
    (hbar : MeetsPriv w p bar ((barrettReduceSpec w).withCost fun x _ =>
      Kbar * (x.2.2.1.length ^ 2 + 1))) :
    MeetsPriv w p f ((hornerStepSpec w).withCost fun x _ =>
      (8 * Kfl + 4 * Kcp + 4 * Kmul + 4 * Kadd + Kbar + 120) * (x.2.2.2.2.1.length ^ 2 + 1)) :=
  fun isPriv => hornerStepClean_omeets isPriv hp (hfl isPriv) (hcp isPriv) (hmul isPriv)
    (hadd isPriv) (hbar isPriv)

theorem hornerStepClean_meets {w : ℕ} {p : Program}
    {f fl cp mul add bar Kfl Kcp Kmul Kadd Kbar : ℕ}
    (hp : p.procs[f]? = some (hornerStepClean fl cp mul add bar))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hmul : Meets w p mul ((limbsMulSpec w).withCost fun x _ =>
      Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)))
    (hadd : Meets w p add ((limbsAddSpec w).withCost fun x _ => Kadd * (x.2.1.length + 1)))
    (hbar : Meets w p bar ((barrettReduceSpec w).withCost fun x _ =>
      Kbar * (x.2.2.1.length ^ 2 + 1))) :
    Meets w p f ((hornerStepSpec w).withCost fun x _ =>
      (8 * Kfl + 4 * Kcp + 4 * Kmul + 4 * Kadd + Kbar + 120) * (x.2.2.2.2.1.length ^ 2 + 1)) :=
  meets_iff_omeets_none.mpr <|
    hornerStepClean_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfl)
      (meets_iff_omeets_none.mp hcp) (meets_iff_omeets_none.mp hmul)
      (meets_iff_omeets_none.mp hadd) (meets_iff_omeets_none.mp hbar)

theorem hornerStepClean_meetsPrivO {w : ℕ} {p : Program} {f fl cp mul add bar : ℕ}
    (hp : p.procs[f]? = some (hornerStepClean fl cp mul add bar))
    (hfl : MeetsPrivO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hmul : MeetsPrivO w p mul (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1)
    (hadd : MeetsPrivO w p add (limbsAddSpec w) fun x _ => x.2.1.length + 1)
    (hbar : MeetsPrivO w p bar (barrettReduceSpec w) fun x _ => x.2.2.1.length ^ 2 + 1) :
    MeetsPrivO w p f (hornerStepSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Kmul, hKmul⟩ := hmul
  obtain ⟨Kadd, hKadd⟩ := hadd
  obtain ⟨Kbar, hKbar⟩ := hbar
  exact MeetsPrivO.of_meetsPriv (hornerStepClean_meetsPriv hp hKfl hKcp hKmul hKadd hKbar)
    ⟨8 * Kfl + 4 * Kcp + 4 * Kmul + 4 * Kadd + Kbar + 120, fun _ => le_rfl⟩

theorem hornerStepClean_meetsO {w : ℕ} {p : Program} {f fl cp mul add bar : ℕ}
    (hp : p.procs[f]? = some (hornerStepClean fl cp mul add bar))
    (hfl : MeetsO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hmul : MeetsO w p mul (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1)
    (hadd : MeetsO w p add (limbsAddSpec w) fun x _ => x.2.1.length + 1)
    (hbar : MeetsO w p bar (barrettReduceSpec w) fun x _ => x.2.2.1.length ^ 2 + 1) :
    MeetsO w p f (hornerStepSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Kmul, hKmul⟩ := hmul
  obtain ⟨Kadd, hKadd⟩ := hadd
  obtain ⟨Kbar, hKbar⟩ := hbar
  exact MeetsO.of_meets (hornerStepClean_meets hp hKfl hKcp hKmul hKadd hKbar)
    ⟨8 * Kfl + 4 * Kcp + 4 * Kmul + 4 * Kadd + Kbar + 120, fun _ => le_rfl⟩

/-! ### 3. `evalMulShift` and `evalMulShiftPair`: 2-universal multiply-shift -/

/-- Compute `mulShift (mL * b) (2 * mL * b - sh) a x` in `2 * mL` limbs at `pdst`,
using `3 * mL`-word scratch `ptmp` (`a` has `2 * mL` limbs, `x` has `mL` limbs). -/
wram_def evalMulShift (fl mul shr : ℕ) (pa, px, pdst, ptmp, mL, sh, b) {
  m2 := mL + mL
  m3 := m2 + mL
  u := fl(ptmp, m3, 0)
  u := mul(pa, px, ptmp, m2, mL, b)
  u := shr(ptmp, pdst, m2, sh, b)
  return 0
}

def evalMulShiftSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, sh, as, xs, dsts, tmps) args =>
    ⨆ (pa : ℕ) (px : ℕ) (pdst : ℕ) (ptmp : ℕ),
      ⌜args = [pa, px, pdst, ptmp, xs.length, sh, b] ∧
        1 ≤ xs.length ∧ 3 * xs.length < 2 ^ w ∧ as.length = 2 * xs.length ∧ dsts.length = 2 * xs.length ∧
        tmps.length = 3 * xs.length ∧ Limbs b as ∧ Limbs b xs ∧ 1 ≤ b ∧ 2 * b ≤ w ∧
        sh ≤ 2 * xs.length * b⌝ *
      Assn.list pa as * Assn.list px xs * Assn.list pdst dsts * Assn.list ptmp tmps
  post := fun (b, sh, as, xs, _, _) args v =>
    ⨆ (pa : ℕ) (px : ℕ) (pdst : ℕ) (ptmp : ℕ) (res : List ℕ) (tmps' : List ℕ),
      ⌜args = [pa, px, pdst, ptmp, xs.length, sh, b] ∧ v = 0 ∧
        res.length = 2 * xs.length ∧ tmps'.length = 3 * xs.length ∧ Limbs b res ∧
        Nat.ofDigits (2 ^ b) res =
          ((Nat.ofDigits (2 ^ b) as * Nat.ofDigits (2 ^ b) xs) % 2 ^ (2 * (xs.length * b))) /
            2 ^ sh⌝ *
      Assn.list pa as * Assn.list px xs * Assn.list pdst res * Assn.list ptmp tmps'

/-- Helper: taking the low `k` limbs of `xs` computes `Nat.ofDigits (2^b) xs % 2^(b * k)`. -/
theorem ofDigits_take_eq_mod {b k : ℕ} {xs : List ℕ} (hxs : Limbs b xs) (hk : k ≤ xs.length) :
    Nat.ofDigits (2 ^ b) (xs.take k) = Nat.ofDigits (2 ^ b) xs % 2 ^ (b * k) := by
  have hlt : Nat.ofDigits (2 ^ b) (xs.take k) < 2 ^ (b * k) := by
    have h1 := ofDigits_lt_pow (b := b) (xs := xs.take k)
      (fun x hx => hxs x (List.mem_of_mem_take hx))
    rwa [List.length_take, Nat.min_eq_left hk] at h1
  conv_rhs => rw [← List.take_append_drop k xs]
  rw [Nat.ofDigits_append, List.length_take, Nat.min_eq_left hk, ← pow_mul,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem evalMulShift_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f fl mul shr Kfl Kmul Kshr : ℕ}
    (hp : p.procs[f]? = some (evalMulShift fl mul shr))
    (hfl : OMeets (Oracle.priv isPriv) w p fl
      (((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)).toOSpec Unit))
    (hmul : OMeets (Oracle.priv isPriv) w p mul
      (((limbsMulSpec w).withCost fun x _ =>
        Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)).toOSpec Unit))
    (hshr : OMeets (Oracle.priv isPriv) w p shr
      (((limbsShrSpec w).withCost fun x _ => Kshr * (x.2.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((evalMulShiftSpec w).withCost fun x _ =>
        (4 * Kfl + 4 * Kmul + 4 * Kshr + 80) * (x.2.2.2.1.length ^ 2 + 1)).toOSpec Unit) := by
  sep_enter ⟨b, sh, as, xs, dsts, tmps⟩
  set mL := xs.length
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  sep_step; sep_step -- m2, m3
  sep_step -- fl
  sep_step -- mul
  set prod := mulLimbsAll b as xs
  have hprod_lim : Limbs b prod := by assumption
  have hprod_val : Nat.ofDigits (2 ^ b) prod =
      Nat.ofDigits (2 ^ b) as * Nat.ofDigits (2 ^ b) xs := by assumption
  have hprod_len : prod.length = 3 * mL := by
    simp only [prod, mulLimbsAll, (mulAcc_spec h_7 h_5 h_6 xs.length le_rfl).1]; omega
  sep_apply dict_list_split ptmp (xs := prod) (h := 2 * mL) (by omega)
  have hlo_len : (prod.take (2 * mL)).length = 2 * mL := by simp; omega
  have hlo_lim : Limbs b (prod.take (2 * mL)) := fun x hx => hprod_lim x (List.mem_of_mem_take hx)
  sep_step -- shr
  have hshr_val :
      Nat.ofDigits (2 ^ b) (toLimbs b (prod.take (2 * mL)).length
        (Nat.ofDigits (2 ^ b) (prod.take (2 * mL)) >>> sh)) =
      Nat.ofDigits (2 ^ b) (prod.take (2 * mL)) >>> sh := by assumption
  sep_apply dict_list_join ptmp (xs := prod.take (2 * mL)) (ys := prod.drop (2 * mL))
    (h := 2 * mL) hlo_len
  sep_run
  · have hm2 : mL ≤ mL ^ 2 := Nat.le_self_pow (by norm_num) mL
    have hmL : xs.length = mL := rfl
    rw [h_4, h_2, hlo_len, hmL]
    clear * - h hm2
    push_cast; nlinarith
  · rw [hshr_val, Nat.shiftRight_eq_div_pow, ofDigits_take_eq_mod hprod_lim (by omega), hprod_val]
    congr 2; ring

theorem evalMulShift_meetsPriv {w : ℕ} {p : Program} {f fl mul shr Kfl Kmul Kshr : ℕ}
    (hp : p.procs[f]? = some (evalMulShift fl mul shr))
    (hfl : MeetsPriv w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hmul : MeetsPriv w p mul ((limbsMulSpec w).withCost fun x _ =>
      Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)))
    (hshr : MeetsPriv w p shr ((limbsShrSpec w).withCost fun x _ => Kshr * (x.2.1.length + 1))) :
    MeetsPriv w p f ((evalMulShiftSpec w).withCost fun x _ =>
      (4 * Kfl + 4 * Kmul + 4 * Kshr + 80) * (x.2.2.2.1.length ^ 2 + 1)) :=
  fun isPriv => evalMulShift_omeets isPriv hp (hfl isPriv) (hmul isPriv) (hshr isPriv)

theorem evalMulShift_meets {w : ℕ} {p : Program} {f fl mul shr Kfl Kmul Kshr : ℕ}
    (hp : p.procs[f]? = some (evalMulShift fl mul shr))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hmul : Meets w p mul ((limbsMulSpec w).withCost fun x _ =>
      Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)))
    (hshr : Meets w p shr ((limbsShrSpec w).withCost fun x _ => Kshr * (x.2.1.length + 1))) :
    Meets w p f ((evalMulShiftSpec w).withCost fun x _ =>
      (4 * Kfl + 4 * Kmul + 4 * Kshr + 80) * (x.2.2.2.1.length ^ 2 + 1)) :=
  meets_iff_omeets_none.mpr <|
    evalMulShift_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfl)
      (meets_iff_omeets_none.mp hmul) (meets_iff_omeets_none.mp hshr)

theorem evalMulShift_meetsPrivO {w : ℕ} {p : Program} {f fl mul shr : ℕ}
    (hp : p.procs[f]? = some (evalMulShift fl mul shr))
    (hfl : MeetsPrivO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hmul : MeetsPrivO w p mul (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1)
    (hshr : MeetsPrivO w p shr (limbsShrSpec w) fun x _ => x.2.1.length + 1) :
    MeetsPrivO w p f (evalMulShiftSpec w) fun x _ => x.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kmul, hKmul⟩ := hmul
  obtain ⟨Kshr, hKshr⟩ := hshr
  exact MeetsPrivO.of_meetsPriv (evalMulShift_meetsPriv hp hKfl hKmul hKshr)
    ⟨4 * Kfl + 4 * Kmul + 4 * Kshr + 80, fun _ => le_rfl⟩

theorem evalMulShift_meetsO {w : ℕ} {p : Program} {f fl mul shr : ℕ}
    (hp : p.procs[f]? = some (evalMulShift fl mul shr))
    (hfl : MeetsO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hmul : MeetsO w p mul (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1)
    (hshr : MeetsO w p shr (limbsShrSpec w) fun x _ => x.2.1.length + 1) :
    MeetsO w p f (evalMulShiftSpec w) fun x _ => x.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kmul, hKmul⟩ := hmul
  obtain ⟨Kshr, hKshr⟩ := hshr
  exact MeetsO.of_meets (evalMulShift_meets hp hKfl hKmul hKshr)
    ⟨4 * Kfl + 4 * Kmul + 4 * Kshr + 80, fun _ => le_rfl⟩

/-- Compute `mulShiftPair (mL * b) (2 * mL * b - sh) a1 a2 k1 k2` in `2 * mL` limbs at `pdst`,
using `8 * mL`-word scratch `ptmp` (`3*mL` for `a1*k1`, `3*mL` for `a2*k2`, `2*mL` for sum). -/
wram_def evalMulShiftPair (fl mul add shr : ℕ) (pa1, pa2, pk1, pk2, pdst, ptmp, mL, sh, b) {
  m2 := mL + mL
  m3 := m2 + mL
  t2 := ptmp + m3
  t3 := ptmp + m3 + m3
  u := fl(ptmp, m3, 0)
  u := mul(pa1, pk1, ptmp, m2, mL, b)
  u := fl(t2, m3, 0)
  u := mul(pa2, pk2, t2, m2, mL, b)
  u := add(ptmp, t2, t3, m2, b)
  u := shr(t3, pdst, m2, sh, b)
  return 0
}

def evalMulShiftPairSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, sh, a1s, a2s, k1s, k2s, dsts, tmps) args =>
    ⨆ (pa1 : ℕ) (pa2 : ℕ) (pk1 : ℕ) (pk2 : ℕ) (pdst : ℕ) (ptmp : ℕ),
      ⌜args = [pa1, pa2, pk1, pk2, pdst, ptmp, k1s.length, sh, b] ∧
        1 ≤ k1s.length ∧ k2s.length = k1s.length ∧ a1s.length = 2 * k1s.length ∧
        a2s.length = 2 * k1s.length ∧ dsts.length = 2 * k1s.length ∧ tmps.length = 8 * k1s.length ∧
        Limbs b a1s ∧ Limbs b a2s ∧ Limbs b k1s ∧ Limbs b k2s ∧ 1 ≤ b ∧ 2 * b ≤ w ∧
        sh ≤ 2 * k1s.length * b⌝ *
      Assn.list pa1 a1s * Assn.list pa2 a2s * Assn.list pk1 k1s * Assn.list pk2 k2s *
      Assn.list pdst dsts * Assn.list ptmp tmps
  post := fun (b, sh, a1s, a2s, k1s, k2s, _, _) args v =>
    ⨆ (pa1 : ℕ) (pa2 : ℕ) (pk1 : ℕ) (pk2 : ℕ) (pdst : ℕ) (ptmp : ℕ)
      (res : List ℕ) (tmps' : List ℕ),
      ⌜args = [pa1, pa2, pk1, pk2, pdst, ptmp, k1s.length, sh, b] ∧ v = 0 ∧
        res.length = 2 * k1s.length ∧ tmps'.length = 8 * k1s.length ∧ Limbs b res ∧
        Nat.ofDigits (2 ^ b) res =
          ((Nat.ofDigits (2 ^ b) a1s * Nat.ofDigits (2 ^ b) k1s +
            Nat.ofDigits (2 ^ b) a2s * Nat.ofDigits (2 ^ b) k2s) %
              2 ^ (2 * (k1s.length * b))) / 2 ^ sh⌝ *
      Assn.list pa1 a1s * Assn.list pa2 a2s * Assn.list pk1 k1s * Assn.list pk2 k2s *
      Assn.list pdst res * Assn.list ptmp tmps'

private theorem evalMulShiftPair_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f fl mul add shr Kfl Kmul Kadd Kshr : ℕ}
    (hp : p.procs[f]? = some (evalMulShiftPair fl mul add shr))
    (hfl : OMeets (Oracle.priv isPriv) w p fl
      (((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)).toOSpec Unit))
    (hmul : OMeets (Oracle.priv isPriv) w p mul
      (((limbsMulSpec w).withCost fun x _ =>
        Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)).toOSpec Unit))
    (hadd : OMeets (Oracle.priv isPriv) w p add
      (((limbsAddSpec w).withCost fun x _ => Kadd * (x.2.1.length + 1)).toOSpec Unit))
    (hshr : OMeets (Oracle.priv isPriv) w p shr
      (((limbsShrSpec w).withCost fun x _ => Kshr * (x.2.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((evalMulShiftPairSpec w).withCost fun x _ =>
        (8 * Kfl + 8 * Kmul + 4 * Kadd + 4 * Kshr + 120) * (x.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit) := by
  sep_enter ⟨b, sh, a1s, a2s, k1s, k2s, dsts, tmps⟩
  set mL := k1s.length
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  sep_step; sep_step; sep_step; sep_step -- m2, m3, t2, t3
  sep_apply dict_list_split ptmp (xs := tmps) (h := 3 * mL) (by omega)
  sep_apply dict_list_split (ptmp + 3 * mL) (xs := tmps.drop (3 * mL)) (h := 3 * mL) (by simp; omega)
  sep_step -- fl(ptmp, m3, 0)
  sep_step -- mul(pa1, pk1, ptmp, m2, mL, b)
  sep_step -- fl(t2, m3, 0)
  sep_step -- mul(pa2, pk2, t2, m2, mL, b)
  set p1 := mulLimbsAll b a1s k1s
  set p2 := mulLimbsAll b a2s k2s
  have hp1_lim : Limbs b p1 := by assumption
  have hp1_val : Nat.ofDigits (2 ^ b) p1 = Nat.ofDigits (2 ^ b) a1s * Nat.ofDigits (2 ^ b) k1s := by assumption
  have hp2_lim : Limbs b p2 := by assumption
  have hp2_val : Nat.ofDigits (2 ^ b) p2 = Nat.ofDigits (2 ^ b) a2s * Nat.ofDigits (2 ^ b) k2s := by assumption
  have hp1_len : p1.length = 3 * mL := by
    simp only [p1, mulLimbsAll, (mulAcc_spec h_10 h_6 h_8 k1s.length le_rfl).1]; omega
  have hp2_len : p2.length = 3 * mL := by
    simp only [p2, mulLimbsAll, (mulAcc_spec h_10 h_7 h_9 k2s.length le_rfl).1]; omega
  sep_apply dict_list_split ptmp (xs := p1) (h := 2 * mL) (by omega)
  sep_apply dict_list_split (ptmp + 3 * mL) (xs := p2) (h := 2 * mL) (by omega)
  have h1_len : (p1.take (2 * mL)).length = 2 * mL := by simp; omega
  have h2_len : (p2.take (2 * mL)).length = 2 * mL := by simp; omega
  have h1_lim : Limbs b (p1.take (2 * mL)) := fun x hx => hp1_lim x (List.mem_of_mem_take hx)
  have h2_lim : Limbs b (p2.take (2 * mL)) := fun x hx => hp2_lim x (List.mem_of_mem_take hx)
  sep_step -- add(ptmp, t2, t3, m2, b)
  set sL := addLimbs b (p1.take (2 * mL)) (p2.take (2 * mL))
  have hsL_lim : Limbs b sL := by assumption
  have hsL_add : Nat.ofDigits (2 ^ b) sL + addCarry b (p1.take (2 * mL)) (p2.take (2 * mL)) *
      (2 ^ b) ^ (p1.take (2 * mL)).length =
      Nat.ofDigits (2 ^ b) (p1.take (2 * mL)) + Nat.ofDigits (2 ^ b) (p2.take (2 * mL)) := by assumption
  have hsL_len : sL.length = 2 * mL := by simp [sL, addLimbs, length_carryRun, h1_len]
  sep_step -- shr(t3, pdst, m2, sh, b)
  have hshr_val :
      Nat.ofDigits (2 ^ b) (toLimbs b sL.length (Nat.ofDigits (2 ^ b) sL >>> sh)) =
      Nat.ofDigits (2 ^ b) sL >>> sh := by assumption
  sep_apply dict_list_join ptmp (xs := p1.take (2 * mL)) (ys := p1.drop (2 * mL)) (h := 2 * mL) h1_len
  sep_apply dict_list_join (ptmp + 3 * mL) (xs := p2.take (2 * mL)) (ys := p2.drop (2 * mL))
    (h := 2 * mL) h2_len
  sep_apply dict_list_join (ptmp + 3 * mL)
    (xs := p2.take (2 * mL) ++ p2.drop (2 * mL)) (ys := sL) (h := 3 * mL) (by simp [hp2_len])
  sep_apply dict_list_join ptmp
    (xs := p1.take (2 * mL) ++ p1.drop (2 * mL))
    (ys := (p2.take (2 * mL) ++ p2.drop (2 * mL)) ++ sL) (h := 3 * mL) (by simp [hp1_len])
  have hsL_val : Nat.ofDigits (2 ^ b) sL =
      (Nat.ofDigits (2 ^ b) a1s * Nat.ofDigits (2 ^ b) k1s +
        Nat.ofDigits (2 ^ b) a2s * Nat.ofDigits (2 ^ b) k2s) % 2 ^ (2 * (mL * b)) := by
    have hlt_sL : Nat.ofDigits (2 ^ b) sL < 2 ^ (2 * (mL * b)) := by
      have := ofDigits_lt_pow hsL_lim; rw [hsL_len] at this
      rwa [show b * (2 * mL) = 2 * (mL * b) by ring] at this
    have hmod_eq : (Nat.ofDigits (2 ^ b) sL + addCarry b (p1.take (2 * mL)) (p2.take (2 * mL)) *
        2 ^ (2 * (mL * b))) % 2 ^ (2 * (mL * b)) = Nat.ofDigits (2 ^ b) sL := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_sL]
    rw [← hmod_eq]
    rw [show (2 ^ b) ^ (p1.take (2 * mL)).length = 2 ^ (2 * (mL * b)) by
      rw [h1_len, ← pow_mul]; congr 1; ring] at hsL_add
    rw [hsL_add, ofDigits_take_eq_mod hp1_lim (by omega), ofDigits_take_eq_mod hp2_lim (by omega),
      hp1_val, hp2_val, show b * (2 * mL) = 2 * (mL * b) by ring, Nat.add_mod, Nat.mod_mod, Nat.mod_mod,
      ← Nat.add_mod]
  sep_run
  · have hm2 : mL ≤ mL ^ 2 := Nat.le_self_pow (by norm_num) mL
    have hmL : k1s.length = mL := rfl
    have ht1 : (tmps.take (3 * mL)).length = 3 * mL := by simp; omega
    have ht2 : ((tmps.drop (3 * mL)).take (3 * mL)).length = 3 * mL := by simp; omega
    rw [ht1, ht2, h_2, h_3, h_1, h1_len, hsL_len, hmL]
    clear * - h hm2
    push_cast; nlinarith
  · rw [hshr_val, Nat.shiftRight_eq_div_pow, hsL_val]

theorem evalMulShiftPair_meetsPriv {w : ℕ} {p : Program}
    {f fl mul add shr Kfl Kmul Kadd Kshr : ℕ}
    (hp : p.procs[f]? = some (evalMulShiftPair fl mul add shr))
    (hfl : MeetsPriv w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hmul : MeetsPriv w p mul ((limbsMulSpec w).withCost fun x _ =>
      Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)))
    (hadd : MeetsPriv w p add ((limbsAddSpec w).withCost fun x _ => Kadd * (x.2.1.length + 1)))
    (hshr : MeetsPriv w p shr ((limbsShrSpec w).withCost fun x _ => Kshr * (x.2.1.length + 1))) :
    MeetsPriv w p f ((evalMulShiftPairSpec w).withCost fun x _ =>
      (8 * Kfl + 8 * Kmul + 4 * Kadd + 4 * Kshr + 120) * (x.2.2.2.2.1.length ^ 2 + 1)) :=
  fun isPriv => evalMulShiftPair_omeets isPriv hp (hfl isPriv) (hmul isPriv) (hadd isPriv) (hshr isPriv)

theorem evalMulShiftPair_meets {w : ℕ} {p : Program}
    {f fl mul add shr Kfl Kmul Kadd Kshr : ℕ}
    (hp : p.procs[f]? = some (evalMulShiftPair fl mul add shr))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hmul : Meets w p mul ((limbsMulSpec w).withCost fun x _ =>
      Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)))
    (hadd : Meets w p add ((limbsAddSpec w).withCost fun x _ => Kadd * (x.2.1.length + 1)))
    (hshr : Meets w p shr ((limbsShrSpec w).withCost fun x _ => Kshr * (x.2.1.length + 1))) :
    Meets w p f ((evalMulShiftPairSpec w).withCost fun x _ =>
      (8 * Kfl + 8 * Kmul + 4 * Kadd + 4 * Kshr + 120) * (x.2.2.2.2.1.length ^ 2 + 1)) :=
  meets_iff_omeets_none.mpr <|
    evalMulShiftPair_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfl)
      (meets_iff_omeets_none.mp hmul) (meets_iff_omeets_none.mp hadd)
      (meets_iff_omeets_none.mp hshr)

theorem evalMulShiftPair_meetsPrivO {w : ℕ} {p : Program} {f fl mul add shr : ℕ}
    (hp : p.procs[f]? = some (evalMulShiftPair fl mul add shr))
    (hfl : MeetsPrivO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hmul : MeetsPrivO w p mul (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1)
    (hadd : MeetsPrivO w p add (limbsAddSpec w) fun x _ => x.2.1.length + 1)
    (hshr : MeetsPrivO w p shr (limbsShrSpec w) fun x _ => x.2.1.length + 1) :
    MeetsPrivO w p f (evalMulShiftPairSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kmul, hKmul⟩ := hmul
  obtain ⟨Kadd, hKadd⟩ := hadd
  obtain ⟨Kshr, hKshr⟩ := hshr
  exact MeetsPrivO.of_meetsPriv (evalMulShiftPair_meetsPriv hp hKfl hKmul hKadd hKshr)
    ⟨8 * Kfl + 8 * Kmul + 4 * Kadd + 4 * Kshr + 120, fun _ => le_rfl⟩

theorem evalMulShiftPair_meetsO {w : ℕ} {p : Program} {f fl mul add shr : ℕ}
    (hp : p.procs[f]? = some (evalMulShiftPair fl mul add shr))
    (hfl : MeetsO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hmul : MeetsO w p mul (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1)
    (hadd : MeetsO w p add (limbsAddSpec w) fun x _ => x.2.1.length + 1)
    (hshr : MeetsO w p shr (limbsShrSpec w) fun x _ => x.2.1.length + 1) :
    MeetsO w p f (evalMulShiftPairSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kmul, hKmul⟩ := hmul
  obtain ⟨Kadd, hKadd⟩ := hadd
  obtain ⟨Kshr, hKshr⟩ := hshr
  exact MeetsO.of_meets (evalMulShiftPair_meets hp hKfl hKmul hKadd hKshr)
    ⟨8 * Kfl + 8 * Kmul + 4 * Kadd + 4 * Kshr + 120, fun _ => le_rfl⟩

/-- Module packaging hash-evaluation primitives (callers before callees). -/
def dictHashMod : Module String :=
  ⟨[("mulModBarrett", fun idx => mulModBarrett (idx "fill") (idx "limbsMul") (idx "barrettReduce")),
    ("hornerStepClean", fun idx => hornerStepClean (idx "fill") (idx "copy") (idx "limbsMul")
      (idx "limbsAdd") (idx "barrettReduce")),
    ("evalMulShift", fun idx => evalMulShift (idx "fill") (idx "limbsMul") (idx "limbsShr")),
    ("evalMulShiftPair", fun idx => evalMulShiftPair (idx "fill") (idx "limbsMul") (idx "limbsAdd")
      (idx "limbsShr"))]⟩

end Vizing.Dict
