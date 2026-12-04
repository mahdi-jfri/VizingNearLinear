module

public import Vizing.Dict.ProgHash
public import Vizing.Dict.PrimeMath
import Mathlib.Tactic

/-!
# WordRAM polynomial evaluation and Miller–Rabin witness test (`ProgPrime`)

Deterministic multi-precision procedures built on `ProgHash`:
1. `polyEvalMod`: Horner evaluation `(∑_{j=0}^{d-1} a_j z^j) % p` in `O(d * (M^2 + 1))` steps.
2. `modPowBarrett`: square-and-multiply modular exponentiation `a ^ e % n` in
   `O(b * M * (M^2 + 1))` steps via `mulModBarrett`.
3. `mrWitnessTest`: single-witness Miller–Rabin strong pseudoprime test, returning `1` iff
   `a = 0 ∨ n ≤ a ∨ mrPass n a`, in `O((b * M + s_mr) * (M^2 + 1))` steps.

All procedures are non-recursive and packaged in `dictPrimeMod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### 1. `polyEvalMod`: Horner evaluation `(∑_{j=0}^{d-1} a_j z^j) % p` -/

/-- Exact Horner evaluation in `ℕ`: `hornerVal p z cs` computes
`(∑_{j=0}^{cs.length - 1} cs[j] * z^j) % p`. -/
def hornerVal (p z : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest => (hornerVal p z rest * z + c) % p

theorem hornerVal_eq_polyEval {p d : ℕ} [Fact p.Prime] (a : Fin d → ZMod p) (z : ℕ) :
    hornerVal p z (List.ofFn fun i : Fin d => (a i).val) = (polyEval a (z : ZMod p)).val := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  suffices h : ∀ (m : ℕ) (cs : Fin m → ZMod p),
      (hornerVal p z (List.ofFn fun i : Fin m => (cs i).val) : ZMod p) =
        polyEval cs (z : ZMod p) by
    have hlt : hornerVal p z (List.ofFn fun i : Fin d => (a i).val) < p := by
      cases d with
      | zero => simpa [hornerVal] using hp_pos
      | succ d' => simp only [List.ofFn_succ, hornerVal]; exact Nat.mod_lt _ hp_pos
    have hcast := h d a
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
  intro m
  induction m with
  | zero => intro cs; simp [hornerVal, polyEval]
  | succ m ih =>
    intro cs
    rw [List.ofFn_succ, hornerVal, ZMod.natCast_mod]
    push_cast
    rw [ih (fun i => cs i.succ), ZMod.natCast_zmod_val]
    unfold polyEval
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, add_comm]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ]; ring

/-- Evaluate a degree-`< d` polynomial with `d` coefficients of `M` limbs each stored contiguously
at `pcoeffs` (total `d * M` words) at `pz` (`M` limbs) modulo `pp` (`M` limbs), storing the
`M`-limb result at `pdst`, using `8 * M + 4`-word scratch `ptmp`. -/
wram_def polyEvalMod (fl hstep : ℕ) (pcoeffs, pz, pp, pmu, pdst, ptmp, d, M, b) {
  u := fl(pdst, M, 0)
  j := d
  while j {
    j := j - 1
    u := hstep(pdst, pz, pcoeffs + j * M, pp, pmu, ptmp, M, b)
    u := 0
  }
  return 0
}

/-- Flatten `d` `M`-limb blocks `cs : List (List ℕ)` into one list of length `d * M`. -/
def coeffTable (cs : List (List ℕ)) : List ℕ := cs.flatten

theorem coeffTable_length {M : ℕ} {cs : List (List ℕ)} (h : ∀ c ∈ cs, c.length = M) :
    (coeffTable cs).length = cs.length * M := by
  induction cs with
  | nil => simp [coeffTable]
  | cons c rest ih =>
    simp only [coeffTable, List.flatten_cons, List.length_append, List.length_cons]
    change c.length + (coeffTable rest).length = (rest.length + 1) * M
    rw [h c (by simp), ih (fun x hx => h x (by simp [hx]))]; ring

theorem assn_coeffTable_split {M : ℕ} (a : ℕ) {cs : List (List ℕ)} (h : ∀ c ∈ cs, c.length = M)
    {j : ℕ} (hj : j < cs.length) :
    Assn.list a (coeffTable cs) =
      Assn.list a (coeffTable (cs.take j)) *
      Assn.list (a + j * M) cs[j] *
      Assn.list (a + j * M + M) (coeffTable (cs.drop (j + 1))) := by
  have htake : (coeffTable (cs.take j)).length = j * M := by
    rw [coeffTable_length (fun c hc => h c (List.mem_of_mem_take hc)),
      List.length_take, Nat.min_eq_left hj.le]
  have hcj : cs[j].length = M := h cs[j] (List.getElem_mem hj)
  have hflat : coeffTable cs =
      coeffTable (cs.take j) ++ cs[j] ++ coeffTable (cs.drop (j + 1)) := by
    unfold coeffTable
    have hsplit : cs = cs.take j ++ [cs[j]] ++ cs.drop (j + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj,
        List.take_append_drop]
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_append, List.flatten_singleton]
  rw [hflat, Assn.list_append, Assn.list_append, List.length_append, htake, hcj, ← add_assoc]

def polyEvalModSpec (w : ℕ) :
    Spec (ℕ × List (List ℕ) × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, cs, zs, ps, mus, dsts, tmps) args =>
    ⨆ (pcoeffs : ℕ) (pz : ℕ) (pp : ℕ) (pmu : ℕ) (pdst : ℕ) (ptmp : ℕ),
      ⌜args = [pcoeffs, pz, pp, pmu, pdst, ptmp, cs.length, ps.length, b] ∧
        1 ≤ ps.length ∧ zs.length = ps.length ∧ mus.length = ps.length + 1 ∧
        dsts.length = ps.length ∧ tmps.length = 8 * ps.length + 4 ∧
        (∀ c ∈ cs, c.length = ps.length ∧ Limbs b c ∧
          Nat.ofDigits (2 ^ b) c < Nat.ofDigits (2 ^ b) ps) ∧
        Limbs b zs ∧ Limbs b ps ∧ Limbs b mus ∧ 1 ≤ b ∧ 2 * b ≤ w ∧
        (2 ^ b) ^ (ps.length - 1) < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) zs < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) mus = (2 ^ b) ^ (2 * ps.length) / Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list pcoeffs (coeffTable cs) * Assn.list pz zs * Assn.list pp ps *
      Assn.list pmu mus * Assn.list pdst dsts * Assn.list ptmp tmps
  post := fun (b, cs, zs, ps, mus, _, _) args v =>
    ⨆ (pcoeffs : ℕ) (pz : ℕ) (pp : ℕ) (pmu : ℕ) (pdst : ℕ) (ptmp : ℕ)
      (res : List ℕ) (tmps' : List ℕ),
      ⌜args = [pcoeffs, pz, pp, pmu, pdst, ptmp, cs.length, ps.length, b] ∧ v = 0 ∧
        res.length = ps.length ∧ tmps'.length = 8 * ps.length + 4 ∧ Limbs b res ∧
        Nat.ofDigits (2 ^ b) res =
          hornerVal (Nat.ofDigits (2 ^ b) ps) (Nat.ofDigits (2 ^ b) zs)
            (cs.map (Nat.ofDigits (2 ^ b)))⌝ *
      Assn.list pcoeffs (coeffTable cs) * Assn.list pz zs * Assn.list pp ps *
      Assn.list pmu mus * Assn.list pdst res * Assn.list ptmp tmps'

private theorem polyEvalMod_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f fl hstep Kfl Khs : ℕ}
    (hp : p.procs[f]? = some (polyEvalMod fl hstep))
    (hfl : OMeets (Oracle.priv isPriv) w p fl
      (((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)).toOSpec Unit))
    (hhs : OMeets (Oracle.priv isPriv) w p hstep
      (((hornerStepSpec w).withCost fun x _ =>
        Khs * (x.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((polyEvalModSpec w).withCost fun x _ =>
        (Kfl + Khs + 60) * ((x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))).toOSpec Unit) := by
  sep_enter ⟨b, cs, zs, ps, mus, dsts, tmps⟩
  set M := ps.length
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hP_pos : 0 < Nat.ofDigits (2 ^ b) ps := lt_of_le_of_lt (Nat.zero_le _) h_11
  have hcs_len : ∀ c ∈ cs, c.length = M := fun c hc => (h_5 c hc).1
  have hct_len : (coeffTable cs).length = cs.length * M := coeffTable_length hcs_len
  sep_step -- fl(pdst, M, 0)
  sep_step -- j := d
  have hzero_lim : Limbs b (List.replicate M 0) := fun x hx => by
    rw [(List.mem_replicate.mp hx).2]; exact Nat.two_pow_pos b
  have hzero_val : Nat.ofDigits (2 ^ b) (List.replicate M 0) = 0 :=
    ofDigits_eq_zero fun x hx => (List.mem_replicate.mp hx).2
  sep_while (fun q : ℕ × List ℕ × List ℕ =>
    (⟨[pcoeffs, pz, pp, pmu, pdst, ptmp, cs.length, M, b, 0, q.1], (),
      q.1 ≤ cs.length ∧ q.2.1.length = M ∧ Limbs b q.2.1 ∧
        q.2.2.length = 8 * M + 4 ∧
        Nat.ofDigits (2 ^ b) q.2.1 =
          hornerVal (Nat.ofDigits (2 ^ b) ps) (Nat.ofDigits (2 ^ b) zs)
            ((cs.drop q.1).map (Nat.ofDigits (2 ^ b))),
      q.1 * (Khs * (M ^ 2 + 1) + 40) + 10,
      [Assn.list pcoeffs (coeffTable cs), Assn.list pz zs, Assn.list pp ps,
        Assn.list pmu mus, Assn.list pdst q.2.1, Assn.list ptmp q.2.2]⟩ : OSInv Unit))
    (fun q => q.1) from (cs.length, List.replicate M 0, tmps) with ⟨j, acc, ts⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hi : i < cs.length := by omega
    obtain ⟨hci_len, hci_lim, hci_lt⟩ := h_5 cs[i] (List.getElem_mem hi)
    have hacc_lt : Nat.ofDigits (2 ^ b) acc < Nat.ofDigits (2 ^ b) ps := by
      rw [hinv_4]
      cases hdrop : cs.drop (i + 1) with
      | nil => simp [hornerVal]; exact hP_pos
      | cons c rest => simp [hornerVal]; exact Nat.mod_lt _ hP_pos
    sep_step -- j := j - 1
    sep_words
    have hct_w : pcoeffs + (coeffTable cs).length ≤ 2 ^ w :=
      hwords (List.ne_nil_of_length_pos (by rw [hct_len]; exact Nat.mul_pos (by omega) h))
    have hmul_lt : i * M < 2 ^ w := by
      have h1 : (i + 1) * M ≤ cs.length * M := Nat.mul_le_mul_right M hi
      have h2 : i * M < cs.length * M := by rw [Nat.add_mul, one_mul] at h1; omega
      omega
    have haddr_lt : pcoeffs + i * M < 2 ^ w := by
      have h1 : (i + 1) * M ≤ cs.length * M := Nat.mul_le_mul_right M hi
      have h2 : i * M < cs.length * M := by rw [Nat.add_mul, one_mul] at h1; omega
      omega
    sep_apply assn_coeffTable_split pcoeffs hcs_len hi
    sep_step -- hstep
    sep_apply (assn_coeffTable_split pcoeffs hcs_len hi).symm
    have hstep_val :
        (Nat.ofDigits (2 ^ b) acc * Nat.ofDigits (2 ^ b) zs + Nat.ofDigits (2 ^ b) cs[i]) %
          Nat.ofDigits (2 ^ b) ps =
        hornerVal (Nat.ofDigits (2 ^ b) ps) (Nat.ofDigits (2 ^ b) zs)
          ((cs.drop i).map (Nat.ofDigits (2 ^ b))) := by
      rw [List.drop_eq_getElem_cons hi, List.map_cons, hornerVal, hinv_4]
    sep_run
    have hM_eq : ps.length = M := rfl
    rw [hM_eq]; push_cast; ring_nf; wr_omega
  · simp only [List.drop_zero] at hinv_4
    sep_run
  · rw [h_3]
    clear * - h
    have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
    set A : ℕ := M ^ 2 + 1
    have hA : 2 ≤ A := by simp only [A]; nlinarith
    have hM1 : M + 1 ≤ A := by simp only [A]; omega
    have hEqA : (M : ℤ) ^ 2 + 1 = (A : ℤ) := by simp [A]
    rw [hEqA]
    set CA : ℕ := cs.length * A
    have h1 : (Kfl : ℤ) * ((M : ℤ) + 1) ≤ (Kfl : ℤ) * (A : ℤ) := by
      have : (M : ℤ) + 1 ≤ (A : ℤ) := by exact_mod_cast hM1
      nlinarith
    have hC_le_CA : (cs.length : ℤ) ≤ (CA : ℤ) := by
      have : cs.length * 1 ≤ cs.length * A := Nat.mul_le_mul_left _ (by omega)
      simp only [mul_one] at this; exact_mod_cast this
    have hLHS : ((Kfl : ℤ) + (Khs : ℤ) + 60) * (((cs.length : ℤ) + 1) * (A : ℤ)) =
        ((Kfl : ℤ) + (Khs : ℤ) + 60) * ((CA : ℤ) + (A : ℤ)) := by
      simp only [CA, Nat.cast_mul]; ring
    have hRHS : (cs.length : ℤ) * ((Khs : ℤ) * (A : ℤ) + 40) =
        (Khs : ℤ) * (CA : ℤ) + 40 * (cs.length : ℤ) := by
      simp only [CA, Nat.cast_mul]; ring
    push_cast
    rw [hLHS, hRHS]
    clear * - hA h1 hC_le_CA
    nlinarith
  · simp [hzero_val, hornerVal]

theorem polyEvalMod_meetsPriv {w : ℕ} {p : Program} {f fl hstep Kfl Khs : ℕ}
    (hp : p.procs[f]? = some (polyEvalMod fl hstep))
    (hfl : MeetsPriv w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hhs : MeetsPriv w p hstep ((hornerStepSpec w).withCost fun x _ =>
      Khs * (x.2.2.2.2.1.length ^ 2 + 1))) :
    MeetsPriv w p f ((polyEvalModSpec w).withCost fun x _ =>
      (Kfl + Khs + 60) * ((x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))) :=
  fun isPriv => polyEvalMod_omeets isPriv hp (hfl isPriv) (hhs isPriv)

theorem polyEvalMod_meets {w : ℕ} {p : Program} {f fl hstep Kfl Khs : ℕ}
    (hp : p.procs[f]? = some (polyEvalMod fl hstep))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hhs : Meets w p hstep ((hornerStepSpec w).withCost fun x _ =>
      Khs * (x.2.2.2.2.1.length ^ 2 + 1))) :
    Meets w p f ((polyEvalModSpec w).withCost fun x _ =>
      (Kfl + Khs + 60) * ((x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))) :=
  meets_iff_omeets_none.mpr <|
    polyEvalMod_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfl)
      (meets_iff_omeets_none.mp hhs)

theorem polyEvalMod_meetsPrivO {w : ℕ} {p : Program} {f fl hstep : ℕ}
    (hp : p.procs[f]? = some (polyEvalMod fl hstep))
    (hfl : MeetsPrivO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hhs : MeetsPrivO w p hstep (hornerStepSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1) :
    MeetsPrivO w p f (polyEvalModSpec w) fun x _ =>
      (x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1) := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Khs, hKhs⟩ := hhs
  exact MeetsPrivO.of_meetsPriv (polyEvalMod_meetsPriv hp hKfl hKhs) ⟨Kfl + Khs + 60, fun _ => le_rfl⟩

theorem polyEvalMod_meetsO {w : ℕ} {p : Program} {f fl hstep : ℕ}
    (hp : p.procs[f]? = some (polyEvalMod fl hstep))
    (hfl : MeetsO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hhs : MeetsO w p hstep (hornerStepSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1) :
    MeetsO w p f (polyEvalModSpec w) fun x _ =>
      (x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1) := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Khs, hKhs⟩ := hhs
  exact MeetsO.of_meets (polyEvalMod_meets hp hKfl hKhs) ⟨Kfl + Khs + 60, fun _ => le_rfl⟩

/-! ### 2. `modPowBarrett`: square-and-multiply `a ^ e % n` -/

/-- Compute `a ^ e % n` (`M` limbs each) into `pdst` (`M` limbs), using `10 * M + 4`-word scratch
`ptmp` (`M` words for `acc` copy + `M` words for product dst + `8 * M + 4` for `mulModBarrett`). -/
wram_def modPowBarrett (fl cp mmul : ℕ) (pa, pe, pp, pmu, pdst, ptmp, M, b) {
  u := fl(pdst, M, 0)
  mem[pdst] := 1
  t := b * M
  while t {
    t := t - 1
    u := cp(pdst, ptmp, M)
    u := mmul(pdst, ptmp, pp, pmu, ptmp + M, ptmp + M + M, M, b)
    u := cp(ptmp + M, pdst, M)
    bit := (mem[pe + t / b] >>> (t % b)) % 2
    if bit {
      u := mmul(pdst, pa, pp, pmu, ptmp + M, ptmp + M + M, M, b)
      u := cp(ptmp + M, pdst, M)
    }
    u := 0
  }
  return 0
}

def modPowBarrettSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, as, es, ps, mus, dsts, tmps) args =>
    ⨆ (pa : ℕ) (pe : ℕ) (pp : ℕ) (pmu : ℕ) (pdst : ℕ) (ptmp : ℕ),
      ⌜args = [pa, pe, pp, pmu, pdst, ptmp, ps.length, b] ∧
        1 ≤ ps.length ∧ as.length = ps.length ∧ es.length = ps.length ∧
        mus.length = ps.length + 1 ∧ dsts.length = ps.length ∧ tmps.length = 10 * ps.length + 4 ∧
        Limbs b as ∧ Limbs b es ∧ Limbs b ps ∧ Limbs b mus ∧ 1 ≤ b ∧ 2 * b ≤ w ∧
        b * ps.length < 2 ^ w ∧
        2 ≤ Nat.ofDigits (2 ^ b) ps ∧
        (2 ^ b) ^ (ps.length - 1) < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) mus = (2 ^ b) ^ (2 * ps.length) / Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list pa as * Assn.list pe es * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pdst dsts * Assn.list ptmp tmps
  post := fun (b, as, es, ps, mus, _, _) args v =>
    ⨆ (pa : ℕ) (pe : ℕ) (pp : ℕ) (pmu : ℕ) (pdst : ℕ) (ptmp : ℕ)
      (res : List ℕ) (tmps' : List ℕ),
      ⌜args = [pa, pe, pp, pmu, pdst, ptmp, ps.length, b] ∧ v = 0 ∧
        res.length = ps.length ∧ tmps'.length = 10 * ps.length + 4 ∧ Limbs b res ∧
        Nat.ofDigits (2 ^ b) res =
          Nat.ofDigits (2 ^ b) as ^ Nat.ofDigits (2 ^ b) es % Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list pa as * Assn.list pe es * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pdst res * Assn.list ptmp tmps'

private theorem ofDigits_one_limbs {B M : ℕ} (hM : 1 ≤ M) :
    Nat.ofDigits B ((List.replicate M 0).set 0 1) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  simp [List.replicate_succ, Nat.ofDigits_cons, ofDigits_eq_zero]

private theorem bit_of_limb' {b : ℕ} (hb : 0 < b) {xs : List ℕ} (hxs : Limbs b xs)
    {t : ℕ} (ht : t / b < xs.length) :
    (xs[t / b] >>> (t % b)) % 2 = (Nat.ofDigits (2 ^ b) xs / 2 ^ t) % 2 := by
  have h1 := @Nat.testBit_eq_decide_div_mod_eq t (Nat.ofDigits (2 ^ b) xs)
  have h2 := @Nat.testBit_eq_decide_div_mod_eq (t % b) xs[t / b]
  rw [Nat.shiftRight_eq_div_pow]
  have htb : (Nat.ofDigits (2 ^ b) xs).testBit t = xs[t / b].testBit (t % b) := by
    have heq : xs = toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs) := (toLimbs_ofDigits hxs).symm
    have hget : xs[t / b] = Nat.ofDigits (2 ^ b) xs / 2 ^ (b * (t / b)) % 2 ^ b := by
      have h1' : xs.getD (t / b) 0 = (toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs)).getD (t / b) 0 :=
        congrArg (fun L => L.getD (t / b) 0) heq
      rw [List.getD_eq_getElem _ 0 ht,
        List.getD_eq_getElem _ 0 (by rw [length_toLimbs]; exact ht), getElem_toLimbs] at h1'
      exact h1'
    rw [hget, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      decide_eq_true (Nat.mod_lt t hb), Bool.true_and]
    congr 1
    have := Nat.div_add_mod t b; omega
  have hm1 := Nat.mod_lt (xs[t / b] / 2 ^ (t % b)) (by norm_num : 0 < 2)
  have hm2 := Nat.mod_lt (Nat.ofDigits (2 ^ b) xs / 2 ^ t) (by norm_num : 0 < 2)
  rw [htb] at h1
  have hiff : ((xs[t / b] / 2 ^ (t % b)) % 2 = 1) ↔ ((Nat.ofDigits (2 ^ b) xs / 2 ^ t) % 2 = 1) := by
    have := h2.symm.trans h1; simpa using this
  omega

private theorem modPow_step_eq (A E n t : ℕ) :
    let h := E / 2 ^ (t + 1)
    let bit := (E / 2 ^ t) % 2
    let sq := ((A ^ h % n) * (A ^ h % n)) % n
    (if bit = 0 then sq else (sq * A) % n) = A ^ (E / 2 ^ t) % n := by
  intro h bit sq
  have hdiv : E / 2 ^ t = 2 * h + bit := by
    have h1 : E / 2 ^ (t + 1) = (E / 2 ^ t) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    dsimp only [h, bit]; rw [h1]; exact (Nat.div_add_mod _ 2).symm
  have hsq : sq = A ^ (2 * h) % n := by
    dsimp only [sq]
    rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add, ← two_mul]
  rw [hdiv]
  split_ifs with hb0
  · rw [hb0, add_zero]; exact hsq
  · have hb1 : bit = 1 := by
      have := Nat.mod_lt (E / 2 ^ t) (by norm_num : 0 < 2); omega
    rw [hb1, hsq, Nat.mod_mul_mod, pow_succ]

private lemma modPowBarrett_entry_cost (Kfl Kcp Kmm M b : ℕ) (hM : 1 ≤ M) :
    (0 : ℤ) ≤ (((Kfl + 6 * Kcp + 4 * Kmm + 120) * ((b * M + 1) * (M ^ 2 + 1)) : ℕ) : ℤ) -
      ((Kfl * (M + 1) : ℕ) : ℤ) - 14 - 1 -
      (((b * M : ℕ) : ℤ) * (2 * (Kmm : ℤ) * ((M : ℤ) ^ 2 + 1) + 3 * (Kcp : ℤ) * ((M : ℤ) + 1) + 80) + 15) := by
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  set A : ℕ := M ^ 2 + 1
  set T : ℕ := b * M
  set TA : ℕ := T * A
  have hA : 2 ≤ A := by simp only [A]; nlinarith
  have hM1 : M + 1 ≤ A := by simp only [A]; omega
  have h1 : (Kfl : ℤ) * ((M : ℤ) + 1) ≤ (Kfl : ℤ) * (A : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hM1) (Nat.cast_nonneg _)
  have h3 : (T : ℤ) * (3 * (Kcp : ℤ) * ((M : ℤ) + 1)) ≤ 3 * (Kcp : ℤ) * (TA : ℤ) := by
    have hM1' : (M : ℤ) + 1 ≤ (A : ℤ) := by exact_mod_cast hM1
    have hstep1 : 3 * (Kcp : ℤ) * ((M : ℤ) + 1) ≤ 3 * (Kcp : ℤ) * (A : ℤ) := by nlinarith
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg T)
    have hTA : (T : ℤ) * (3 * (Kcp : ℤ) * (A : ℤ)) = 3 * (Kcp : ℤ) * (TA : ℤ) := by
      simp only [TA, Nat.cast_mul]; ring
    linarith
  have hT_le_TA : (T : ℤ) ≤ (TA : ℤ) := by
    have : T * 1 ≤ T * A := Nat.mul_le_mul_left T (by omega)
    simp only [mul_one] at this; exact_mod_cast this
  have hEqA : (M : ℤ) ^ 2 + 1 = (A : ℤ) := by simp [A]
  have hEqTA : (T : ℤ) * (2 * (Kmm : ℤ) * (A : ℤ) + 3 * (Kcp : ℤ) * ((M : ℤ) + 1) + 80) =
      2 * (Kmm : ℤ) * (TA : ℤ) + (T : ℤ) * (3 * (Kcp : ℤ) * ((M : ℤ) + 1)) + 80 * (T : ℤ) := by
    simp only [TA, Nat.cast_mul]; ring
  have hLHS : ((Kfl : ℤ) + 6 * (Kcp : ℤ) + 4 * (Kmm : ℤ) + 120) * (((T : ℤ) + 1) * (A : ℤ)) =
      ((Kfl : ℤ) + 6 * (Kcp : ℤ) + 4 * (Kmm : ℤ) + 120) * ((TA : ℤ) + (A : ℤ)) := by
    simp only [TA, Nat.cast_mul]; ring
  push_cast
  rw [hEqA, hEqTA, hLHS]
  nlinarith

private theorem modPowBarrett_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f fl cp mmul Kfl Kcp Kmm : ℕ}
    (hp : p.procs[f]? = some (modPowBarrett fl cp mmul))
    (hfl : OMeets (Oracle.priv isPriv) w p fl
      (((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)).toOSpec Unit))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit))
    (hmm : OMeets (Oracle.priv isPriv) w p mmul
      (((mulModBarrettSpec w).withCost fun x _ =>
        Kmm * (x.2.2.2.1.length ^ 2 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((modPowBarrettSpec w).withCost fun x _ =>
        (Kfl + 6 * Kcp + 4 * Kmm + 120) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))).toOSpec Unit) := by
  sep_enter ⟨b, as, es, ps, mus, dsts, tmps⟩
  set M := ps.length
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hE_lt : Nat.ofDigits (2 ^ b) es < 2 ^ (b * M) := by
    have := ofDigits_lt_pow h_7; rwa [h_2] at this
  have hE_top : Nat.ofDigits (2 ^ b) es / 2 ^ (b * M) = 0 := Nat.div_eq_of_lt hE_lt
  sep_step -- fl(pdst, M, 0)
  sep_step -- mem[pdst] := 1
  sep_step -- t := b * M
  have hinit_lim : Limbs b ((List.replicate M 0).set 0 1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hj0 : j = 0
    · subst hj0; rw [List.getElem_set_self]; exact two_le_pow h_10
    · rw [List.getElem_set_ne (Ne.symm hj0), List.getElem_replicate]; exact Nat.two_pow_pos b
  have hinit_val : Nat.ofDigits (2 ^ b) ((List.replicate M 0).set 0 1) =
      Nat.ofDigits (2 ^ b) as ^ (Nat.ofDigits (2 ^ b) es / 2 ^ (b * M)) %
        Nat.ofDigits (2 ^ b) ps := by
    rw [ofDigits_one_limbs h, hE_top, pow_zero, Nat.mod_eq_of_lt (by omega)]
  sep_while (fun q : ℕ × List ℕ × List ℕ × ℕ =>
    (⟨[pa, pe, pp, pmu, pdst, ptmp, M, b, 0, q.1, q.2.2.2], (),
      q.1 ≤ b * M ∧ q.2.1.length = M ∧ Limbs b q.2.1 ∧ q.2.2.1.length = 10 * M + 4 ∧
        Nat.ofDigits (2 ^ b) q.2.1 =
          Nat.ofDigits (2 ^ b) as ^ (Nat.ofDigits (2 ^ b) es / 2 ^ q.1) %
            Nat.ofDigits (2 ^ b) ps,
      q.1 * (2 * Kmm * (M ^ 2 + 1) + 3 * Kcp * (M + 1) + 80) + 15,
      [Assn.list pa as, Assn.list pe es, Assn.list pp ps, Assn.list pmu mus,
        Assn.list pdst q.2.1, Assn.list ptmp q.2.2.1]⟩ : OSInv Unit))
    (fun q => q.1) from (b * M, (List.replicate M 0).set 0 1, tmps, 0) with ⟨t, acc, ts, bitv⟩
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have htb : t' / b < es.length := by
      rw [h_2]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
    have hbit_eq : (es[t' / b] >>> (t' % b)) % 2 =
        (Nat.ofDigits (2 ^ b) es / 2 ^ t') % 2 := bit_of_limb' (by omega) h_7 htb
    sep_step -- t := t - 1
    sep_words
    have hts_w : ptmp + ts.length ≤ 2 ^ w :=
      hwords_6 (List.ne_nil_of_length_pos (by omega))
    sep_apply dict_list_split ptmp (xs := ts) (h := M) (by omega)
    sep_apply dict_list_split (ptmp + M) (xs := ts.drop M) (h := M) (by simp; omega)
    have hts_drop : ((ts.drop M).drop M).length = 8 * M + 4 := by simp; omega
    sep_step -- cp(pdst, ptmp, M)
    sep_step -- mmul(pdst, ptmp, pp, pmu, ptmp + M, ptmp + M + M, M, b)
    have hres_len : res.length = M := by assumption
    have hres_val : Nat.ofDigits (2 ^ b) res =
        (Nat.ofDigits (2 ^ b) acc * Nat.ofDigits (2 ^ b) acc) % Nat.ofDigits (2 ^ b) ps := by assumption
    sep_step -- cp(ptmp + M, pdst, M)
    sep_step -- bit := ...
    sep_step -- if bit
    · -- bit ≠ 0
      sep_step -- mmul(pdst, pa, pp, pmu, ptmp + M, ptmp + M + M, M, b)
      sep_step -- cp(ptmp + M, pdst, M)
      have hres1_len : res_1.length = M := by assumption
      have hres1_val : Nat.ofDigits (2 ^ b) res_1 =
          (Nat.ofDigits (2 ^ b) res * Nat.ofDigits (2 ^ b) as) % Nat.ofDigits (2 ^ b) ps := by assumption
      sep_step -- cp(ptmp + M, pdst, M)
      sep_apply dict_list_join (ptmp + M) (xs := res_1) (ys := tmps'_1) (h := M) (by omega)
      sep_apply dict_list_join ptmp (xs := acc) (ys := res_1 ++ tmps'_1) (h := M) hinv_1
      have hstep := modPow_step_eq (Nat.ofDigits (2 ^ b) as) (Nat.ofDigits (2 ^ b) es)
        (Nat.ofDigits (2 ^ b) ps) t'
      dsimp only at hstep
      have hbit_ne : (Nat.ofDigits (2 ^ b) es / 2 ^ t') % 2 ≠ 0 := by
        rw [← hbit_eq, ← hbit]; exact hcond_1
      simp only [hbit_ne, ↓reduceIte] at hstep
      sep_run
      · have hM_eq : ps.length = M := rfl
        rw [hinv_1, hres_len, hres1_len, hM_eq]
        clear * - h
        push_cast; nlinarith
      · rw [hres1_val, hres_val, hinv_4]; exact hstep
    · -- bit = 0
      sep_apply dict_list_join (ptmp + M) (xs := res) (ys := tmps') (h := M) (by omega)
      sep_apply dict_list_join ptmp (xs := acc) (ys := res ++ tmps') (h := M) hinv_1
      have hstep := modPow_step_eq (Nat.ofDigits (2 ^ b) as) (Nat.ofDigits (2 ^ b) es)
        (Nat.ofDigits (2 ^ b) ps) t'
      dsimp only at hstep
      have hbit_z : (Nat.ofDigits (2 ^ b) es / 2 ^ t') % 2 = 0 := by
        rw [← hbit_eq, ← hbit]; exact hcond_1
      simp only [hbit_z, ↓reduceIte] at hstep
      sep_run
      have hM_eq : ps.length = M := rfl
      rw [hinv_1, hres_len, hM_eq]
      clear * - h
      push_cast; nlinarith
  · simp only [pow_zero, Nat.div_one] at hinv_4
    sep_run
  · rw [h_4]
  · rw [h_4]
    exact modPowBarrett_entry_cost Kfl Kcp Kmm M b h

theorem modPowBarrett_meetsPriv {w : ℕ} {p : Program} {f fl cp mmul Kfl Kcp Kmm : ℕ}
    (hp : p.procs[f]? = some (modPowBarrett fl cp mmul))
    (hfl : MeetsPriv w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hmm : MeetsPriv w p mmul ((mulModBarrettSpec w).withCost fun x _ =>
      Kmm * (x.2.2.2.1.length ^ 2 + 1))) :
    MeetsPriv w p f ((modPowBarrettSpec w).withCost fun x _ =>
      (Kfl + 6 * Kcp + 4 * Kmm + 120) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))) :=
  fun isPriv => modPowBarrett_omeets isPriv hp (hfl isPriv) (hcp isPriv) (hmm isPriv)

theorem modPowBarrett_meets {w : ℕ} {p : Program} {f fl cp mmul Kfl Kcp Kmm : ℕ}
    (hp : p.procs[f]? = some (modPowBarrett fl cp mmul))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hmm : Meets w p mmul ((mulModBarrettSpec w).withCost fun x _ =>
      Kmm * (x.2.2.2.1.length ^ 2 + 1))) :
    Meets w p f ((modPowBarrettSpec w).withCost fun x _ =>
      (Kfl + 6 * Kcp + 4 * Kmm + 120) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))) :=
  meets_iff_omeets_none.mpr <|
    modPowBarrett_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfl)
      (meets_iff_omeets_none.mp hcp) (meets_iff_omeets_none.mp hmm)

theorem modPowBarrett_meetsPrivO {w : ℕ} {p : Program} {f fl cp mmul : ℕ}
    (hp : p.procs[f]? = some (modPowBarrett fl cp mmul))
    (hfl : MeetsPrivO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hmm : MeetsPrivO w p mmul (mulModBarrettSpec w) fun x _ => x.2.2.2.1.length ^ 2 + 1) :
    MeetsPrivO w p f (modPowBarrettSpec w) fun x _ =>
      (x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1) := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Kmm, hKmm⟩ := hmm
  exact MeetsPrivO.of_meetsPriv (modPowBarrett_meetsPriv hp hKfl hKcp hKmm)
    ⟨Kfl + 6 * Kcp + 4 * Kmm + 120, fun _ => le_rfl⟩

theorem modPowBarrett_meetsO {w : ℕ} {p : Program} {f fl cp mmul : ℕ}
    (hp : p.procs[f]? = some (modPowBarrett fl cp mmul))
    (hfl : MeetsO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hmm : MeetsO w p mmul (mulModBarrettSpec w) fun x _ => x.2.2.2.1.length ^ 2 + 1) :
    MeetsO w p f (modPowBarrettSpec w) fun x _ =>
      (x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1) := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Kmm, hKmm⟩ := hmm
  exact MeetsO.of_meets (modPowBarrett_meets hp hKfl hKcp hKmm)
    ⟨Kfl + 6 * Kcp + 4 * Kmm + 120, fun _ => le_rfl⟩

/-- Module packaging polynomial evaluation and modular exponentiation (callers before callees). -/
def dictPrimeMod : Module String :=
  ⟨[("polyEvalMod", fun idx => polyEvalMod (idx "fill") (idx "hornerStepClean")),
    ("modPowBarrett", fun idx => modPowBarrett (idx "fill") (idx "copy") (idx "mulModBarrett"))]⟩

end Vizing.Dict
