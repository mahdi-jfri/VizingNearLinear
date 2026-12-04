module

public import Vizing.Sec8Prog.PrimeStepProg
public import Vizing.Sec8Prog.NatGraphBridge
public import Vizing.Prob.OBinomLoops

/-!
# Algorithm 7 (`Prime-U-Fans`) as an oracle-parametric `OMeetsBinom` WordRAM program

Implements and verifies `Prime-U-Fans` (`color-ufans.tex:36-63`, Appendix A Lemma A.8,
`Vizing/ColorUFans/PrimeStep.lean`) on top of `primeIterStep`, `uFanCount`, and `randBelowMask`:

* `otriBinom_add_m`: shifts both initial and final remaining success budgets of an `OTriBinom`
  derivation by `Δm : ℕ` (used by `ColorUFansProg` to embed per-round `Prime-U-Fans` calls into
  the global `λ₀` success budget).
* `otriBinom_seq_left_assoc`: re-associates `.seq (.seq a b) c` to `.seq a (.seq b c)` in
  `OTriBinom` (non-increasing cost on both normal and early-return paths).
* `primeUFansProg`: computes `cap := 128 * m / lam` and `target := (lam + 48 * Δ - 1) / (48 * Δ)`,
  then loops while `phiCnt < target`, reading `sz := uFanCount(uH)`, sampling
  `r := randBelowMask(sz, mask)` with the fixed mask from the start of `Color-U-Fans`, and calling
  `primeIterStep(cH, uH, sH, r, cap, α, β)`.
* `primeUFansProg_omeetsBinom`: proves `OMeetsBinom` under `rdictOracle w dp isPriv` via
  `OTriBinom.loop_randBelowMask_pre` and `lemma_8_5_multi_nat` with `pProb = 1 / 4`, `c_mask = 8`
  (`pEff = (1 / 4) / 8 = 1 / 32`), per-attempt cost `5360 * capMax + 7 * cDel + 4760`, success
  budget `m₀ = primeTarget Δ U₀.card`, and deterministic overhead `d₀ = 160`.
  (In contrast to `logn.tex:49`'s `p = 1 / 4` under a RAM model with exact `O(1)` sampling from
  `[|U|]`, WordRAM rejection sampling with the fixed mask `nextPow2Mask |U₀|` adds the sharp
  factor `c_mask = 8`, reducing `pEff` to `(1 / 4) / 8 = 1 / 32` without changing the asymptotic
  `O(m)` bound or the `exp(-δ |U₀| / 100)` tail.)
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.EdgeGraph

namespace Vizing.Sec8Prog

/-! ### Reusable `OTriBinom` combinators (`add_m` and `seq_left_assoc`) -/

/-- Shift both the initial and final remaining success budgets of an `OTriBinom` derivation by
`Δm : ℕ` (analogous to `OTriBinom.add_d`). -/
theorem otriBinom_add_m {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {C : ℕ} {pEff : unitInterval} {s : Stmt} {m₀ d₀ : ℕ}
    {P : Regs → σ → Assn} {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P s Q) (Δm : ℕ) :
    OTriBinom O w p C pEff (m₀ + Δm) d₀ P s
      (fun m' d' o ρ ds => ⌜Δm ≤ m'⌝ * Q (m' - Δm) d' o ρ ds) := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf c hc hpre hd hin hok hw
  refine ⟨{ W with
    end_ok := fun ω N hdN => by
      obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm', hcost⟩ :=
        W.end_ok ω N hdN
      refine ⟨o, st', ds', cost, h', m' + Δm, d', hr, hpos, ?_, hd', hin', hok', ?_, hcost⟩
      · refine Assn.mul_le_mul_of_le (fun h₁ c₁ H => ?_) le_rfl _ _ hpost
        exact Assn.pure_mul_apply.mpr ⟨Nat.le_add_left Δm m', by simpa [Nat.add_sub_cancel] using H⟩
      · push_cast; linarith
    not_done_bound := fun ω N hdN => by
      have hlt := W.not_done_bound ω N hdN
      push_cast; linarith }⟩

private theorem runsO_seq_left_to_right {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} {a b c : Stmt} {st st' : State} {ds ds' : σ} {o : Outcome} {k : ℕ}
    (h : RunsO O w p ω (.seq (.seq a b) c) st ds o st' ds' k) :
    ∃ k' ≤ k, RunsO O w p ω (.seq a (.seq b c)) st ds o st' ds' k' := by
  rw [runsO_seq_iff] at h
  rcases h with ⟨v, kab, hab, rfl, rfl⟩ | ⟨st12, ds12, kab, kc, hab, hc, rfl⟩
  · rw [runsO_seq_iff] at hab
    rcases hab with ⟨v', ka, ha, hv, rfl⟩ | ⟨st1, ds1, ka, kb, ha, hb, rfl⟩
    · cases hv
      exact ⟨ka + 1, by omega, runsO_seq_iff.mpr (Or.inl ⟨v, ka, ha, rfl, rfl⟩)⟩
    · exact ⟨ka + (kb + 1) + 1, by omega,
        runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, ka, kb + 1, ha,
          runsO_seq_iff.mpr (Or.inl ⟨v, kb, hb, rfl, rfl⟩), rfl⟩)⟩
  · rw [runsO_seq_iff] at hab
    rcases hab with ⟨v, ka, ha, hcon, _⟩ | ⟨st1, ds1, ka, kb, ha, hb, rfl⟩
    · cases hcon
    · exact ⟨ka + (kb + kc + 1) + 1, by omega,
        runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, ka, kb + kc + 1, ha,
          runsO_seq_iff.mpr (Or.inr ⟨st12, ds12, kb, kc, hb, hc, rfl⟩), rfl⟩)⟩

/-- Re-associate `.seq (.seq a b) c` to `.seq a (.seq b c)` in `OTriBinom`: running `.seq a (.seq b c)`
produces the same outcome, final state, and coin position in at most the same number of steps. -/
theorem otriBinom_seq_left_assoc {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {C : ℕ} {pEff : unitInterval} {a b c : Stmt} {m₀ d₀ : ℕ}
    {P : Regs → σ → Assn} {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (ht : OTriBinom O w p C pEff m₀ d₀ P (.seq (.seq a b) c) Q) :
    OTriBinom O w p C pEff m₀ d₀ P (.seq a (.seq b c)) Q := by
  intro st ds h hf cr hcr hpre hd hin hok hw
  obtain ⟨W⟩ := ht st ds h hf cr hcr hpre hd hin hok hw
  refine ⟨{ W with
    end_ok := fun ω N hdN => by
      obtain ⟨o, st', ds', cost, h', m', d', hr, hpos, hpost, hd', hin', hok', hm', hcost⟩ :=
        W.end_ok ω N hdN
      obtain ⟨cost', hle, hr'⟩ := runsO_seq_left_to_right hr
      exact ⟨o, st', ds', cost', h', m', d', hr', hpos, hpost, hd', hin', hok', hm', by omega⟩ }⟩

/-! ### Bijection between `activeFans` list indices and `st.ufans` -/

private theorem primeUFans_good_card
    {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {st : PrimeState ℕ ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {ds : DictState} {freshId freeTop : ℕ} {compRecL freeL ownerL : List ℕ}
    {l : List ℕ} {Δ lam α β : ℕ}
    {uL vL degL activeL : List ℕ} {actLen : ℕ}
    (hG : ColoringGraphInv cCfg G uL vL degL activeL actLen)
    (hI : UCompInv cCfg uCfg G (st.ufans.image UComponent.fan) idMap ds
      freshId freeTop compRecL freeL ownerL)
    (hl_nodup : l.Nodup) (hl_set : l.toFinset = fanIdSet uCfg.m idMap)
    (hdeg : ∀ v < cCfg.n, G.deg v ≤ Δ) (hκ2Δ : cCfg.κ ≤ 2 * Δ)
    (hlam : 1 ≤ lam) (hinv : G.PrimeInvK cCfg.κ α β st)
    (hUbig : lam ≤ 2 * st.ufans.card)
    (hΦsmall : 48 * Δ * st.primed.card ≤ lam) :
    l.length = st.ufans.card ∧
    (∀ u < l.length, ∃ f, idMap (l.getD u 0) = some (.fan f) ∧ f ∈ st.ufans) ∧
    ∃ Good : Finset ℕ, Good ⊆ Finset.range l.length ∧
      (∀ u ∈ Good, ∃ f, idMap (l.getD u 0) = some (.fan f) ∧
        (G.primeUFansStepK cCfg.κ lam α β st f).2.1 = true) ∧
      (1 / 4 : ℝ) * (l.length : ℝ) ≤ (Good.card : ℝ) := by
  classical
  have hm_eq : uCfg.m = cCfg.m := hI.m_eq
  have hfle : freshId ≤ cCfg.m := hI.fresh_le
  have hn_pos : 0 < cCfg.n := by
    have h0 := (hG.ends_eq 0 hG.m_pos).1; omega
  have hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < cCfg.n := by
    intro e he v hv
    rw [hG.edges_eq, Finset.mem_range] at he
    obtain ⟨hu, hv', hs⟩ := hG.ends_eq e he
    rw [hs, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> assumption
  have hlen_fan : l.length = (fanIdSet uCfg.m idMap).card := by
    rw [← hl_set, List.toFinset_card_of_nodup hl_nodup]
  have hfan_card : (fanIdSet uCfg.m idMap).card = st.ufans.card := by
    refine Finset.card_bij (fun id _ =>
      match idMap id with | some (.fan f) => f | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩) ?_ ?_ ?_
    · intro id hid
      rw [mem_fanIdSet] at hid
      obtain ⟨_, f, hf⟩ := hid
      rw [hf]
      have hmem := hI.id_mem_U id (.fan f) hf
      obtain ⟨f', hf'U, heq⟩ := Finset.mem_image.mp hmem
      exact UComponent.fan.inj heq ▸ hf'U
    · intro id₁ h1 id₂ h2 heq
      rw [mem_fanIdSet] at h1 h2
      obtain ⟨_, f₁, hf₁⟩ := h1
      obtain ⟨_, f₂, hf₂⟩ := h2
      simp only [hf₁, hf₂] at heq
      subst heq
      exact hI.id_inj id₁ id₂ (.fan f₁) hf₁ hf₂
    · intro f hfU
      obtain ⟨id, hid_lt, hid_map⟩ := hI.U_mem_id (.fan f) (Finset.mem_image_of_mem _ hfU)
      refine ⟨id, (mem_fanIdSet (m := uCfg.m) (idMap := idMap) (id := id)).mpr ⟨by omega, f, hid_map⟩,
        by simp [hid_map]⟩
  have hlen_eq : l.length = st.ufans.card := hlen_fan.trans hfan_card
  have hmem_all : ∀ u < l.length, ∃ f, idMap (l.getD u 0) = some (.fan f) ∧ f ∈ st.ufans := by
    intro u hu
    have hget : l.getD u 0 = l[u]'hu := List.getD_eq_getElem l 0 hu
    have hmem : l[u]'hu ∈ fanIdSet uCfg.m idMap := by
      rw [← hl_set, List.mem_toFinset]; exact List.getElem_mem hu
    rw [mem_fanIdSet] at hmem
    obtain ⟨_, f, hf⟩ := hmem
    have hmemU := hI.id_mem_U _ (.fan f) hf
    obtain ⟨f', hf'U, heq⟩ := Finset.mem_image.mp hmemU
    exact ⟨f, hget.symm ▸ hf, UComponent.fan.inj heq ▸ hf'U⟩
  let Good : Finset ℕ := (Finset.range l.length).filter fun u =>
    ∃ f, idMap (l.getD u 0) = some (.fan f) ∧ (G.primeUFansStepK cCfg.κ lam α β st f).2.1 = true
  have hGood_eq : Good.card =
      (st.ufans.filter fun f => (G.primeUFansStepK cCfg.κ lam α β st f).2.1 = true).card := by
    refine Finset.card_bij (fun u _ =>
      match idMap (l.getD u 0) with | some (.fan f) => f | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu_r, f, hmap, hok⟩ := Finset.mem_filter.mp hu
      have hu_lt : u < l.length := Finset.mem_range.mp hu_r
      obtain ⟨f', hmap', hf'U⟩ := hmem_all u hu_lt
      rw [hmap] at hmap'; cases hmap'
      simp only [hmap, Finset.mem_filter]
      exact ⟨hf'U, hok⟩
    · intro u₁ h1 u₂ h2 heq
      obtain ⟨hu1, f₁, hm1, _⟩ := Finset.mem_filter.mp h1
      obtain ⟨hu2, f₂, hm2, _⟩ := Finset.mem_filter.mp h2
      have hu1' : u₁ < l.length := Finset.mem_range.mp hu1
      have hu2' : u₂ < l.length := Finset.mem_range.mp hu2
      simp only [hm1, hm2] at heq
      subst heq
      have hid_eq : l.getD u₁ 0 = l.getD u₂ 0 := hI.id_inj _ _ (.fan f₁) hm1 hm2
      rw [List.getD_eq_getElem l 0 hu1', List.getD_eq_getElem l 0 hu2'] at hid_eq
      exact (List.Nodup.getElem_inj_iff hl_nodup).mp hid_eq
    · intro f hf
      obtain ⟨hfU, hok⟩ := Finset.mem_filter.mp hf
      obtain ⟨id, hid_lt, hid_map⟩ := hI.U_mem_id (.fan f) (Finset.mem_image_of_mem _ hfU)
      have hid_l : id ∈ l := by
        rw [← List.mem_toFinset, hl_set, mem_fanIdSet]
        exact ⟨by omega, f, hid_map⟩
      obtain ⟨u, hu_lt, hu_eq⟩ := List.getElem_of_mem hid_l
      have hget : l.getD u 0 = id := by rw [List.getD_eq_getElem l 0 hu_lt, hu_eq]
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, f, hget.symm ▸ hid_map, hok⟩, ?_⟩
      simp only [hget, hid_map]
  have h85 := lemma_8_5_multi_nat hn_pos hends hlam hdeg hκ2Δ hinv hUbig hΦsmall
  rw [← hGood_eq, ← hlen_eq] at h85
  refine ⟨hlen_eq, hmem_all, Good, Finset.filter_subset _ _, fun u hu => (Finset.mem_filter.mp hu).2, ?_⟩
  have h85R : (l.length : ℝ) ≤ 4 * (Good.card : ℝ) := by exact_mod_cast h85
  linarith

/-! ### `primeUFansProg`: Algorithm 7 (`Prime-U-Fans`) -/

/-- **Algorithm 7 (`Prime-U-Fans(U, α, β)`, `color-ufans.tex:36-63`)** as a WordRAM procedure.
Computes `cap := 128 * m / lam` and `target := (lam + 48 * Δ - 1) / (48 * Δ)` once at entry,
then repeats: read `sz := uFanCount(uH)`, sample `r := randBelowMask(sz, mask)`, and execute
`ok := primeIterStep(cH, uH, sH, r, cap, α, β)`, incrementing `phiCnt` on each success until
`phiCnt = target`. -/
wram_def primeUFansProg (fFanCount fRbm fIter : ℕ)
    (cH, uH, sH, Δ, lam, mask, α, β) {
  m := mem[cH + 1]
  cap := 128 * m / lam
  target := (lam + 48 * Δ - 1) / (48 * Δ)
  phiCnt := 0
  while phiCnt < target {
    sz := fFanCount(uH)
    r := fRbm(sz, mask)
    ok := fIter(cH, uH, sH, r, cap, α, β)
    if 0 < ok {
      phiCnt := phiCnt + 1
    }
  }
  return 0
}

/-- Call data for `primeUFansProg`. -/
structure PrimeCallData where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  sCfg : Sec8Cfg
  G : EdgeGraph ℕ ℕ
  χ₀ : ℕ → Option ℕ
  U₀ : Finset (UFan ℕ ℕ)
  idMap₀ : ℕ → Option (UComponent ℕ ℕ)
  Δ : ℕ
  b : ℕ
  α : ℕ
  β : ℕ

/-- Precondition of `primeUFansProg` with per-call cap upper bound `capMax`. -/
def primeUFansPre (w capMax : ℕ) (d : PrimeCallData) (args : List ℕ) (ds : DictState) : Assn :=
  ⨆ (cH : ℕ) (uH : ℕ) (sH : ℕ),
    ⌜args = [cH, uH, sH, d.Δ, d.U₀.card, 2 ^ d.b - 1, d.α, d.β] ∧
      1 ≤ d.Δ ∧ d.cCfg.κ ≤ 2 * d.Δ ∧ (∀ v < d.cCfg.n, d.G.deg v ≤ d.Δ) ∧
      1 ≤ d.U₀.card ∧ d.U₀.card ≤ 2 ^ d.b ∧ 2 ^ d.b ≤ 4 * d.U₀.card ∧ d.b ≤ w ∧
      128 * d.cCfg.m < 2 ^ w ∧ d.U₀.card + 48 * d.Δ < 2 ^ w ∧ 2 < 2 ^ w ∧
      d.G.PrimeInvK d.cCfg.κ d.α d.β ⟨d.χ₀, d.U₀, ∅⟩ ∧
      d.G.primeCostCap d.U₀.card ≤ capMax⌝ *
    coloringDS w cH d.cCfg d.G d.χ₀ ds *
    uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
    sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n d.idMap₀ ∅

/-- Postcondition of `primeUFansProg`: `st'` satisfies `PrimeInvK`, `|Φ'| = primeTarget Δ |U₀|`,
`|U₀| - 3 * |Φ'| ≤ |U'| ≤ |U₀|`, and `uncolored` is unchanged. -/
def primeUFansPost (w : ℕ) (d : PrimeCallData) (args : List ℕ) (ds₀ : DictState)
    (m' _d' v : ℕ) (ds' : DictState) : Assn :=
  ⨆ (cH : ℕ) (uH : ℕ) (sH : ℕ) (st' : PrimeState ℕ ℕ)
    (idMap' : ℕ → Option (UComponent ℕ ℕ)),
    ⌜args = [cH, uH, sH, d.Δ, d.U₀.card, 2 ^ d.b - 1, d.α, d.β] ∧
      v = 0 ∧ m' = 0 ∧
      d.G.PrimeInvK d.cCfg.κ d.α d.β st' ∧
      st'.primed.card = primeTarget d.Δ d.U₀.card ∧
      d.U₀.card - 3 * primeTarget d.Δ d.U₀.card ≤ st'.ufans.card ∧
      st'.ufans.card ≤ d.U₀.card ∧
      d.G.uncolored st'.coloring = d.G.uncolored d.χ₀ ∧
      DictPreservesTagGe2 ds₀ ds'⌝ *
    (coloringDS w cH d.cCfg d.G st'.coloring ds' *
      uCompDS w uH d.cCfg d.uCfg d.G st'.coloring (st'.ufans.image UComponent.fan) idMap' ds' *
      sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n idMap' st'.primed)

/-- Effective per-raw-attempt success probability `pEff = (1 / 4) / 8 = 1 / 32` of `Prime-U-Fans`
with the fixed mask `nextPow2Mask lam0` (`pProb = 1 / 4` from Lemma 8.5, `c_mask = 8`). -/
noncomputable def primePEff : unitInterval := ⟨(1 / 4 : ℝ) / (8 : ℕ), by norm_num, by norm_num⟩

/-! ### `ZeroCredit` helpers for `coloringDS` and `uCompDS` -/

private theorem zeroCredit_idxSetList (a N : ℕ) (l : List ℕ) :
    Assn.ZeroCredit (idxSetList a N l) := by
  unfold idxSetList
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_pointsTo _ _))
          (Assn.zeroCredit_pointsTo _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)

private theorem zeroCredit_idxSet (a N : ℕ) (S : Finset ℕ) :
    Assn.ZeroCredit (idxSet a N S) := by
  unfold idxSet
  exact Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_idxSetList _ _ _)

private theorem zeroCredit_vsetsBlocks (pool : ℕ) (cap : ℕ → ℕ) (S : ℕ → Finset ℕ) :
    ∀ ts : List ℕ, Assn.ZeroCredit (vsetsBlocks pool cap S ts)
  | [] => Assn.zeroCredit_one
  | _ :: us => Assn.zeroCredit_mul (zeroCredit_idxSet _ _ _) (zeroCredit_vsetsBlocks _ _ _ us)

private theorem zeroCredit_vsets (h : ℕ) (cfg : VSetCfg) (st : VSetState) :
    Assn.ZeroCredit (vsets h cfg st) := by
  unfold vsets
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul
                    (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_pointsTo _ _))
                    (Assn.zeroCredit_pointsTo _ _))
                  (Assn.zeroCredit_pointsTo _ _))
                (Assn.zeroCredit_pointsTo _ _))
              (Assn.zeroCredit_pointsTo _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (zeroCredit_vsetsBlocks _ _ _ _))
      (Assn.zeroCredit_free _ _)

private theorem zeroCredit_dllBuckets (aHead aPrev aNext K N : ℕ) (bucket : ℕ → Option ℕ) :
    Assn.ZeroCredit (dllBuckets aHead aPrev aNext K N bucket) := by
  unfold dllBuckets
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)

private theorem zeroCredit_colorCount (a M maxC : ℕ) (cnt : ℕ → ℕ) :
    Assn.ZeroCredit (colorCount a M maxC cnt) := by
  unfold colorCount
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_pointsTo _ _))
                (Assn.zeroCredit_pointsTo _ _))
              (Assn.zeroCredit_list _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)

theorem zeroCredit_coloringDS (w cH : ℕ) (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (ds : DictState) :
    Assn.ZeroCredit (coloringDS w cH cfg G χ ds) := by
  unfold coloringDS
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul
                    (Assn.zeroCredit_mul
                      (Assn.zeroCredit_mul
                        (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
                        (Assn.zeroCredit_list _ _))
                      (Assn.zeroCredit_list _ _))
                    (Assn.zeroCredit_list _ _))
                  (Assn.zeroCredit_list _ _))
                (Assn.zeroCredit_list _ _))
              (zeroCredit_dllBuckets _ _ _ _ _ _))
            (zeroCredit_colorCount _ _ _ _))
          (zeroCredit_vsets _ _ _)

theorem zeroCredit_uCompDS (w uH : ℕ) (cCfg : ColoringCfg) (uCfg : UCompCfg)
    (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (ds : DictState) :
    Assn.ZeroCredit (uCompDS w uH cCfg uCfg G χ U idMap ds) := by
  unfold uCompDS
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul
                    (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
                    (Assn.zeroCredit_list _ _))
                  (Assn.zeroCredit_list _ _))
                (Assn.zeroCredit_list _ _))
              (zeroCredit_idxSet _ _ _))
            (zeroCredit_dllBuckets _ _ _ _ _ _))
          (zeroCredit_vsets _ _ _)

/-- Helper: invariant of the `while phiCnt < target` loop in `primeUFansProg`. -/
private def primeLoopInv (w : ℕ) (d : PrimeCallData) (cH uH sH : ℕ) (ds₀ : DictState)
    (m_rem : ℕ) (ρ : Regs) (ds : DictState) : Assn :=
  ⨆ (st : PrimeState ℕ ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ)),
    let target := primeTarget d.Δ d.U₀.card
    let cap := d.G.primeCostCap d.U₀.card
    let phiCnt := st.primed.card
    ⌜ρ 0 = cH ∧ ρ 1 = uH ∧ ρ 2 = sH ∧ ρ 3 = d.Δ ∧ ρ 4 = d.U₀.card ∧
      ρ 5 = 2 ^ d.b - 1 ∧ ρ 6 = d.α ∧ ρ 7 = d.β ∧
      ρ 8 = d.cCfg.m ∧ ρ 9 = cap ∧ ρ 10 = target ∧ ρ 11 = phiCnt ∧
      phiCnt + m_rem = target ∧
      d.G.PrimeInvK d.cCfg.κ d.α d.β st ∧
      d.U₀.card - 3 * phiCnt ≤ st.ufans.card ∧
      st.ufans.card ≤ d.U₀.card ∧
      d.G.uncolored st.coloring = d.G.uncolored d.χ₀ ∧
      DictPreservesTagGe2 ds₀ ds⌝ *
    (coloringDS w cH d.cCfg d.G st.coloring ds *
      uCompDS w uH d.cCfg d.uCfg d.G st.coloring (st.ufans.image UComponent.fan) idMap ds *
      sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n idMap st.primed)

private theorem primeLoopInv_zeroCredit (w : ℕ) (d : PrimeCallData) (cH uH sH : ℕ) (ds₀ : DictState)
    (m_rem : ℕ) (ρ : Regs) (ds : DictState) :
    Assn.ZeroCredit (primeLoopInv w d cH uH sH ds₀ m_rem ρ ds) := by
  unfold primeLoopInv
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
        (zeroCredit_sec8Scratch _ _ _ _ _ _ _))

private theorem mul_left_exists {P Q : Assn} {h : Heap} {c : ℤ} (H : (P * Q) h c) :
    ∃ h₁ c₁, P h₁ c₁ := by
  obtain ⟨h₁, _, c₁, _, _, _, _, hP, _⟩ := H; exact ⟨h₁, c₁, hP⟩

private theorem coloringDS_extract_graphInv {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} {h : Heap} {c : ℤ}
    (H : coloringDS w cH cfg G χ ds h c) :
    ∃ uL vL degL activeL actLen, ColoringGraphInv cfg G uL vL degL activeL actLen := by
  rw [coloringDS_eq] at H
  obtain ⟨uL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨vL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨degL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨activeL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨phiL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨actLen, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  exact ⟨uL, vL, degL, activeL, actLen, H.1.1⟩

private theorem coloringDS_read_m {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} {isPriv : ℕ → Bool} {h hf : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (H : coloringDS w cH cfg G χ ds h c) (hin : (h.union hf).In mem) (hok : h.AddrOkO isPriv w) :
    cH + 1 < 2 ^ w ∧ isPriv (cH + 1) = false ∧ mem (cH + 1) = cfg.m ∧
      1 ≤ cfg.m ∧ G.edges = Finset.range cfg.m := by
  rw [coloringDS_eq] at H
  obtain ⟨uL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨vL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨degL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨activeL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨phiL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨actLen, H⟩ := (Assn.iSup_apply _ _ _).mp H
  have hsub : ∀ {A B : Assn} {h₀ : Heap} {c₀ : ℤ},
      (A * B) h₀ c₀ → h₀.In mem → h₀.AddrOkO isPriv w →
      ∃ h₁ c₁, A h₁ c₁ ∧ h₁.In mem ∧ h₁.AddrOkO isPriv w := by
    intro A B h₀ c₀ hAB hin₀ hok₀
    obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, hA, _⟩ := hAB
    exact ⟨h₁, c₁, hA, ((Heap.in_union hd12).mp hin₀).1, (Heap.addrOkO_union.mp hok₀).1⟩
  have hin0 : h.In mem := fun a v ha => hin a v (by simp [Heap.union, ha])
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨h, _, H, hin0, hok⟩ := hsub H hin0 hok
  obtain ⟨⟨hG, _, _⟩, Hhdr⟩ := Assn.pure_mul_apply.mp H
  simp only [ColoringCfg.header, Assn.list] at Hhdr
  obtain ⟨_, htail, _, _, hd_0, rfl, _, _, Htail⟩ := Hhdr
  have hin_t : htail.In mem := ((Heap.in_union hd_0).mp hin0).2
  have hok_t : htail.AddrOkO isPriv w := (Heap.addrOkO_union.mp hok).2
  obtain ⟨h1, _, _, _, hd_1, rfl, _, ⟨rfl, _⟩, _⟩ := Htail
  have h1_in : (Heap.single (cH + 1) cfg.m).In mem := ((Heap.in_union hd_1).mp hin_t).1
  have h1_ok : (Heap.single (cH + 1) cfg.m).AddrOkO isPriv w := (Heap.addrOkO_union.mp hok_t).1
  have hok1 := h1_ok (cH + 1) cfg.m (by simp [Heap.single])
  have hin1 := h1_in (cH + 1) cfg.m (by simp [Heap.single])
  exact ⟨hok1.1, hok1.2, hin1, hG.m_pos, hG.edges_eq⟩

private theorem uCompDSList_extract_inv {w uH : ℕ} {cCfg : ColoringCfg} {uCfg : UCompCfg}
    {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState} {l : List ℕ} {h : Heap} {c : ℤ}
    (H : uCompDSList w uH cCfg uCfg G χ U idMap ds l h c) :
    ∃ freshId freeTop compRecL freeL ownerL,
      UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL ∧
      l.Nodup ∧ l.toFinset = fanIdSet uCfg.m idMap := by
  rw [uCompDSList_eq] at H
  obtain ⟨freshId, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨freeTop, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨compRecL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨freeL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨ownerL, H⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  obtain ⟨_, _, H⟩ := mul_left_exists H
  exact ⟨freshId, freeTop, compRecL, freeL, ownerL, H.1.1, H.1.2.2.2, H.1.2.2.1⟩

/-- Helper: extract a concrete heap & pure facts from `coloringDS` + `uCompDSList` inside
`primeLoopInv`. -/
private theorem primeLoopInv_extract_data {w : ℕ} {d : PrimeCallData} {cH uH sH : ℕ}
    {st : PrimeState ℕ ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {h : Heap} {c : ℤ}
    (H : (coloringDS w cH d.cCfg d.G st.coloring ds *
      uCompDS w uH d.cCfg d.uCfg d.G st.coloring (st.ufans.image UComponent.fan) idMap ds *
      sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n idMap st.primed) h c)
    (hdeg : ∀ v < d.cCfg.n, d.G.deg v ≤ d.Δ) (hκ2Δ : d.cCfg.κ ≤ 2 * d.Δ)
    (hlam : 1 ≤ d.U₀.card) (hinv : d.G.PrimeInvK d.cCfg.κ d.α d.β st)
    (hUbig : d.U₀.card ≤ 2 * st.ufans.card)
    (hΦsmall : 48 * d.Δ * st.primed.card ≤ d.U₀.card) :
    ∃ l : List ℕ,
      (coloringDS w cH d.cCfg d.G st.coloring ds *
        uCompDSList w uH d.cCfg d.uCfg d.G st.coloring (st.ufans.image UComponent.fan) idMap ds l *
        sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n idMap st.primed) h c ∧
      l.length = st.ufans.card ∧
      (∀ u < l.length, ∃ f, idMap (l.getD u 0) = some (.fan f) ∧ f ∈ st.ufans) ∧
      ∃ Good : Finset ℕ, Good ⊆ Finset.range l.length ∧
        (∀ u ∈ Good, ∃ f, idMap (l.getD u 0) = some (.fan f) ∧
          (d.G.primeUFansStepK d.cCfg.κ d.U₀.card d.α d.β st f).2.1 = true) ∧
        (1 / 4 : ℝ) * (l.length : ℝ) ≤ (Good.card : ℝ) := by
  obtain ⟨h12, h3, c12, c3, hd12_3, rfl, rfl, H12, H3⟩ := H
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, H1, H2⟩ := H12
  obtain ⟨uL, vL, degL, activeL, actLen, hG⟩ := coloringDS_extract_graphInv H1
  have H2' := uCompDS_to_list w uH d.cCfg d.uCfg d.G st.coloring
    (st.ufans.image UComponent.fan) idMap ds h2 c2 H2
  obtain ⟨l, H2l⟩ := (Assn.iSup_apply _ _ _).mp H2'
  obtain ⟨freshId, freeTop, compRecL, freeL, ownerL, hI, hnd, hset⟩ := uCompDSList_extract_inv H2l
  obtain ⟨hlen, hall, Good, hGsub, hGmem, hGcard⟩ :=
    primeUFans_good_card hG hI hnd hset hdeg hκ2Δ hlam hinv hUbig hΦsmall
  exact ⟨l, ⟨h1.union h2, h3, c1 + c2, c3, hd12_3, rfl, rfl,
    ⟨h1, h2, c1, c2, hd12, rfl, rfl, H1, H2l⟩, H3⟩, hlen, hall, Good, hGsub, hGmem, hGcard⟩

private def primePreStmt : Stmt :=
  let s1 : Stmt := .assign 8 (.load (.bin .add (.reg 0) (.const 1)))
  let s2 : Stmt := .assign 9 (.bin .div (.bin .mul (.const 128) (.reg 8)) (.reg 4))
  let s3 : Stmt := .assign 10 (.bin .div (.bin .sub (.bin .add (.reg 4) (.bin .mul (.const 48) (.reg 3))) (.const 1)) (.bin .mul (.const 48) (.reg 3)))
  let s4 : Stmt := .assign 11 (.const 0)
  .seq (.seq (.seq s1 s2) s3) s4

private def primeGuardExpr : Expr := .bin .lt (.reg 11) (.reg 10)

private def primeTailStmt (fIter : ℕ) : Stmt :=
  .seq (.call 14 fIter [.reg 0, .reg 1, .reg 2, .reg 13, .reg 9, .reg 6, .reg 7])
    (.cond (.bin .lt (.const 0) (.reg 14)) (.assign 11 (.bin .add (.reg 11) (.const 1))) .nop)

private def primeLoopStmt (fFanCount fRbm fIter : ℕ) : Stmt :=
  .loop primeGuardExpr
    (.seq (.call 12 fFanCount [.reg 1])
      (.seq (.call 13 fRbm [.reg 12, .reg 5]) (primeTailStmt fIter)))

private theorem primeUFansPrefix_otri {w : ℕ} {dp : RDictProcs} {p : Program}
    (isPriv : ℕ → Bool) {d : PrimeCallData} {cH uH sH : ℕ} {ds : DictState}
    (hΔ : 1 ≤ d.Δ) (hlam : 1 ≤ d.U₀.card)
    (hm128 : 128 * d.cCfg.m < 2 ^ w) (hlamΔw : d.U₀.card + 48 * d.Δ < 2 ^ w) (hw2 : 2 < 2 ^ w)
    (hinv0 : d.G.PrimeInvK d.cCfg.κ d.α d.β ⟨d.χ₀, d.U₀, ∅⟩) :
    let O := rdictOracle w dp isPriv
    OTri O w p
      (fun ρ ds' => $ (50 : ℤ) *
        (⌜ρ = argRegs [cH, uH, sH, d.Δ, d.U₀.card, 2 ^ d.b - 1, d.α, d.β] ∧ ds' = ds⌝ *
          (coloringDS w cH d.cCfg d.G d.χ₀ ds *
            uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
            sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n d.idMap₀ ∅)))
      primePreStmt
      (outcomePostO (primeLoopInv w d cH uH sH ds (primeTarget d.Δ d.U₀.card)) fun _ _ _ => ⊥) := by
  intro O st ds' ω h hf cr hpre hd hin hok hw
  obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ⟨rfl, rfl⟩, H1⟩ := hpre
  obtain ⟨⟨hρ, hds_eq⟩, Hmem⟩ := Assn.pure_mul_apply.mp H1
  rcases hds_eq with rfl
  simp only [Heap.empty_union] at hd hin hok ⊢
  have hcr0 : c_r = 0 :=
    (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
      (zeroCredit_sec8Scratch _ _ _ _ _ _ _)) h_r c_r Hmem
  obtain ⟨h12, h3, c12, c3, hd12_3, rfl, _, H12, H3⟩ := Hmem
  obtain ⟨h1, h2, c1, c2, hd12, rfl, _, H1c, H2u⟩ := H12
  have hin1 : (h1.union (h2.union (h3.union hf))).In st.mem := by
    simpa only [Heap.union_assoc] using hin
  have hok1 : h1.AddrOkO O.isPriv w := (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hok).1).1
  obtain ⟨hcH1_lt, hcH1_priv, hmem_m, hm_pos, hedges_eq⟩ := coloringDS_read_m H1c hin1 hok1
  have hw1 : 1 < 2 ^ w := by omega
  set lam := d.U₀.card
  set target := primeTarget d.Δ lam
  set cap := d.G.primeCostCap lam
  have hcap_eq : 128 * d.cCfg.m / lam = cap := by
    simp only [cap, primeCostCap, hedges_eq, Finset.card_range]
  have h128_lt : 128 < 2 ^ w := by omega
  have h48_lt : 48 < 2 ^ w := by omega
  have h48Δ_lt : 48 * d.Δ < 2 ^ w := by omega
  have hlam48Δ_lt : lam + 48 * d.Δ < 2 ^ w := by omega
  have hcap_lt : cap < 2 ^ w := by rw [← hcap_eq]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hm128
  have htar_lt : target < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  let s1 : Stmt := .assign 8 (.load (.bin .add (.reg 0) (.const 1)))
  let s2 : Stmt := .assign 9 (.bin .div (.bin .mul (.const 128) (.reg 8)) (.reg 4))
  let s3 : Stmt := .assign 10 (.bin .div (.bin .sub (.bin .add (.reg 4) (.bin .mul (.const 48) (.reg 3))) (.const 1)) (.bin .mul (.const 48) (.reg 3)))
  let s4 : Stmt := .assign 11 (.const 0)
  let st1 : State := { st with regs := Function.update st.regs 8 d.cCfg.m }
  let st2 : State := { st1 with regs := Function.update st1.regs 9 cap }
  let st3 : State := { st2 with regs := Function.update st2.regs 10 target }
  let st4 : State := { st3 with regs := Function.update st3.regs 11 0 }
  have hr1 : RunsO O w p ω s1 st ds' .normal st1 ds' 5 :=
    runsO_assign_iff.mpr ⟨d.cCfg.m, by
      simp [Expr.evalOut, BinOp.eval, hρ, argRegs, hw1, hcH1_lt, hcH1_priv, hmem_m],
      rfl, rfl, rfl, by simp [Expr.size]⟩
  have hst1_4 : st1.regs 4 = lam := by simp [st1, hρ, argRegs, lam]
  have hst1_8 : st1.regs 8 = d.cCfg.m := by simp [st1]
  have hmul_lt : 128 * d.cCfg.m < 2 ^ w := hm128
  have hsub_lt : lam + 48 * d.Δ - 1 < 2 ^ w := by omega
  have hr2 : RunsO O w p ω s2 st1 ds' .normal st2 ds' 6 :=
    runsO_assign_iff.mpr ⟨cap, by
      simp only [Expr.evalOut, BinOp.eval, h128_lt, hst1_8, hst1_4, hmul_lt,
        hcap_eq, hcap_lt, ↓reduceIte],
      rfl, rfl, rfl, by simp [Expr.size]⟩
  have hst2_3 : st2.regs 3 = d.Δ := by simp [st2, st1, hρ, argRegs]
  have hst2_4 : st2.regs 4 = lam := by simp [st2, st1, hρ, argRegs, lam]
  have htar_eq : (lam + 48 * d.Δ - 1) / (48 * d.Δ) = target := rfl
  have hr3 : RunsO O w p ω s3 st2 ds' .normal st3 ds' 12 :=
    runsO_assign_iff.mpr ⟨target, by
      simp only [Expr.evalOut, BinOp.eval, h48_lt, hw1, hst2_3, hst2_4, h48Δ_lt, hlam48Δ_lt,
        hsub_lt, htar_eq, htar_lt, ↓reduceIte],
      rfl, rfl, rfl, by simp [Expr.size]⟩
  have hr4 : RunsO O w p ω s4 st3 ds' .normal st4 ds' 2 :=
    runsO_assign_iff.mpr ⟨0, by simp [Expr.evalOut, show 0 < 2 ^ w by omega],
      rfl, rfl, rfl, by simp [Expr.size]⟩
  have hr12 : RunsO O w p ω (.seq s1 s2) st ds' .normal st2 ds' 12 :=
    runsO_seq_iff.mpr (Or.inr ⟨st1, ds', 5, 6, hr1, hr2, rfl⟩)
  have hr123 : RunsO O w p ω (.seq (.seq s1 s2) s3) st ds' .normal st3 ds' 25 :=
    runsO_seq_iff.mpr (Or.inr ⟨st2, ds', 12, 12, hr12, hr3, rfl⟩)
  have hr1234 : RunsO O w p ω primePreStmt st ds' .normal st4 ds' 28 :=
    runsO_seq_iff.mpr (Or.inr ⟨st3, ds', 25, 2, hr123, hr4, rfl⟩)
  refine ⟨.normal, st4, ds', 28, (h1.union h2).union h3, 0, hr1234, ?_, hd, hin, hok, by omega⟩
  refine Assn.le_mul_gc _ ((h1.union h2).union h3) 0 ?_
  unfold outcomePostO primeLoopInv
  refine (Assn.iSup_apply _ _ _).mpr ⟨⟨d.χ₀, d.U₀, ∅⟩, (Assn.iSup_apply _ _ _).mpr ⟨d.idMap₀, ?_⟩⟩
  refine Assn.pure_mul_apply.mpr ⟨?_, ?_⟩
  · refine ⟨by simp [st4, st3, st2, st1, hρ, argRegs],
      by simp [st4, st3, st2, st1, hρ, argRegs],
      by simp [st4, st3, st2, st1, hρ, argRegs],
      by simp [st4, st3, st2, st1, hρ, argRegs],
      by simp [st4, st3, st2, st1, hρ, argRegs, lam],
      by simp [st4, st3, st2, st1, hρ, argRegs],
      by simp [st4, st3, st2, st1, hρ, argRegs],
      by simp [st4, st3, st2, st1, hρ, argRegs],
      by simp [st4, st3, st2, st1],
      by simp [st4, st3, st2, cap, lam],
      by simp [st4, st3, target, lam],
      by simp [st4], by simp [target, lam], hinv0, by simp, le_rfl, rfl, DictPreservesTagGe2.refl _⟩
  · have hc1 : c1 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h1 c1 H1c
    have hc2 : c2 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h2 c2 H2u
    have hc3 : c3 = 0 := zeroCredit_sec8Scratch _ _ _ _ _ _ _ h3 c3 H3
    exact ⟨h1.union h2, h3, 0, 0, hd12_3, rfl, rfl,
      ⟨h1, h2, 0, 0, hd12, rfl, rfl, hc1 ▸ H1c, hc2 ▸ H2u⟩, hc3 ▸ H3⟩

/-- Helper: execute `primeTailStmt fIter` on a sampled fan index `u < l.length`, restoring
`primeLoopInv` with remaining budget `m - 1` (on success) or `m` (on failure). -/
private theorem primeUFans_runTail {w : ℕ} {dp : RDictProcs} {p : Program}
    {fIter capMax cDel : ℕ} {isPriv : ℕ → Bool}
    (hIter : OMeets (rdictOracle w dp isPriv) w p fIter
      ((primeIterStepSpec w).withCost fun (_, _, _, G, _, _, _, _, lam, _, _) _ =>
        5360 * G.primeCostCap lam + 7 * cDel + 4650))
    {d : PrimeCallData} {cH uH sH m : ℕ} {ds₀ ds' : DictState} {ρ : Regs}
    {stP : PrimeState ℕ ℕ} {idMap : ℕ → Option (UComponent ℕ ℕ)} {l : List ℕ}
    {st_pre : State} {h_m h_qg hf : Heap}
    (hlamΔw : d.U₀.card + 48 * d.Δ < 2 ^ w) (hw2 : 2 < 2 ^ w) (hbw : d.b ≤ w)
    (hcapMax : d.G.primeCostCap d.U₀.card ≤ capMax)
    (hρ0 : ρ 0 = cH) (hρ1 : ρ 1 = uH) (hρ2 : ρ 2 = sH) (hρ3 : ρ 3 = d.Δ)
    (hρ4 : ρ 4 = d.U₀.card) (hρ5 : ρ 5 = 2 ^ d.b - 1) (hρ6 : ρ 6 = d.α) (hρ7 : ρ 7 = d.β)
    (hρ8 : ρ 8 = d.cCfg.m) (hρ9 : ρ 9 = d.G.primeCostCap d.U₀.card)
    (hρ10 : ρ 10 = primeTarget d.Δ d.U₀.card) (hρ11 : ρ 11 = stP.primed.card)
    (hsum : stP.primed.card + m = primeTarget d.Δ d.U₀.card)
    (hinvP : d.G.PrimeInvK d.cCfg.κ d.α d.β stP)
    (hUlow : d.U₀.card - 3 * stP.primed.card ≤ stP.ufans.card)
    (hUhi : stP.ufans.card ≤ d.U₀.card)
    (huncol : d.G.uncolored stP.coloring = d.G.uncolored d.χ₀)
    (hpresP : DictPreservesTagGe2 ds₀ ds')
    (hΦlt : stP.primed.card < primeTarget d.Δ d.U₀.card)
    (hregs_pre : st_pre.regs = Function.update ρ 12 stP.ufans.card)
    (hw_pre : WordsOk w st_pre)
    (hl_len_le : l.length ≤ 2 ^ d.b)
    (H_mem_l : (coloringDS w cH d.cCfg d.G stP.coloring ds' *
      uCompDSList w uH d.cCfg d.uCfg d.G stP.coloring (stP.ufans.image UComponent.fan) idMap ds' l *
      sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n idMap stP.primed) h_m 0)
    (hd_m_gf : h_m.Disjoint (h_qg.union hf))
    (hd_qg_hf : h_qg.Disjoint hf)
    (hin_m_gf : (h_m.union (h_qg.union hf)).In st_pre.mem)
    (hok_m : h_m.AddrOkO (rdictOracle w dp isPriv).isPriv w)
    (hok_qg : h_qg.AddrOkO (rdictOracle w dp isPriv).isPriv w)
    {u : ℕ} (hu : u < l.length) (pos' : ℕ) (ω' : ℕ → Bool)
    (fan : UFan ℕ ℕ) (hmap_f : idMap (l.getD u 0) = some (.fan fan)) (hfU : fan ∈ stP.ufans) :
    let O := rdictOracle w dp isPriv
    let lam := d.U₀.card
    let st_u : State := { st_pre with regs := Function.update st_pre.regs 13 u, pos := pos' }
    let res := d.G.primeUFansStepK d.cCfg.κ lam d.α d.β stP fan
    let j := if res.2.1 then m - 1 else m
    ∃ o₁ st₁ ds₁ kt h₁, RunsO O w p ω' (primeTailStmt fIter) st_u ds' o₁ st₁ ds₁ kt ∧
      kt ≤ 5360 * capMax + 7 * cDel + 4680 ∧
      ((outcomePostO (fun ρ' ds'' => primeLoopInv w d cH uH sH ds₀ j ρ' ds'')
          (fun _ _ _ => ⊥) o₁ st₁.regs ds₁ * Assn.gc) h₁ 0) ∧
      h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w := by
  intro O lam st_u res j
  have hw1 : 1 < 2 ^ w := by omega
  let cap := d.G.primeCostCap d.U₀.card
  let target := primeTarget d.Δ d.U₀.card
  have hu_lt_w : u < 2 ^ w :=
    lt_of_lt_of_le (lt_of_lt_of_le (by omega : u < 2 ^ d.b) (Nat.pow_le_pow_right (by norm_num) hbw)) le_rfl
  have hw_u : WordsOk w st_u :=
    ⟨fun i => by by_cases hi : i = 13 <;> simp [st_u, hi, hu_lt_w, hw_pre.1], hw_pre.2⟩
  have hIterCall := OTri.call (O := O) (w := w) (p := p) (f := fIter) (r := 14)
    (args := [.reg 0, .reg 1, .reg 2, .reg 13, .reg 9, .reg 6, .reg 7]) hIter
    (x := (d.cCfg, d.uCfg, d.sCfg, d.G, stP, idMap, l, fan, lam, d.α, d.β))
    (vs := [cH, uH, sH, u, cap, d.α, d.β]) (ρ := st_u.regs) (ds := ds')
    (c := 8) (F := 1)
    (fun st' _ _ hρ' _ _ _ => by
      simp [WordRAM.evalArgsOut, Expr.evalOut, hρ', st_u, hregs_pre, hρ0, hρ1, hρ2, hρ9,
        hρ6, hρ7, cap])
  let C_it : ℕ := 5360 * cap + 7 * cDel + 4650
  have hpre_it : (⌜st_u.regs = st_u.regs ∧ ds' = ds'⌝ * $ (8 : ℤ) *
      (((primeIterStepSpec w).withCost fun (_, _, _, G, _, _, _, _, lam, _, _) _ =>
        5360 * G.primeCostCap lam + 7 * cDel + 4650).pre
        (d.cCfg, d.uCfg, d.sCfg, d.G, stP, idMap, l, fan, lam, d.α, d.β)
        [cH, uH, sH, u, cap, d.α, d.β] ds' * 1)) h_m (8 + C_it) := by
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    refine ⟨h_m, Heap.empty, C_it, 0, Heap.disjoint_empty_right h_m, by simp, by omega, ?_, ⟨rfl, rfl⟩⟩
    simp only [OSpec.withCost, primeIterStepSpec]
    refine ⟨h_m, Heap.empty, 0, C_it, Heap.disjoint_empty_right h_m, by simp, by omega, ?_, ⟨rfl, rfl⟩⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨cH, (Assn.iSup_apply _ _ _).mpr ⟨uH,
      (Assn.iSup_apply _ _ _).mpr ⟨sH, (Assn.iSup_apply _ _ _).mpr ⟨u, ?_⟩⟩⟩⟩
    simpa only [mul_assoc] using
      Assn.pure_mul_apply.mpr ⟨⟨rfl, hinvP, hu, hmap_f, hfU, hw2⟩,
        by simpa only [mul_assoc] using H_mem_l⟩
  obtain ⟨o_it, st_it, ds_it, k_it, h_it, c_it, hr_it, hq_it, hd_it, hin_it, hok_it, hk_it⟩ :=
    hIterCall st_u ds' ω' h_m (h_qg.union hf) (8 + C_it) hpre_it hd_m_gf hin_m_gf hok_m hw_u
  obtain ⟨h_ia, h_ig, c_ia, c_ig, hd_iag, rfl, rfl, hq_ia, hc_ig⟩ := hq_it
  obtain ⟨ok_v, hq_ok⟩ := (Assn.iSup_apply _ _ _).mp hq_ia
  obtain ⟨⟨ho_it, hregs_it⟩, hq_ibody⟩ := Assn.pure_credits_apply.mp hq_ok
  rcases ho_it with rfl
  obtain ⟨h_ip, h_i1, c_ip, c_i1, hd_ip1, rfl, hc_ia_eq, H_ip, ⟨hi1e, hci1⟩⟩ := hq_ibody
  subst hi1e; subst hci1
  simp only [Heap.union_empty, add_zero] at hd_iag hd_it hin_it hok_it hc_ia_eq ⊢
  obtain ⟨cH', H_ip⟩ := (Assn.iSup_apply _ _ _).mp H_ip
  obtain ⟨uH', H_ip⟩ := (Assn.iSup_apply _ _ _).mp H_ip
  obtain ⟨sH', H_ip⟩ := (Assn.iSup_apply _ _ _).mp H_ip
  obtain ⟨u', H_ip⟩ := (Assn.iSup_apply _ _ _).mp H_ip
  obtain ⟨idMap', H_ip⟩ := (Assn.iSup_apply _ _ _).mp H_ip
  obtain ⟨⟨hargs_eq, hok_eq, _, hpres_it⟩, H_mem_it'⟩ :=
    Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using H_ip)
  have H_mem_it : (coloringDS w cH' d.cCfg d.G res.1.coloring ds_it *
      uCompDS w uH' d.cCfg d.uCfg d.G res.1.coloring (res.1.ufans.image UComponent.fan) idMap' ds_it *
      sec8Scratch w sH' d.sCfg d.cCfg.m d.cCfg.n idMap' res.1.primed) h_ip c_ip := by
    simpa only [mul_assoc] using H_mem_it'
  have hcH' : cH' = cH := (List.cons.inj hargs_eq).1.symm
  have huH' : uH' = uH := (List.cons.inj (List.cons.inj hargs_eq).2).1.symm
  have hsH' : sH' = sH := (List.cons.inj (List.cons.inj (List.cons.inj hargs_eq).2).2).1.symm
  subst cH'; subst uH'; subst sH'
  have hc_ip0 : c_ip = 0 :=
    (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
      (zeroCredit_sec8Scratch _ _ _ _ _ _ _)) h_ip c_ip H_mem_it
  have hc_ig0 : 0 ≤ c_ig := hc_ig
  have hk_it_le : k_it ≤ C_it + 8 := by
    have : argsSize [.reg 0, .reg 1, .reg 2, .reg 13, .reg 9, .reg 6, .reg 7] = 7 := rfl
    omega
  have hspec := primeUFansStepK_spec (lam0 := lam) hinvP hfU
  let sCond : Stmt := .cond (.bin .lt (.const 0) (.reg 14))
    (.assign 11 (.bin .add (.reg 11) (.const 1))) .nop
  have hregs_it_14 : st_it.regs 14 = if res.2.1 then 1 else 0 := by
    simp [hregs_it, hok_eq, res]
  have hregs_it_other : ∀ i, i ≠ 14 → i ≠ 13 → i ≠ 12 → st_it.regs i = ρ i := by
    intro i h14 h13 h12
    simp [hregs_it, st_u, hregs_pre, h14, h13, h12]
  have hhd_it_split := Heap.disjoint_union_right.mp hd_it
  have hhd_tot : ((h_ip.union h_ig).union h_qg).Disjoint hf :=
    Heap.disjoint_union_left.mpr ⟨hhd_it_split.2, hd_qg_hf⟩
  have hin_tot : (((h_ip.union h_ig).union h_qg).union hf).In st_it.mem := by
    rwa [Heap.union_assoc]
  have hok_tot : ((h_ip.union h_ig).union h_qg).AddrOkO O.isPriv w :=
    Heap.addrOkO_union.mpr ⟨hok_it, hok_qg⟩
  cases hres_b : res.2.1 with
  | true =>
    have hok1 : st_it.regs 14 = 1 := by simp [hregs_it_14, hres_b]
    have hcond_ev : (Expr.bin .lt (.const 0) (.reg 14)).evalOut w O.isPriv st_it = some 1 := by
      simp [Expr.evalOut, BinOp.eval, hok1, show 0 < 2 ^ w by omega, hw1]
    have hphi1_lt : stP.primed.card + 1 < 2 ^ w := by
      have ht_lt : target < 2 ^ w := by
        have : target ≤ lam + 48 * d.Δ - 1 := Nat.div_le_self _ _
        omega
      omega
    let st_fin : State := { st_it with regs := Function.update st_it.regs 11 (stP.primed.card + 1) }
    have hassign_run : RunsO O w p ω' (.assign 11 (.bin .add (.reg 11) (.const 1)))
        st_it ds_it .normal st_fin ds_it 4 :=
      runsO_assign_iff.mpr ⟨stP.primed.card + 1, by
        simp [Expr.evalOut, BinOp.eval, hregs_it_other 11 (by decide) (by decide) (by decide),
          hρ11, hw1, hphi1_lt], rfl, rfl, rfl, by simp [Expr.size]⟩
    have hcond_run : RunsO O w p ω' sCond st_it ds_it .normal st_fin ds_it 8 :=
      runsO_cond_iff.mpr ⟨1, 4, hcond_ev, by simpa using hassign_run, by simp [Expr.size]⟩
    have hseq_run : RunsO O w p ω' (primeTailStmt fIter) st_u ds' .normal st_fin ds_it (k_it + 8 + 1) :=
      runsO_seq_iff.mpr (Or.inr ⟨st_it, ds_it, k_it, 8, hr_it, hcond_run, rfl⟩)
    have hres_true := hspec.2.2.2.2.2 hres_b
    have hU1 : stP.ufans.card - 3 ≤ res.1.ufans.card := hres_true.1
    have hU2 : res.1.ufans.card ≤ stP.ufans.card := hres_true.2.1
    have hΦ1 : res.1.primed.card = stP.primed.card + 1 := hres_true.2.2
    refine ⟨.normal, st_fin, ds_it, k_it + 8 + 1, (h_ip.union h_ig).union h_qg, hseq_run,
      by dsimp only [C_it] at hk_it_le; have : cap ≤ capMax := hcapMax; omega, ?_,
      hhd_tot, hin_tot, hok_tot⟩
    refine ⟨h_ip, h_ig.union h_qg, 0, 0,
      Heap.disjoint_union_right.mpr ⟨hd_iag, (Heap.disjoint_union_left.mp hhd_it_split.1).1⟩,
      by rw [Heap.union_assoc], rfl, ?_, le_rfl⟩
    unfold outcomePostO primeLoopInv
    refine (Assn.iSup_apply _ _ _).mpr ⟨res.1, (Assn.iSup_apply _ _ _).mpr ⟨idMap', ?_⟩⟩
    refine Assn.pure_mul_apply.mpr ⟨?_, hc_ip0 ▸ H_mem_it⟩
    refine ⟨by simp [st_fin, hregs_it_other 0 (by decide) (by decide) (by decide), hρ0],
      by simp [st_fin, hregs_it_other 1 (by decide) (by decide) (by decide), hρ1],
      by simp [st_fin, hregs_it_other 2 (by decide) (by decide) (by decide), hρ2],
      by simp [st_fin, hregs_it_other 3 (by decide) (by decide) (by decide), hρ3],
      by simp [st_fin, hregs_it_other 4 (by decide) (by decide) (by decide), hρ4],
      by simp [st_fin, hregs_it_other 5 (by decide) (by decide) (by decide), hρ5],
      by simp [st_fin, hregs_it_other 6 (by decide) (by decide) (by decide), hρ6],
      by simp [st_fin, hregs_it_other 7 (by decide) (by decide) (by decide), hρ7],
      by simp [st_fin, hregs_it_other 8 (by decide) (by decide) (by decide), hρ8],
      by simp [st_fin, hregs_it_other 9 (by decide) (by decide) (by decide), hρ9],
      by simp [st_fin, hregs_it_other 10 (by decide) (by decide) (by decide), hρ10],
      by simp [st_fin, hΦ1],
      by dsimp only [j]; simp only [hres_b, ↓reduceIte]; omega,
      hspec.1, by omega, by omega, hspec.2.1.trans huncol, hpresP.trans hpres_it⟩
  | false =>
    have hok0 : st_it.regs 14 = 0 := by simp [hregs_it_14, hres_b]
    have hcond_ev : (Expr.bin .lt (.const 0) (.reg 14)).evalOut w O.isPriv st_it = some 0 := by
      simp [Expr.evalOut, BinOp.eval, hok0, show 0 < 2 ^ w by omega]
    have hcond_run : RunsO O w p ω' sCond st_it ds_it .normal st_it ds_it 5 :=
      runsO_cond_iff.mpr ⟨0, 1, hcond_ev,
        by simpa using (runsO_nop_iff (O := O) (w := w) (p := p) (ω := ω')).mpr ⟨rfl, rfl, rfl, rfl⟩,
        by simp [Expr.size]⟩
    have hseq_run : RunsO O w p ω' (primeTailStmt fIter) st_u ds' .normal st_it ds_it (k_it + 5 + 1) :=
      runsO_seq_iff.mpr (Or.inr ⟨st_it, ds_it, k_it, 5, hr_it, hcond_run, rfl⟩)
    have hres_eq : res.1 = stP := hspec.2.2.2.2.1 hres_b
    refine ⟨.normal, st_it, ds_it, k_it + 5 + 1, (h_ip.union h_ig).union h_qg, hseq_run,
      by dsimp only [C_it] at hk_it_le; have : cap ≤ capMax := hcapMax; omega, ?_,
      hhd_tot, hin_tot, hok_tot⟩
    refine ⟨h_ip, h_ig.union h_qg, 0, 0,
      Heap.disjoint_union_right.mpr ⟨hd_iag, (Heap.disjoint_union_left.mp hhd_it_split.1).1⟩,
      by rw [Heap.union_assoc], rfl, ?_, le_rfl⟩
    unfold outcomePostO primeLoopInv
    refine (Assn.iSup_apply _ _ _).mpr ⟨res.1, (Assn.iSup_apply _ _ _).mpr ⟨idMap', ?_⟩⟩
    refine Assn.pure_mul_apply.mpr ⟨?_, hc_ip0 ▸ H_mem_it⟩
    refine ⟨by simp [hregs_it_other 0 (by decide) (by decide) (by decide), hρ0],
      by simp [hregs_it_other 1 (by decide) (by decide) (by decide), hρ1],
      by simp [hregs_it_other 2 (by decide) (by decide) (by decide), hρ2],
      by simp [hregs_it_other 3 (by decide) (by decide) (by decide), hρ3],
      by simp [hregs_it_other 4 (by decide) (by decide) (by decide), hρ4],
      by simp [hregs_it_other 5 (by decide) (by decide) (by decide), hρ5],
      by simp [hregs_it_other 6 (by decide) (by decide) (by decide), hρ6],
      by simp [hregs_it_other 7 (by decide) (by decide) (by decide), hρ7],
      by simp [hregs_it_other 8 (by decide) (by decide) (by decide), hρ8],
      by simp [hregs_it_other 9 (by decide) (by decide) (by decide), hρ9],
      by simp [hregs_it_other 10 (by decide) (by decide) (by decide), hρ10],
      by rw [hres_eq]; exact (hregs_it_other 11 (by decide) (by decide) (by decide)).trans hρ11,
      by dsimp only [j]; simp only [hres_b, Bool.false_eq_true, ↓reduceIte]; rw [hres_eq]; omega,
      hspec.1, by rw [hres_eq]; exact hUlow, by rw [hres_eq]; exact hUhi, hspec.2.1.trans huncol,
      hpresP.trans hpres_it⟩

private theorem primeUFansLoop_binom {w : ℕ} {dp : RDictProcs} {p : Program}
    {fFanCount fRbm fIter cDel capMax : ℕ}
    (hrbm_nh : dp.isHash fRbm = false)
    (hrbm : p.procs[fRbm]? = some randBelowMask)
    (isPriv : ℕ → Bool)
    (hFanCount : OMeets (rdictOracle w dp isPriv) w p fFanCount
      (((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hIter : OMeets (rdictOracle w dp isPriv) w p fIter
      ((primeIterStepSpec w).withCost fun (_, _, _, G, _, _, _, _, lam, _, _) _ =>
        5360 * G.primeCostCap lam + 7 * cDel + 4650))
    {d : PrimeCallData} {cH uH sH : ℕ}
    (hΔ : 1 ≤ d.Δ) (hκ2Δ : d.cCfg.κ ≤ 2 * d.Δ) (hdeg : ∀ v < d.cCfg.n, d.G.deg v ≤ d.Δ)
    (hlam : 1 ≤ d.U₀.card) (hlam_b : d.U₀.card ≤ 2 ^ d.b) (hb_4lam : 2 ^ d.b ≤ 4 * d.U₀.card)
    (hbw : d.b ≤ w) (hlamΔw : d.U₀.card + 48 * d.Δ < 2 ^ w) (hw2 : 2 < 2 ^ w)
    (hcapMax : d.G.primeCostCap d.U₀.card ≤ capMax) (ds₀ : DictState) :
    let O := rdictOracle w dp isPriv
    OTriBinom O w p (5360 * capMax + 7 * cDel + 4760) primePEff (primeTarget d.Δ d.U₀.card) 100
      (primeLoopInv w d cH uH sH ds₀ (primeTarget d.Δ d.U₀.card)) (primeLoopStmt fFanCount fRbm fIter)
      (fun m' d' o ρ ds' =>
        ⌜d' = 100 - (primeGuardExpr.size + 1)⌝ *
        outcomePostO (fun ρ' ds'' => ⌜m' = 0⌝ * primeLoopInv w d cH uH sH ds₀ 0 ρ' ds'')
          (fun _ _ _ => ⊥) o ρ ds') := by
  classical
  intro O
  have hOrbm : O.call fRbm = none := rdictOracle_call_of_not_isHash hrbm_nh
  have hw1 : 1 < 2 ^ w := by omega
  set lam := d.U₀.card
  set target := primeTarget d.Δ lam
  set cap := d.G.primeCostCap lam
  let pQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hraw := OTriBinom.loop_randBelowMask_pre (O := O) (w := w) (p := p)
    (e := primeGuardExpr) (pre_in := .call 12 fFanCount [.reg 1]) (r := 13) (rbm := fRbm)
    (ek := .reg 12) (emask := .reg 5) (t := primeTailStmt fIter)
    (c_mask := 8) (C_pre := 45) (C_t := 5360 * capMax + 7 * cDel + 4680)
    (by omega : 1 ≤ 8) (primeLoopInv w d cH uH sH ds₀)
    (Q := fun m' o ρ ds' =>
      outcomePostO (fun ρ' ds'' => ⌜m' = 0⌝ * primeLoopInv w d cH uH sH ds₀ 0 ρ' ds'')
        (fun _ _ _ => ⊥) o ρ ds')
    (pProb := pQuarter) hOrbm hrbm
    (fun m ρ ds' => by
      refine ⟨if 0 < m then 1 else 0, ?_, ?_, ?_⟩
      · -- Guard evaluation `primeGuardExpr = (ρ 11 < ρ 10)`
        intro st h c hρ hH _ _
        obtain ⟨h', _, c', _, _, _, _, hH, _⟩ := hH
        unfold primeLoopInv at hH
        obtain ⟨stP, H1⟩ := (Assn.iSup_apply _ _ _).mp hH
        obtain ⟨idMap, H2⟩ := (Assn.iSup_apply _ _ _).mp H1
        obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, h10, h11, hsum, _, _, _, _, _⟩, _⟩ :=
          Assn.pure_mul_apply.mp H2
        simp only [primeGuardExpr, Expr.evalOut, BinOp.eval, hρ, h10, h11]
        have hiff : stP.primed.card < primeTarget d.Δ d.U₀.card ↔ 0 < m := by omega
        by_cases hm : 0 < m
        · simp [hm, hiff.mpr hm, hw1]
        · simp [hm, mt hiff.mp hm, show (0 : ℕ) < 2 ^ w by omega]
      · -- Guard is 0: `m = 0`, exit loop
        intro hv
        have hm0 : m = 0 := by split_ifs at hv; omega
        subst hm0
        intro h c H
        exact Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mpr ⟨rfl, H⟩)
      · -- Guard is nonzero: `0 < m` (`phiCnt < target`)
        intro hv
        have hm_pos : 0 < m := by split_ifs at hv <;> omega
        refine ⟨by omega, fun st h hf cr hcr hpre hd hin hok hw ω => ?_⟩
        obtain ⟨hregs, Hinv⟩ := Assn.pure_mul_apply.mp hpre
        unfold primeLoopInv at Hinv
        obtain ⟨stP, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
        obtain ⟨idMap, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
        obtain ⟨⟨hρ0, hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7, hρ8, hρ9, hρ10, hρ11,
          hsum, hinvP, hUlow, hUhi, huncol, hpresP⟩, Hmem⟩ := Assn.pure_mul_apply.mp Hinv
        have hΦlt : stP.primed.card < target := by dsimp only [target, lam]; omega
        have h48lt : 48 * d.Δ * stP.primed.card < lam := (lt_primeTarget_iff hΔ).mp hΦlt
        have hUbig : lam ≤ 2 * stP.ufans.card := by
          have h6 : 6 * stP.primed.card ≤ 48 * d.Δ * stP.primed.card :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hUpos : 1 ≤ stP.ufans.card := by omega
        -- Step 2a: run `pre_in = (sz := fFanCount(uH))` via `OTri.call hFanCount`
        let F_pre : Assn := coloringDS w cH d.cCfg d.G stP.coloring ds' *
          sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n idMap stP.primed
        have hFanCall := OTri.call (O := O) (w := w) (p := p) (f := fFanCount) (r := 12)
          (args := [.reg 1]) hFanCount
          (x := (d.cCfg, d.uCfg, d.G, stP.coloring, stP.ufans.image UComponent.fan, idMap, ds'))
          (vs := [uH]) (ρ := ρ) (ds := ds') (c := 2) (F := F_pre)
          (fun st' _ _ hρ' _ _ _ => by
            simp [WordRAM.evalArgsOut, Expr.evalOut, hρ', hρ1])
        have hpre_fc : (⌜st.regs = ρ ∧ ds' = ds'⌝ * $ (2 : ℤ) *
            ((((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState).pre
              (d.cCfg, d.uCfg, d.G, stP.coloring, stP.ufans.image UComponent.fan, idMap, ds')
              [uH] ds' * F_pre)) h 32 := by
          obtain ⟨h12, h3, c12, c3, hd12_3, rfl, rfl, H12, H3⟩ := Hmem
          obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, H1, H2⟩ := H12
          have hc1 : c1 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h1 c1 H1
          have hc2 : c2 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h2 c2 H2
          have hc3 : c3 = 0 := zeroCredit_sec8Scratch _ _ _ _ _ _ _ h3 c3 H3
          subst hc1; subst hc2; subst hc3
          have hd_swap : h2.Disjoint (h1.union h3) :=
            Heap.disjoint_union_right.mpr ⟨hd12.symm, (Heap.disjoint_union_left.mp hd12_3).2⟩
          have hunion_eq : (h1.union h2).union h3 = h2.union (h1.union h3) := by
            rw [Heap.union_comm hd12, Heap.union_assoc]
          refine Assn.pure_credits_apply.mpr ⟨⟨hregs, rfl⟩, ?_⟩
          rw [hunion_eq]
          refine ⟨h2, h1.union h3, 30, 0, hd_swap, rfl, by omega, ?_,
            ⟨h1, h3, 0, 0, (Heap.disjoint_union_left.mp hd12_3).1, rfl, rfl, H1, H3⟩⟩
          simp only [Spec.toOSpec, Spec.withCost, uFanCountSpec]
          exact ⟨h2, Heap.empty, 0, 30, Heap.disjoint_empty_right h2, by simp, by omega,
            (Assn.iSup_apply _ _ _).mpr ⟨uH, Assn.pure_mul_apply.mpr ⟨rfl, H2⟩⟩, ⟨rfl, rfl⟩⟩
        obtain ⟨o_pre, st_pre, ds_pre, k_pre, h_pre, c_pre, hr_pre, hq_pre, hd_pre, hin_pre, hok_pre, hk_pre⟩ :=
          hFanCall st ds' ω h hf 32 hpre_fc hd hin hok hw
        obtain ⟨h_qa, h_qg, c_qa, c_qg, hd_qag, rfl, rfl, hq_a, hc_qg⟩ := hq_pre
        obtain ⟨r_sz, hq_r⟩ := (Assn.iSup_apply _ _ _).mp hq_a
        obtain ⟨⟨ho_pre, hregs_pre⟩, hq_body⟩ := Assn.pure_credits_apply.mp hq_r
        rcases ho_pre with rfl
        obtain ⟨h_u2, h_f2, c_u2, c_f2, hd_uf2, rfl, hc_qa_eq, H_u2, H_f2⟩ := hq_body
        obtain ⟨hds_pre, H_u2'⟩ := Assn.pure_mul_apply.mp H_u2
        subst ds_pre
        obtain ⟨uH', H_u2''⟩ := (Assn.iSup_apply _ _ _).mp H_u2'
        obtain ⟨⟨huH_eq, _, hr_sz_card⟩, H_uc⟩ := Assn.pure_mul_apply.mp H_u2''
        have huH' : uH' = uH := (List.cons.inj huH_eq).1.symm
        subst uH'
        have hr_sz_eq : r_sz = stP.ufans.card := by
          rw [hr_sz_card]
          have hfilt : (stP.ufans.image UComponent.fan).filter (fun g => isFanComp g = true) =
              stP.ufans.image UComponent.fan :=
            Finset.filter_true_of_mem fun g hg => by
              obtain ⟨f', _, rfl⟩ := Finset.mem_image.mp hg; rfl
          rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => UComponent.fan.inj h)]
        subst hr_sz_eq
        obtain ⟨h_c2, h_s2, c_c2, c_s2, hd_cs2, rfl, rfl, H_c2, H_s2⟩ := H_f2
        have hc_c2 : c_c2 = 0 := zeroCredit_coloringDS _ _ _ _ _ _ h_c2 c_c2 H_c2
        have hc_u2 : c_u2 = 0 := zeroCredit_uCompDS _ _ _ _ _ _ _ _ _ h_u2 c_u2 H_uc
        have hc_s2 : c_s2 = 0 := zeroCredit_sec8Scratch _ _ _ _ _ _ _ h_s2 c_s2 H_s2
        have hc_qg0 : 0 ≤ c_qg := hc_qg
        have hk_pre_le : k_pre ≤ 45 := by
          have : argsSize [.reg 1] = 1 := rfl
          omega
        have hw_pre : WordsOk w st_pre := (hr_pre.wordsOk hw).1
        -- Reassemble `H_mem_pre : (coloringDS * uCompDS * sec8Scratch) h_m 0`
        let h_m : Heap := (h_c2.union h_u2).union h_s2
        have hd_cu : h_c2.Disjoint h_u2 := (Heap.disjoint_union_right.mp hd_uf2).1.symm
        have hd_us : h_u2.Disjoint h_s2 := (Heap.disjoint_union_right.mp hd_uf2).2
        have hd_cus : (h_c2.union h_u2).Disjoint h_s2 := Heap.disjoint_union_left.mpr ⟨hd_cs2, hd_us⟩
        have hm_eq_uf : h_u2.union (h_c2.union h_s2) = h_m := by
          dsimp only [h_m]
          rw [Heap.union_comm hd_cu, Heap.union_assoc]
        have H_mem_pre : (coloringDS w cH d.cCfg d.G stP.coloring ds' *
            uCompDS w uH d.cCfg d.uCfg d.G stP.coloring (stP.ufans.image UComponent.fan) idMap ds' *
            sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n idMap stP.primed) h_m 0 := by
          refine ⟨h_c2.union h_u2, h_s2, 0, 0, hd_cus, rfl, rfl,
            ⟨h_c2, h_u2, 0, 0, hd_cu, rfl, rfl, hc_c2 ▸ H_c2, hc_u2 ▸ H_uc⟩, hc_s2 ▸ H_s2⟩
        -- Extract ordered fan list `l` and `Good` set via `primeLoopInv_extract_data`
        obtain ⟨l, H_mem_l, hl_len, hl_all, Good, hGood_sub, hGood_mem, hl_good⟩ :=
          primeLoopInv_extract_data H_mem_pre hdeg hκ2Δ hlam hinvP hUbig (by omega)
        have hargs_rbm : WordRAM.evalArgsOut w O.isPriv st_pre [.reg 12, .reg 5] =
            some [l.length, 2 ^ d.b - 1] := by
          simp [WordRAM.evalArgsOut, Expr.evalOut, hregs_pre, hρ5, hl_len]
        -- Helper: run `primeTailStmt fIter` on any `u < l.length`
        have hd_m_gf : h_m.Disjoint (h_qg.union hf) := by
          rw [← hm_eq_uf]
          exact Heap.disjoint_union_right.mpr ⟨hd_qag, (Heap.disjoint_union_left.mp hd_pre).1⟩
        have hin_m_gf : (h_m.union (h_qg.union hf)).In st_pre.mem := by
          rw [← hm_eq_uf, ← Heap.union_assoc]; exact hin_pre
        have hok_m : h_m.AddrOkO O.isPriv w := by
          rw [← hm_eq_uf]; exact (Heap.addrOkO_union.mp hok_pre).1
        have hrun_tail := fun u (hu : u < l.length) (pos' : ℕ) (ω' : ℕ → Bool) fan hmap_f hfU =>
          primeUFans_runTail hIter hlamΔw hw2 hbw hcapMax
            hρ0 hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 hρ7 hρ8 hρ9 hρ10 hρ11 hsum
            hinvP hUlow hUhi huncol hpresP hΦlt hregs_pre hw_pre (by omega)
            H_mem_l hd_m_gf (Heap.disjoint_union_left.mp hd_pre).2 hin_m_gf hok_m
            (Heap.addrOkO_union.mp hok_pre).2 hu pos' ω' fan hmap_f hfU
        -- Assemble all obligations for `loop_randBelowMask_pre`
        refine ⟨st_pre, ds', k_pre, hr_pre, hk_pre_le, hw_pre, l.length, d.b, Good,
          by omega, by omega, by omega, hbw, hw1, hargs_rbm,
          hGood_sub, hl_good, ?_, ?_⟩
        · intro u hu pos' ω'
          obtain ⟨fan, hmap_f, hfU⟩ := hl_all u hu
          obtain ⟨o₁, st₁, ds₁, kt, h₁, hr₁, hkt, hq₁, hd₁, hin₁, hok₁⟩ :=
            hrun_tail u hu pos' ω' fan hmap_f hfU
          refine ⟨o₁, st₁, ds₁, kt, h₁, hr₁, hkt, ?_, hd₁, hin₁, hok₁⟩
          refine Assn.mul_le_mul_of_le (fun h' c' H' => ?_) le_rfl _ _ hq₁
          cases o₁ with
          | returned _ => cases H'
          | normal =>
            refine (Assn.iSup_apply _ _ _).mpr
              ⟨if (d.G.primeUFansStepK d.cCfg.κ lam d.α d.β stP fan).2.1 then m - 1 else m, ?_⟩
            refine Assn.pure_mul_apply.mpr ⟨by split_ifs <;> omega, H'⟩
        · intro u huG pos' ω'
          have hu : u < l.length := Finset.mem_range.mp (hGood_sub huG)
          obtain ⟨fan, hmap_f, hok_true⟩ := hGood_mem u huG
          obtain ⟨fan', hmap_f', hfU'⟩ := hl_all u hu
          rw [hmap_f] at hmap_f'; cases hmap_f'
          obtain ⟨o₁, st₁, ds₁, kt, h₁, hr₁, hkt, hq₁, hd₁, hin₁, hok₁⟩ :=
            hrun_tail u hu pos' ω' fan hmap_f hfU'
          refine ⟨o₁, st₁, ds₁, kt, h₁, hr₁, hkt, ?_, hd₁, hin₁, hok₁⟩
          refine Assn.mul_le_mul_of_le (fun h' c' H' => ?_) le_rfl _ _ hq₁
          cases o₁ with
          | returned _ => cases H'
          | normal =>
            change primeLoopInv w d cH uH sH ds₀
              (if (d.G.primeUFansStepK d.cCfg.κ d.U₀.card d.α d.β stP fan).2.1 then m - 1 else m)
              st₁.regs ds₁ h' c' at H'
            simp only [hok_true, ↓reduceIte] at H'
            refine (Assn.iSup_apply _ _ _).mpr ⟨m - 1, ?_⟩
            exact Assn.pure_mul_apply.mpr ⟨by omega, H'⟩)
    target 100 (by simp [primeGuardExpr, Expr.size])
  refine (hraw.mono_C ?_).mono_p ?_
  · have hgs : primeGuardExpr.size = 3 := rfl
    have has : argsSize [.reg 12, .reg 5] = 2 := rfl
    omega
  · change (primePEff : ℝ) ≤ (1 / 4 : ℝ) / (8 : ℕ)
    simp [primePEff]

/-- **Main specification of `primeUFansProg` (`OMeetsBinom`)**: proves binomial domination of the
raw rejection-sampling + priming iterations with `pEff = 1 / 32`, per-attempt cost
`5360 * capMax + 7 * cDel + 4760`, `m₀ = primeTarget Δ |U₀|`, and deterministic budget `d₀ = 160`. -/
theorem primeUFansProg_omeetsBinom {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fFanCount fRbm fIter cDel capMax : ℕ}
    (hf : dp.isHash f = false) (hrbm_nh : dp.isHash fRbm = false)
    (hp : p.procs[f]? = some (primeUFansProg fFanCount fRbm fIter))
    (hrbm : p.procs[fRbm]? = some randBelowMask)
    (isPriv : ℕ → Bool)
    (hFanCount : OMeets (rdictOracle w dp isPriv) w p fFanCount
      (((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hIter : OMeets (rdictOracle w dp isPriv) w p fIter
      ((primeIterStepSpec w).withCost fun (_, _, _, G, _, _, _, _, lam, _, _) _ =>
        5360 * G.primeCostCap lam + 7 * cDel + 4650)) :
    OMeetsBinom (rdictOracle w dp isPriv) w p f
      (5360 * capMax + 7 * cDel + 4760) primePEff
      (primeUFansPre w capMax) (primeUFansPost w)
      (fun d _ _ => primeTarget d.Δ d.U₀.card)
      (fun _ _ _ => 160) := by
  let O := rdictOracle w dp isPriv
  have hOf : O.call f = none := rdictOracle_call_of_not_isHash hf
  refine OMeetsBinom.of_body hOf hp fun d args ds => ?_
  refine OTriBinom.conseq
    (P := fun ρ ds' => ⨆ cH, ⨆ uH, ⨆ sH,
        ⌜args = [cH, uH, sH, d.Δ, d.U₀.card, 2 ^ d.b - 1, d.α, d.β] ∧
          1 ≤ d.Δ ∧ d.cCfg.κ ≤ 2 * d.Δ ∧ (∀ v < d.cCfg.n, d.G.deg v ≤ d.Δ) ∧
          1 ≤ d.U₀.card ∧ d.U₀.card ≤ 2 ^ d.b ∧ 2 ^ d.b ≤ 4 * d.U₀.card ∧ d.b ≤ w ∧
          128 * d.cCfg.m < 2 ^ w ∧ d.U₀.card + 48 * d.Δ < 2 ^ w ∧ 2 < 2 ^ w ∧
          d.G.PrimeInvK d.cCfg.κ d.α d.β ⟨d.χ₀, d.U₀, ∅⟩ ∧
          d.G.primeCostCap d.U₀.card ≤ capMax⌝ *
        (⌜ρ = argRegs args ∧ ds' = ds⌝ *
          (coloringDS w cH d.cCfg d.G d.χ₀ ds *
            uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
            sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n d.idMap₀ ∅)))
    ?_ (fun ρ ds' => ?_) (fun _ _ _ _ _ => Assn.le_mul_gc _)
  swap
  · intro h c H
    refine Assn.le_mul_gc _ h c ?_
    obtain ⟨⟨hρ, hds⟩, Hpre⟩ := Assn.pure_mul_apply.mp H
    obtain ⟨cH, H1⟩ := (Assn.iSup_apply _ _ _).mp Hpre
    obtain ⟨uH, H2⟩ := (Assn.iSup_apply _ _ _).mp H1
    obtain ⟨sH, H3⟩ := (Assn.iSup_apply _ _ _).mp H2
    refine (Assn.iSup_apply _ _ _).mpr ⟨cH, (Assn.iSup_apply _ _ _).mpr ⟨uH,
      (Assn.iSup_apply _ _ _).mpr ⟨sH, ?_⟩⟩⟩
    obtain ⟨hP, Hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using H3)
    exact Assn.pure_mul_apply.mpr ⟨hP, Assn.pure_mul_apply.mpr ⟨⟨hρ, hds⟩, by simpa only [mul_assoc] using Hmem⟩⟩
  refine OTriBinom.exists_pre fun cH => OTriBinom.exists_pre fun uH => OTriBinom.exists_pre fun sH => ?_
  refine OTriBinom.pure_pre fun ⟨hargs, hΔ, hκ2Δ, hdeg, hlam, hlam_b, hb_4lam, hbw,
      hm128, hlamΔw, hw2, hinv0, hcapMax⟩ => ?_
  subst hargs
  set lam := d.U₀.card
  set target := primeTarget d.Δ lam
  let sRet : Stmt := .ret (.const 0)
  have hbody_eq : primeUFansProg fFanCount fRbm fIter =
      .seq (.assign 8 (.load (.bin .add (.reg 0) (.const 1))))
        (.seq (.assign 9 (.bin .div (.bin .mul (.const 128) (.reg 8)) (.reg 4)))
          (.seq (.assign 10 (.bin .div (.bin .sub (.bin .add (.reg 4) (.bin .mul (.const 48) (.reg 3))) (.const 1)) (.bin .mul (.const 48) (.reg 3))))
            (.seq (.assign 11 (.const 0)) (.seq (primeLoopStmt fFanCount fRbm fIter) sRet)))) := rfl
  rw [hbody_eq]
  refine otriBinom_seq_left_assoc (otriBinom_seq_left_assoc (otriBinom_seq_left_assoc ?_))
  have hpre_otri := primeUFansPrefix_otri (w := w) (dp := dp) (p := p) isPriv
    (d := d) (cH := cH) (uH := uH) (sH := sH) (ds := ds) hΔ hlam hm128 hlamΔw hw2 hinv0
  have hloop_binom := primeUFansLoop_binom (w := w) (dp := dp) (p := p) (cDel := cDel) (capMax := capMax)
    hrbm_nh hrbm isPriv hFanCount hIter (d := d) (cH := cH) (uH := uH) (sH := sH)
    hΔ hκ2Δ hdeg hlam hlam_b hb_4lam hbw hlamΔw hw2 hcapMax ds
  have hpost_zc : ∀ (o : Outcome) (_ : Regs) (ds'' : DictState),
      Assn.ZeroCredit (primeUFansPost w d [cH, uH, sH, d.Δ, lam, 2 ^ d.b - 1, d.α, d.β] ds 0 0 o.value ds'') := by
    intro o _ ds''
    unfold primeUFansPost
    exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _) (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
            (zeroCredit_sec8Scratch _ _ _ _ _ _ _))
  have hret_otri : OTri O w p
      (fun ρ ds' => $ (2 : ℤ) * primeLoopInv w d cH uH sH ds 0 ρ ds')
      sRet
      (fun o _ ds'' => primeUFansPost w d [cH, uH, sH, d.Δ, lam, 2 ^ d.b - 1, d.α, d.β] ds 0 0 o.value ds'') := by
    intro st ds' ω h hf cr hpre hd hin hok hw
    obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ⟨rfl, rfl⟩, Hinv⟩ := hpre
    simp only [Heap.empty_union] at hd hin hok ⊢
    have hcr0 : c_r = 0 := primeLoopInv_zeroCredit w d cH uH sH ds 0 st.regs ds' h_r c_r Hinv
    have hret_run : RunsO O w p ω sRet st ds' (.returned 0) st ds' 2 :=
      runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut, show 0 < 2 ^ w by omega], rfl, rfl, rfl, by simp [Expr.size]⟩
    refine ⟨.returned 0, st, ds', 2, h_r, 0, hret_run, ?_, hd, hin, hok, by omega⟩
    refine Assn.le_mul_gc _ h_r 0 ?_
    unfold primeLoopInv at Hinv
    obtain ⟨stP, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
    obtain ⟨idMap, Hinv⟩ := (Assn.iSup_apply _ _ _).mp Hinv
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, hsum, hinvP, hUlow, hUhi, huncol, hpresP⟩, Hmem⟩ :=
      Assn.pure_mul_apply.mp Hinv
    have hcard_eq : stP.primed.card = target := by dsimp only [target, lam]; omega
    unfold primeUFansPost
    refine (Assn.iSup_apply _ _ _).mpr ⟨cH, (Assn.iSup_apply _ _ _).mpr ⟨uH,
      (Assn.iSup_apply _ _ _).mpr ⟨sH, (Assn.iSup_apply _ _ _).mpr ⟨stP,
      (Assn.iSup_apply _ _ _).mpr ⟨idMap, ?_⟩⟩⟩⟩⟩
    refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl, rfl, hinvP, hcard_eq,
      by dsimp only [target, lam] at hcard_eq; rw [← hcard_eq]; exact hUlow, hUhi, huncol, hpresP⟩, ?_⟩
    rw [← hcr0]; exact Hmem
  have hloop_ret :
      OTriBinom O w p (5360 * capMax + 7 * cDel + 4760) primePEff target 101
        (primeLoopInv w d cH uH sH ds target) (.seq (primeLoopStmt fFanCount fRbm fIter) sRet)
        (fun m' d' o _ ds' => primeUFansPost w d [cH, uH, sH, d.Δ, lam, 2 ^ d.b - 1, d.α, d.β] ds m' d' o.value ds') := by
    refine OTriBinom.seq hloop_binom (fun m₁ d₁ => ?_) (fun _ _ _ _ _ h c H => by
      obtain ⟨_, hbot⟩ := Assn.pure_mul_apply.mp H; cases hbot)
    refine OTriBinom.pure_pre fun hd1 => ?_
    refine OTriBinom.pure_pre fun hm1 => ?_
    subst hm1
    have h2le : 2 ≤ d₁ := by simp [primeGuardExpr, Expr.size] at hd1; omega
    refine (OTriBinom.of_otri (C := 5360 * capMax + 7 * cDel + 4760) (pEff := primePEff)
      (m₀ := 0) h2le hret_otri hpost_zc).mono_post fun m' d' o _ ds' h c H => ?_
    obtain ⟨⟨rfl, _⟩, Hpost⟩ := Assn.pure_mul_apply.mp H
    exact Assn.le_mul_gc _ h c Hpost
  have hpre_post_zc : ∀ (o : Outcome) (ρ : Regs) (ds' : DictState),
      Assn.ZeroCredit (outcomePostO (primeLoopInv w d cH uH sH ds target) (fun _ _ _ => ⊥) o ρ ds') := by
    intro o ρ ds'
    cases o with
    | normal => exact primeLoopInv_zeroCredit w d cH uH sH ds target ρ ds'
    | returned _ => intro _ _ h; cases h
  have hfull :
      OTriBinom O w p (5360 * capMax + 7 * cDel + 4760) primePEff target (50 + 101 + 1)
        (fun ρ ds' => ⌜ρ = argRegs [cH, uH, sH, d.Δ, lam, 2 ^ d.b - 1, d.α, d.β] ∧ ds' = ds⌝ *
          (coloringDS w cH d.cCfg d.G d.χ₀ ds *
            uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
            sec8Scratch w sH d.sCfg d.cCfg.m d.cCfg.n d.idMap₀ ∅))
        (.seq primePreStmt (.seq (primeLoopStmt fFanCount fRbm fIter) sRet))
        (fun m' d' o _ ds' => primeUFansPost w d [cH, uH, sH, d.Δ, lam, 2 ^ d.b - 1, d.α, d.β] ds m' d' o.value ds') := by
    have hpre_b := OTriBinom.of_otri (C := 5360 * capMax + 7 * cDel + 4760) (pEff := primePEff)
      (m₀ := target) (d₀ := 50 + 101) (by omega : 50 ≤ 50 + 101) hpre_otri hpre_post_zc
    refine OTriBinom.seq hpre_b (fun m₁ d₁ => ?_) (fun _ _ _ _ _ h c H => by
      obtain ⟨_, hbot⟩ := Assn.pure_mul_apply.mp H; cases hbot)
    refine OTriBinom.pure_pre fun ⟨hm1, hd1⟩ => ?_
    subst hm1
    exact hloop_ret.mono_d (by omega)
  exact hfull.mono_d (by omega)

end Vizing.Sec8Prog
