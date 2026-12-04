module

public import Vizing.DS9.UCompOps
public import Vizing.Prob.UniformRules
public import Vizing.Prob.OTail

/-!
# Uniform random u-fan sampling (`uSampleFan`, Section 8 / Section 9)

Implements and verifies `uSampleFan (fRandMask) (uH, mask)` (`ds.tex`, Section 9), which samples
a live u-fan ID uniformly at random from `activeFans` in `O(1)` expected and exponential-tail time
using `randBelowMask` (`Vizing/Prob/Uniform.lean`):

* `uSampleFan (fRandMask) (uH, mask)`: reads `af := mem[uH + 5]`, `sz := mem[af]`, draws
  `r := fRandMask(sz, mask)`, and returns `mem[af + 2 + r]`.
* `runsO_uSampleFan_of_round`: exact operational characterization under any oracle `O` on each
  rejection-sampling round set `rbmRoundSet`, returning `l[v]` in `39 + (j + 1) * 10` steps with
  unchanged memory and oracle state.
* `uSampleFan_uniform_id`: exact uniform law `coins {ω | returns id₀} = |fanIdSet|⁻¹ = |U_fan|⁻¹`
  for every live u-fan ID `id₀ ∈ fanIdSet uCfg.m idMap`.
* `uSampleFan_omeetsE` / `uSampleFan_omeetsE_priv`: `OMeetsE` expected cost
  `39 + 10 * (2 ^ b / |fanIdSet|)` (`O(1)` when `2 ^ b = O(|fanIdSet|)`).
* `uSampleFan_omeetsP` / `uSampleFan_meetsPPriv`: `MeetsPPriv` / `OMeetsP` failure probability
  `((2 ^ b - |fanIdSet|) / 2 ^ b) ^ R` at step budget `39 + R * 10`.
* `uSampleFan_omeetsTail` / `uSampleFan_omeetsTail_priv`: `OMeetsTail` exponential tail
  `Pr[cost ≥ (1 + δ) * (49 * 2 ^ b / |fanIdSet|)] ≤ exp(-δ)`.
* `OTriE.call_uSampleFan` & `OTriE.call_uSampleFan_prob`: oracle-parametric caller expected-cost
  averaging and success-probability lower bound `|GoodIds| / |fanIdSet|` over live u-fan IDs.

Note: the parenthetical example in the footnote of `ds.tex:34` ("the `r`-th element in the hashmap
that implements `ψ`") does not work directly because a hashmap has no `r`-th element and `ψ` stores
each u-fan three times; `uSampleFan` instead indexes the dedicated `activeFans` indexed set.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory
open scoped ENNReal

namespace Vizing.DS9

/-! ### Procedure and specification -/

/-- Sample a uniformly random live u-fan ID from `activeFans` in `UCompDS` using `randBelowMask`. -/
wram_def uSampleFan (fRandMask : ℕ) (uH, mask) {
  af := mem[uH + 5]
  sz := mem[af]
  r := fRandMask(sz, mask)
  id := mem[af + 2 + r]
  return id
}

/-- Specification of `uSampleFan`: given `uCompDS` with at least one live u-fan and a bit-mask
`2 ^ b - 1` with `|fanIdSet| ≤ 2 ^ b` and `b ≤ w`, returns a live u-fan ID `id ∈ fanIdSet`
(identifying a unique u-fan in `U`), leaving `uCompDS` unchanged. -/
def uSampleFanSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds, b) args => ⨆ (uH : ℕ),
    ⌜args = [uH, 2 ^ b - 1] ∧
      1 ≤ (fanIdSet uCfg.m idMap).card ∧ (fanIdSet uCfg.m idMap).card ≤ 2 ^ b ∧
      b ≤ w ∧ 5 < 2 ^ w⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds, b) args id => ⨆ (uH : ℕ),
    ⌜args = [uH, 2 ^ b - 1] ∧ id ∈ fanIdSet uCfg.m idMap ∧
      ∃ gf, idMap id = some (.fan gf) ∧ UComponent.fan gf ∈ U⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds

/-! ### Extracting `activeFans` memory facts from `uCompDS` -/

/-- Memory and address-validity facts extracted from `uCompDS` for `uSampleFan`. -/
structure ActiveFansMem (isPriv : ℕ → Bool) (w uH : ℕ) (uCfg : UCompCfg)
    (idMap : ℕ → Option (UComponent ℕ ℕ)) (mem : ℕ → ℕ) (l : List ℕ) : Prop where
  nodup : l.Nodup
  toFinset : l.toFinset = fanIdSet uCfg.m idMap
  len_eq : l.length = (fanIdSet uCfg.m idMap).card
  uH5_lt : uH + 5 < 2 ^ w
  uH5_np : isPriv (uH + 5) = false
  mem_uH5 : mem (uH + 5) = uCfg.activeFans
  af_lt : uCfg.activeFans < 2 ^ w
  af_np : isPriv uCfg.activeFans = false
  mem_af : mem uCfg.activeFans = l.length
  len_lt : l.length < 2 ^ w
  elem_ok : ∀ v (hv : v < l.length),
    uCfg.activeFans + 2 + v < 2 ^ w ∧
    isPriv (uCfg.activeFans + 2 + v) = false ∧
    mem (uCfg.activeFans + 2 + v) = l[v] ∧
    l[v] < 2 ^ w

private theorem in_of_union_right {h₁ h₂ : Heap} {mem : ℕ → ℕ}
    (hd : h₁.Disjoint h₂) (hin : (h₁.union h₂).In mem) : h₂.In mem :=
  (Heap.union_comm hd ▸ hin).of_union_left

private theorem list_cell_of_apply {isPriv : ℕ → Bool} {w a : ℕ} {xs : List ℕ}
    {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hl : Assn.list a xs h c) (hok : h.AddrOkO isPriv w) (hin : h.In mem)
    (hmem_w : ∀ addr, mem addr < 2 ^ w)
    {i : ℕ} (hi : i < xs.length) :
    a + i < 2 ^ w ∧ isPriv (a + i) = false ∧ mem (a + i) = xs[i] ∧ xs[i] < 2 ^ w := by
  induction xs generalizing a h c i with
  | nil => cases hi
  | cons x xs ih =>
    obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hp, htl⟩ := hl
    rw [Heap.addrOkO_union] at hok
    cases i with
    | zero =>
      obtain ⟨rfl, -⟩ := hp
      have hs : Heap.single a x a = some x := by simp [Heap.single]
      have hok1 := hok.1 a x hs
      have hm := hin.of_union_left a x hs
      exact ⟨by simpa using hok1.1, by simpa using hok1.2, by simpa using hm, hm ▸ hmem_w a⟩
    | succ j =>
      have hj : j < xs.length := by simpa using hi
      have hres := ih htl hok.2 (in_of_union_right hd hin) hj
      have haddr : a + 1 + j = a + (j + 1) := by omega
      simpa [haddr] using hres

private theorem uCompDS_activeFans_mem {isPriv : ℕ → Bool} {w uH : ℕ}
    {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {h hf : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hU : uCompDS w uH cCfg uCfg G χ U idMap ds h c)
    (hok : h.AddrOkO isPriv w) (hin : (h.union hf).In mem) (hmem_w : ∀ addr, mem addr < 2 ^ w) :
    (∀ id g, idMap id = some g → g ∈ U) ∧
    ∃ l : List ℕ, ActiveFansMem isPriv w uH uCfg idMap mem l := by
  have hmem : h.In mem := hin.of_union_left
  rw [uCompDS_eq] at hU
  simp only [Assn.iSup_apply] at hU
  obtain ⟨freshId, freeTop, compRecL, freeL, ownerL, hU⟩ := hU
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, h1, _⟩ := hU
  rw [Heap.addrOkO_union] at hok
  have hm₁ : h₁.In mem := hmem.of_union_left
  obtain ⟨h₁a, h₁b, c₁a, c₁b, -, rfl, rfl, h1a, _⟩ := h1
  rw [Heap.addrOkO_union] at hok
  have hm₁a : h₁a.In mem := hm₁.of_union_left
  obtain ⟨h₁c, h_af, c₁c, c_af, hd_af, rfl, rfl, h1c, haf_idx⟩ := h1a
  rw [Heap.addrOkO_union] at hok
  have hm₁c : h₁c.In mem := hm₁a.of_union_left
  have hm_af : h_af.In mem := in_of_union_right hd_af hm₁a
  have hok_af : h_af.AddrOkO isPriv w := hok.1.1.2
  -- Extract header `uH + 5 ↦ uCfg.activeFans` and `hI.id_mem_U` from `h1c`
  obtain ⟨h₁d, _, _, _, -, rfl, rfl, h1d, _⟩ := h1c
  rw [Heap.addrOkO_union] at hok
  have hm₁d : h₁d.In mem := hm₁c.of_union_left
  obtain ⟨h₁e, _, _, _, -, rfl, rfl, h1e, _⟩ := h1d
  rw [Heap.addrOkO_union] at hok
  have hm₁e : h₁e.In mem := hm₁d.of_union_left
  obtain ⟨h₁f, _, _, _, -, rfl, rfl, h1f, _⟩ := h1e
  rw [Heap.addrOkO_union] at hok
  have hm₁f : h₁f.In mem := hm₁e.of_union_left
  obtain ⟨h_pure, h_hdr, _, _, hd_hdr, rfl, rfl, hpure, hhdr⟩ := h1f
  rw [Heap.addrOkO_union] at hok
  have hm_hdr : h_hdr.In mem := in_of_union_right hd_hdr hm₁f
  have hok_hdr : h_hdr.AddrOkO isPriv w := hok.1.1.1.1.1.1.2
  obtain ⟨⟨hI, _⟩, -, -⟩ := hpure
  have hcell_hdr := list_cell_of_apply hhdr hok_hdr hm_hdr hmem_w (i := 5) (by simp)
  dsimp [UCompCfg.header] at hcell_hdr
  -- Unpack `idxSet uCfg.activeFans uCfg.m (fanIdSet uCfg.m idMap)`
  rw [idxSet_eq] at haf_idx
  simp only [Assn.iSup_apply] at haf_idx
  obtain ⟨l, haf_idx⟩ := haf_idx
  obtain ⟨hl_eq, hl_idx⟩ := Assn.pure_mul_apply.mp haf_idx
  rw [idxSetList_eq] at hl_idx
  simp only [Assn.iSup_apply] at hl_idx
  obtain ⟨elems, pos, hl_idx⟩ := hl_idx
  obtain ⟨hl_a, _, _, _, -, rfl, rfl, hla, _⟩ := hl_idx
  rw [Heap.addrOkO_union] at hok_af
  have hma : hl_a.In mem := hm_af.of_union_left
  obtain ⟨hl_b, h_elems, _, _, hd_el, rfl, rfl, hlb, helems⟩ := hla
  rw [Heap.addrOkO_union] at hok_af
  have hmb : hl_b.In mem := hma.of_union_left
  have hm_elems : h_elems.In mem := in_of_union_right hd_el hma
  have hok_elems : h_elems.AddrOkO isPriv w := hok_af.1.2
  obtain ⟨hl_c, _, _, _, -, rfl, rfl, hlc, _⟩ := hlb
  rw [Heap.addrOkO_union] at hok_af
  have hmc : hl_c.In mem := hmb.of_union_left
  obtain ⟨_, h_sz, _, _, hd_sz, rfl, rfl, hinv_p, hsz⟩ := hlc
  rw [Heap.addrOkO_union] at hok_af
  have hm_sz : h_sz.In mem := in_of_union_right hd_sz hmc
  have hok_sz : h_sz.AddrOkO isPriv w := hok_af.1.1.1.2
  obtain ⟨hIdx, -, -⟩ := hinv_p
  obtain ⟨hsz_eq, -⟩ := hsz
  have hsz_val : h_sz uCfg.activeFans = some l.length := by
    rw [hsz_eq]; simp [Heap.single]
  have hok_sz' := hok_sz uCfg.activeFans l.length hsz_val
  have hmem_sz : mem uCfg.activeFans = l.length := hm_sz uCfg.activeFans l.length hsz_val
  refine ⟨hI.id_mem_U, l, hIdx.nodup, hl_eq, ?_,
    hcell_hdr.1, hcell_hdr.2.1, hcell_hdr.2.2.1, hok_sz'.1, hok_sz'.2, hmem_sz,
    hmem_sz ▸ hmem_w uCfg.activeFans, ?_⟩
  · rw [← hIdx.card_eq, hl_eq]
  · intro v hv
    have hv_e : v < elems.length := by rw [hIdx.elems_len]; exact lt_of_lt_of_le hv hIdx.length_le
    have hcell_v := list_cell_of_apply helems hok_elems hm_elems hmem_w hv_e
    have h3 : elems[v] = l[v] := hIdx.elems_getElem hv
    simpa [h3] using hcell_v

/-! ### Exact operational run of `uSampleFan` on each rejection-sampling round -/

/-- Under any oracle `O` avoiding `fRandMask`, on any coin tape `ω ∈ rbmRoundSet w l.length b st.pos j v`,
`uSampleFan fRandMask` terminates in exact cost `39 + (j + 1) * 10`, returning `l[v]` with unchanged
memory and oracle state and tape position `st.pos + (j + 1) * w`. -/
theorem runsO_uSampleFan_of_round {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {fRandMask : ℕ} {ω : ℕ → Bool} {st : State} {ds : σ}
    {uH b j v : ℕ} {uCfg : UCompCfg} {idMap : ℕ → Option (UComponent ℕ ℕ)} {l : List ℕ}
    (hOfRbm : O.call fRandMask = none)
    (hpRbm : p.procs[fRandMask]? = some randBelowMask)
    (hmem : ActiveFansMem O.isPriv w uH uCfg idMap st.mem l)
    (hregs0 : st.regs 0 = uH) (hregs1 : st.regs 1 = 2 ^ b - 1)
    (hk1 : 1 ≤ l.length) (hkb : l.length ≤ 2 ^ b) (hb : b ≤ w) (hw5 : 5 < 2 ^ w)
    (hv : v < l.length)
    (hrej : ∀ i < j, l.length ≤ readWord ω (st.pos + i * w) b)
    (hacc : readWord ω (st.pos + j * w) b = v) :
    ∃ st', RunsO O w p ω (uSampleFan fRandMask) st ds (.returned l[v]) st' ds (39 + (j + 1) * 10) ∧
      st'.mem = st.mem ∧ st'.pos = st.pos + (j + 1) * w := by
  have hw1 : 1 < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have hv_lt_w : v < 2 ^ w := lt_trans hv hmem.len_lt
  have hmask_lt : 2 ^ b - 1 < 2 ^ w :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos b) (by omega))
      (Nat.pow_le_pow_right (by norm_num) hb)
  have huH_lt : uH < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right uH 5) hmem.uH5_lt
  have hok_v := hmem.elem_ok v hv
  have haf2_lt : uCfg.activeFans + 2 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ v) hok_v.1
  -- Step 1: `af := mem[uH + 5]` (reg 2 := uCfg.activeFans, cost 5)
  let st₁ : State := { st with regs := Function.update st.regs 2 uCfg.activeFans }
  have h1 : RunsO O w p ω (.assign 2 (.load (.bin .add (.reg 0) (.const 5))))
      st ds .normal st₁ ds 5 := by
    refine runsO_assign_iff.mpr ⟨uCfg.activeFans, ?_, rfl, rfl, rfl, by simp [Expr.size]⟩
    simp [Expr.evalOut, hregs0, hw5, BinOp.eval, hmem.uH5_lt, hmem.uH5_np, hmem.mem_uH5]
  -- Step 2: `sz := mem[af]` (reg 3 := l.length, cost 3)
  let st₂ : State := { st₁ with regs := Function.update st₁.regs 3 l.length }
  have h2 : RunsO O w p ω (.assign 3 (.load (.reg 2))) st₁ ds .normal st₂ ds 3 := by
    refine runsO_assign_iff.mpr ⟨l.length, ?_, rfl, rfl, rfl, by simp [Expr.size]⟩
    simp [st₁, Expr.evalOut, hmem.af_np, hmem.mem_af]
  -- Step 3: `r := fRandMask(sz, mask)` (reg 4 := v, pos := st.pos + (j+1)*w, cost 18 + (j+1)*10)
  obtain ⟨stR, hrunR, hmemR, hposR⟩ :=
    runsO_randBelowMask_of_round' (O := O) (p := p) (ω := ω) (mem := st.mem) (pos := st.pos)
      (ds := ds) hk1 hkb hb hw1 hv hrej hacc
  let st₃ : State := { st₂ with regs := Function.update st₂.regs 4 v, pos := st.pos + (j + 1) * w }
  have h3 : RunsO O w p ω (.call 4 fRandMask [.reg 3, .reg 1])
      st₂ ds .normal st₃ ds (18 + (j + 1) * 10) := by
    refine (runsO_call_proc_iff hOfRbm).mpr ⟨[l.length, 2 ^ b - 1], randBelowMask, .returned v,
      stR, 15 + (j + 1) * 10, ?_, hpRbm, hrunR, rfl, ?_, by simp [argsSize, Expr.size]; omega⟩
    · simp [WordRAM.evalArgsOut, Expr.evalOut, st₂, st₁, hregs1]
    · cases stR; dsimp only [st₃, st₂, st₁] at hmemR hposR ⊢; rw [hmemR, hposR]; rfl
  -- Step 4: `id := mem[af + 2 + r]` (reg 5 := l[v], cost 7)
  let st₄ : State := { st₃ with regs := Function.update st₃.regs 5 l[v] }
  have h4 : RunsO O w p ω (.assign 5 (.load (.bin .add (.bin .add (.reg 2) (.const 2)) (.reg 4))))
      st₃ ds .normal st₄ ds 7 := by
    refine runsO_assign_iff.mpr ⟨l[v], ?_, rfl, rfl, rfl, by simp [Expr.size]⟩
    simp [st₃, st₂, st₁, Expr.evalOut, BinOp.eval, hw2, haf2_lt, hok_v.1, hok_v.2.1, hok_v.2.2.1]
  -- Step 5: `return id` (cost 2)
  have h5 : RunsO O w p ω (.ret (.reg 5)) st₄ ds (.returned l[v]) st₄ ds 2 := by
    refine runsO_ret_iff.mpr ⟨l[v], ?_, rfl, rfl, rfl, by simp [Expr.size]⟩
    simp [st₄, Expr.evalOut]
  -- Assemble all 5 statements of `uSampleFan`
  have h45 := runsO_seq_iff.mpr (Or.inr ⟨st₄, ds, 7, 2, h4, h5, rfl⟩)
  have h35 := runsO_seq_iff.mpr (Or.inr ⟨st₃, ds, 18 + (j + 1) * 10, 7 + 2 + 1, h3, h45, rfl⟩)
  have h25 := runsO_seq_iff.mpr (Or.inr ⟨st₂, ds, 3, _, h2, h35, rfl⟩)
  have h15 := runsO_seq_iff.mpr (Or.inr ⟨st₁, ds, 5, _, h1, h25, rfl⟩)
  refine ⟨st₄, ?_, rfl, rfl⟩
  have hcost : 5 + (3 + (18 + (j + 1) * 10 + (7 + 2 + 1) + 1) + 1) + 1 = 39 + (j + 1) * 10 := by
    omega
  simpa only [uSampleFan, hcost] using h15

/-! ### Helper measure sums for `rbmRoundSet` -/

private theorem tsum_coins_rbmRoundSet' {w k b : ℕ} (hkb : k ≤ 2 ^ b) (hb : b ≤ w)
    (pos v : ℕ) (hv : v < k) :
    (∑' j : ℕ, coins (rbmRoundSet w k b pos j v)) = (k : ENNReal)⁻¹ := by
  simp_rw [coins_rbmRoundSet hkb hb pos _ v hv, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [← one_sub_div_two_pow hkb]
  have hle1 : (k : ENNReal) / (2 ^ b : ENNReal) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    exact_mod_cast hkb
  have hsub : (1 : ENNReal) - (1 - (k : ENNReal) / (2 ^ b : ENNReal)) =
      (k : ENNReal) / (2 ^ b : ENNReal) := by
    have h1 : (1 : ENNReal) - (k : ENNReal) / (2 ^ b : ENNReal) + (k : ENNReal) / (2 ^ b : ENNReal) = 1 :=
      tsub_add_cancel_of_le hle1
    exact ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) h1.symm
  rw [hsub, ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp)),
    div_eq_mul_inv, mul_comm (2 ^ b : ENNReal), mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

private theorem tsum_succ_mul_pow' (q : ENNReal) :
    (∑' r : ℕ, ((r + 1 : ℕ) : ENNReal) * q ^ r) = (1 - q)⁻¹ ^ 2 := by
  let e : (Σ r : ℕ, Fin (r + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨r, a⟩ => (a.1, r - a.1)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨r, a⟩ => by
        have hr : a.1 + (r - a.1) = r := Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2)
        exact Sigma.ext hr ((Fin.heq_ext_iff (congrArg (· + 1) hr)).mpr rfl)
      right_inv := fun ⟨a, b⟩ => Prod.ext rfl (Nat.add_sub_cancel_left a b) }
  have h1 : (1 - q)⁻¹ ^ 2 = ∑' p : ℕ × ℕ, q ^ (p.1 + p.2) := by
    rw [sq, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left, ← pow_add]
    exact (ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => q ^ (p.1 + p.2))).symm
  rw [h1, ← e.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun r => ?_
  have hval : ∀ a : Fin (r + 1), q ^ ((e ⟨r, a⟩).1 + (e ⟨r, a⟩).2) = q ^ r := fun a => by
    dsimp [e]; rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2)]
  simp_rw [hval, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem tsum_cost_coins_rbmRoundSet' {w k b : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w)
    (pos v a : ℕ) (hv : v < k) :
    (∑' j : ℕ, (((a + (j + 1) * 10 : ℕ) : ENNReal)) * coins (rbmRoundSet w k b pos j v)) =
      (k : ENNReal)⁻¹ * ((a : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal))) := by
  let q : ENNReal := ((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)
  let pProb : ENNReal := (k : ENNReal) / (2 ^ b : ENNReal)
  have hle1 : pProb ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    exact_mod_cast hkb
  have h1mq : (1 : ENNReal) - q = pProb := by
    rw [show q = 1 - pProb from (one_sub_div_two_pow hkb).symm]
    have h1 : (1 : ENNReal) - pProb + pProb = 1 := tsub_add_cancel_of_le hle1
    exact ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) h1.symm
  have hk_ne0 : (k : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2b_inv : (2 ^ b : ENNReal)⁻¹ = (k : ENNReal)⁻¹ * pProb := by
    dsimp only [pProb]
    rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hk_ne0 (by simp), one_mul]
  have hp_ne0 : pProb ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hk_ne0, by simp⟩
  have hp_netop : pProb ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  simp_rw [coins_rbmRoundSet hkb hb pos _ v hv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    add_mul, ENNReal.tsum_add]
  have hterm1 : (∑' j : ℕ, (a : ENNReal) * (q ^ j * (2 ^ b : ENNReal)⁻¹)) =
      (k : ENNReal)⁻¹ * (a : ENNReal) := by
    have hmul : ∀ j : ℕ, (a : ENNReal) * (q ^ j * (2 ^ b : ENNReal)⁻¹) =
        ((a : ENNReal) * (2 ^ b : ENNReal)⁻¹) * q ^ j := fun j => by ring
    simp_rw [hmul, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h1mq, h2b_inv]
    calc (a : ENNReal) * ((k : ENNReal)⁻¹ * pProb) * pProb⁻¹
        = (k : ENNReal)⁻¹ * (a : ENNReal) * (pProb * pProb⁻¹) := by ring
      _ = (k : ENNReal)⁻¹ * (a : ENNReal) := by rw [ENNReal.mul_inv_cancel hp_ne0 hp_netop, mul_one]
  have hterm2 : (∑' j : ℕ, ((j + 1 : ℕ) : ENNReal) * 10 * (q ^ j * (2 ^ b : ENNReal)⁻¹)) =
      (k : ENNReal)⁻¹ * (10 * ((2 ^ b : ENNReal) / (k : ENNReal))) := by
    have hmul : ∀ j : ℕ, ((j + 1 : ℕ) : ENNReal) * 10 * (q ^ j * (2 ^ b : ENNReal)⁻¹) =
        (10 * (2 ^ b : ENNReal)⁻¹) * (((j + 1 : ℕ) : ENNReal) * q ^ j) := fun j => by ring
    simp_rw [hmul, ENNReal.tsum_mul_left, tsum_succ_mul_pow', h1mq, sq, h2b_inv]
    calc (10 * ((k : ENNReal)⁻¹ * pProb)) * (pProb⁻¹ * pProb⁻¹)
        = (k : ENNReal)⁻¹ * (10 * pProb⁻¹) * (pProb * pProb⁻¹) := by ring
      _ = (k : ENNReal)⁻¹ * (10 * pProb⁻¹) := by rw [ENNReal.mul_inv_cancel hp_ne0 hp_netop, mul_one]
      _ = (k : ENNReal)⁻¹ * (10 * ((2 ^ b : ENNReal) / (k : ENNReal))) := by
          dsimp only [pProb]; rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp))]
  rw [hterm1, hterm2, ← mul_add]

private theorem coins_rbm_all_rounds_ae' {w k b : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w)
    (pos : ℕ) :
    (⋃ v ∈ Finset.range k, ⋃ j : ℕ, rbmRoundSet w k b pos j v : Set (ℕ → Bool)) =ᵐ[coins]
      Set.univ := by
  have hm : MeasurableSet (⋃ v ∈ Finset.range k, ⋃ j : ℕ, rbmRoundSet w k b pos j v) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ =>
      MeasurableSet.iUnion fun j => measurableSet_rbmRoundSet w k b pos j v hb
  have hmeas : coins (⋃ v ∈ Finset.range k, ⋃ j : ℕ, rbmRoundSet w k b pos j v) = 1 := by
    rw [measure_biUnion_finset]
    · have hinner : ∀ v ∈ Finset.range k,
          coins (⋃ j : ℕ, rbmRoundSet w k b pos j v) = (k : ENNReal)⁻¹ := fun v hv => by
        rw [measure_iUnion]
        · exact tsum_coins_rbmRoundSet' hkb hb pos v (Finset.mem_range.mp hv)
        · intro j₁ j₂ hne
          exact rbmRoundSet_disjoint (Finset.mem_range.mp hv) (Finset.mem_range.mp hv)
            (fun h => hne (congrArg Prod.fst h))
        · intro j; exact measurableSet_rbmRoundSet w k b pos j v hb
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (by simp)]
    · intro v₁ hv₁ v₂ hv₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      simp only [Set.mem_iUnion] at h₁ h₂
      obtain ⟨j₁, hm₁⟩ := h₁; obtain ⟨j₂, hm₂⟩ := h₂
      exact (Set.disjoint_left.mp (rbmRoundSet_disjoint (Finset.mem_range.mp hv₁)
        (Finset.mem_range.mp hv₂) (fun h => hne (congrArg Prod.snd h)))) hm₁ hm₂
    · intro v _
      exact MeasurableSet.iUnion fun j => measurableSet_rbmRoundSet w k b pos j v hb
  rw [ae_eq_univ, prob_compl_eq_one_sub hm, hmeas, tsub_self]

private theorem coins_rbm_compl_ge_rounds {w k b : ℕ} (hkb : k ≤ 2 ^ b) (hb : b ≤ w)
    (pos R : ℕ) :
    coins (⋃ j ∈ Finset.range R, ⋃ v ∈ Finset.range k, rbmRoundSet w k b pos j v)ᶜ =
      (((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)) ^ R := by
  have hmeas : MeasurableSet (⋃ j ∈ Finset.range R, ⋃ v ∈ Finset.range k, rbmRoundSet w k b pos j v) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ =>
      MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ =>
        measurableSet_rbmRoundSet w k b pos j v hb
  rw [prob_compl_eq_one_sub hmeas, measure_biUnion_finset]
  · have hinner : ∀ j ∈ Finset.range R,
        coins (⋃ v ∈ Finset.range k, rbmRoundSet w k b pos j v) =
          (((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)) ^ j *
            ((k : ENNReal) / (2 ^ b : ENNReal)) := fun j _ => by
      rw [measure_biUnion_finset]
      · rw [Finset.sum_congr rfl fun v hv => coins_rbmRoundSet hkb hb pos j v (Finset.mem_range.mp hv)]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [div_eq_mul_inv, mul_pow]; ring
      · intro v₁ hv₁ v₂ hv₂ hne
        exact rbmRoundSet_disjoint (Finset.mem_range.mp hv₁) (Finset.mem_range.mp hv₂)
          (fun h => hne (congrArg Prod.snd h))
      · intro v _; exact measurableSet_rbmRoundSet w k b pos j v hb
    rw [Finset.sum_congr rfl hinner]
    set q : ENNReal := ((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)
    have hq_le1 : q ≤ 1 := by
      dsimp only [q]; rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
      exact_mod_cast Nat.sub_le (2 ^ b) k
    have hq_ne : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq_le1
    have hp : (k : ENNReal) / (2 ^ b : ENNReal) = 1 - q := by
      have h1 : (k : ENNReal) / (2 ^ b : ENNReal) + q = 1 := by
        dsimp only [q]; rw [add_comm, ← ENNReal.add_div, ← Nat.cast_add, Nat.sub_add_cancel hkb,
          Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_self (by simp) (by simp)]
      exact ENNReal.eq_sub_of_add_eq hq_ne h1
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, q ^ j * (1 - q) = 1 - q ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have hqn1 : q ^ n ≤ 1 := pow_le_one₀ zero_le hq_le1
        have hqn_ne : q ^ n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hqn1
        have hmul_sub : q ^ n * (1 - q) = q ^ n - q ^ n * q := by
          rw [ENNReal.mul_sub (fun _ _ => hqn_ne), mul_one]
        have hstep : q ^ n * q ≤ q ^ n := mul_le_of_le_one_right' hq_le1
        rw [hmul_sub, tsub_add_tsub_cancel hqn1 hstep]
    rw [hp, htele R]
    have hqr_le1 : q ^ R ≤ 1 := pow_le_one₀ zero_le hq_le1
    have hadd : (1 - q ^ R) + q ^ R = 1 := tsub_add_cancel_of_le hqr_le1
    exact ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hadd.symm
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    simp only [Set.mem_iUnion] at h₁ h₂
    obtain ⟨v₁, hv₁, hm₁⟩ := h₁; obtain ⟨v₂, hv₂, hm₂⟩ := h₂
    exact (Set.disjoint_left.mp (rbmRoundSet_disjoint (Finset.mem_range.mp hv₁)
      (Finset.mem_range.mp hv₂) (fun h => hne (congrArg Prod.fst h)))) hm₁ hm₂
  · intro j _
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ =>
      measurableSet_rbmRoundSet w k b pos j v hb

/-! ### Exact uniform distribution law over live u-fan IDs -/

/-- **Exact uniform law of `uSampleFan`**: under any oracle `O` avoiding `fRandMask`, for every
live u-fan ID `id₀ ∈ fanIdSet uCfg.m idMap`, the probability (`coins`-measure) that `uSampleFan`
returns `id₀` is exactly `(|fanIdSet uCfg.m idMap|)⁻¹`. -/
theorem uSampleFan_uniform_id {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {fRandMask : ℕ}
    {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {dsD : DictState}
    {uH b : ℕ} {st : State} {ds : σ} {h hf : Heap} {c : ℤ}
    (hOfRbm : O.call fRandMask = none)
    (hpRbm : p.procs[fRandMask]? = some randBelowMask)
    (hU : uCompDS w uH cCfg uCfg G χ U idMap dsD h c)
    (hok : h.AddrOkO O.isPriv w) (hin : (h.union hf).In st.mem) (hwm : ∀ addr, st.mem addr < 2 ^ w)
    (hregs0 : st.regs 0 = uH) (hregs1 : st.regs 1 = 2 ^ b - 1)
    (hk1 : 1 ≤ (fanIdSet uCfg.m idMap).card) (hkb : (fanIdSet uCfg.m idMap).card ≤ 2 ^ b)
    (hb : b ≤ w) (hw5 : 5 < 2 ^ w)
    {id₀ : ℕ} (hid₀ : id₀ ∈ fanIdSet uCfg.m idMap) :
    coins {ω | ∃ st' c', RunsO O w p ω (uSampleFan fRandMask) st ds (.returned id₀) st' ds c'} =
      ((fanIdSet uCfg.m idMap).card : ENNReal)⁻¹ := by
  obtain ⟨-, l, hmem⟩ := uCompDS_activeFans_mem hU hok hin hwm
  set k := (fanIdSet uCfg.m idMap).card
  have hlen : l.length = k := hmem.len_eq
  -- For each `id ∈ fanIdSet`, `⋃ j, rbmRoundSet ... (l.idxOf id) ⊆ Event id`
  let E : ℕ → Set (ℕ → Bool) := fun id =>
    {ω | ∃ st' c', RunsO O w p ω (uSampleFan fRandMask) st ds (.returned id) st' ds c'}
  have hge : ∀ id ∈ fanIdSet uCfg.m idMap, (k : ENNReal)⁻¹ ≤ coins (E id) := by
    intro id hid
    have hid_l : id ∈ l := List.mem_toFinset.mp (hmem.toFinset ▸ hid)
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hid_l
    have hsub : (⋃ j : ℕ, rbmRoundSet w l.length b st.pos j v) ⊆ E l[v] := by
      intro ω hω
      simp only [Set.mem_iUnion] at hω
      obtain ⟨j, hrej, hacc⟩ := hω
      obtain ⟨st', hrun, -, -⟩ :=
        runsO_uSampleFan_of_round hOfRbm hpRbm hmem hregs0 hregs1 (hlen ▸ hk1) (hlen ▸ hkb) hb hw5
          hv hrej hacc
      exact ⟨st', 39 + (j + 1) * 10, hrun⟩
    calc (k : ENNReal)⁻¹ = (l.length : ENNReal)⁻¹ := by rw [hlen]
      _ = ∑' j : ℕ, coins (rbmRoundSet w l.length b st.pos j v) :=
          (tsum_coins_rbmRoundSet' (hlen ▸ hkb) hb st.pos v hv).symm
      _ = coins (⋃ j : ℕ, rbmRoundSet w l.length b st.pos j v) := by
          rw [measure_iUnion]
          · intro j₁ j₂ hne
            exact rbmRoundSet_disjoint hv hv (fun h => hne (congrArg Prod.fst h))
          · intro j; exact measurableSet_rbmRoundSet w l.length b st.pos j v hb
      _ ≤ coins (E l[v]) := measure_mono hsub
  -- Any `ω` in `⋃ v < k, ⋃ j, rbmRoundSet ... j v` lands in `E l[v]`; by determinism of `RunsO`,
  -- it cannot land in `E id₀` unless `l[v] = id₀`.
  have hsub_ae : E id₀ ∩ (⋃ v ∈ Finset.range l.length, ⋃ j : ℕ, rbmRoundSet w l.length b st.pos j v) ⊆
      ⋃ j : ℕ, rbmRoundSet w l.length b st.pos j (l.idxOf id₀) := by
    intro ω ⟨⟨st', c', hrun⟩, hω⟩
    simp only [Set.mem_iUnion] at hω ⊢
    obtain ⟨v, hv, j, hrej, hacc⟩ := hω
    have hv_lt : v < l.length := Finset.mem_range.mp hv
    obtain ⟨st'', hrun'', -, -⟩ :=
      runsO_uSampleFan_of_round hOfRbm hpRbm hmem hregs0 hregs1 (hlen ▸ hk1) (hlen ▸ hkb) hb hw5
        hv_lt hrej hacc
    have hdet := RunsO.det hrun hrun''
    have heq : id₀ = l[v] := Option.some.inj (by simpa [Outcome.returned.injEq] using hdet.1)
    subst heq
    rw [List.Nodup.idxOf_getElem hmem.nodup v hv_lt]
    exact ⟨j, hrej, hacc⟩
  have hid₀_l : id₀ ∈ l := List.mem_toFinset.mp (hmem.toFinset ▸ hid₀)
  have hidx_lt : l.idxOf id₀ < l.length := List.idxOf_lt_length_of_mem hid₀_l
  have hle : coins (E id₀) ≤ (k : ENNReal)⁻¹ := by
    have hae := coins_rbm_all_rounds_ae' (hlen ▸ hk1) (hlen ▸ hkb) hb st.pos
    have hinter_eq : coins (E id₀) =
        coins (E id₀ ∩ (⋃ v ∈ Finset.range l.length, ⋃ j : ℕ, rbmRoundSet w l.length b st.pos j v)) := by
      refine measure_congr ?_
      filter_upwards [hae] with ω hω
      exact propext ⟨fun h => ⟨h, hω.mpr trivial⟩, fun h => h.1⟩
    rw [hinter_eq]
    calc coins (E id₀ ∩ (⋃ v ∈ Finset.range l.length, ⋃ j : ℕ, rbmRoundSet w l.length b st.pos j v))
        ≤ coins (⋃ j : ℕ, rbmRoundSet w l.length b st.pos j (l.idxOf id₀)) := measure_mono hsub_ae
      _ = ∑' j : ℕ, coins (rbmRoundSet w l.length b st.pos j (l.idxOf id₀)) := by
          rw [measure_iUnion]
          · intro j₁ j₂ hne
            exact rbmRoundSet_disjoint hidx_lt hidx_lt (fun h => hne (congrArg Prod.fst h))
          · intro j; exact measurableSet_rbmRoundSet w l.length b st.pos j (l.idxOf id₀) hb
      _ = (k : ENNReal)⁻¹ := by
          rw [tsum_coins_rbmRoundSet' (hlen ▸ hkb) hb st.pos (l.idxOf id₀) hidx_lt, hlen]
  exact le_antisymm hle (hge id₀ hid₀)

/-! ### `OMeetsE`, `OMeetsP` (`MeetsPPriv`), and `OMeetsTail` for `uSampleFan` -/

/-- Oracle-parametric expected-cost specification for `uSampleFan`:
expected cost `≤ 39 + 10 * (2 ^ b / |fanIdSet|)` under any oracle `O` avoiding `f` and `fRandMask`. -/
theorem uSampleFan_omeetsE {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {f fRandMask : ℕ}
    (hOf : O.call f = none) (hOfRbm : O.call fRandMask = none)
    (hp : p.procs[f]? = some (uSampleFan fRandMask))
    (hpRbm : p.procs[fRandMask]? = some randBelowMask) :
    OMeetsE O w p f ((uSampleFanSpec w).toOSpec σ)
      (fun x _ _ => (39 : ENNReal) + 10 * ((2 ^ x.2.2.2.2.2.2.2 : ENNReal) /
        ((fanIdSet x.2.1.m x.2.2.2.2.2.1).card : ENNReal))) := by
  rw [OMeetsE, hOf]
  refine ⟨uSampleFan fRandMask, hp, fun ⟨cCfg, uCfg, G, χ, U, idMap, dsD, b⟩ args ds₀ => ?_⟩
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨⟨hregs, hds⟩, h1e, hc1⟩, hspec⟩ := hpre
  subst h1e; subst hc1; subst hds
  simp only [Spec.toOSpec, uSampleFanSpec, Assn.iSup_apply] at hspec
  obtain ⟨uH, hspec⟩ := hspec
  obtain ⟨⟨rfl, hk1, hkb, hb, hw5⟩, hU⟩ := Assn.pure_mul_apply.mp hspec
  obtain ⟨hid_mem_U, l, hmem⟩ := uCompDS_activeFans_mem hU hok hin hw.2
  set k := (fanIdSet uCfg.m idMap).card
  have hlen : l.length = k := hmem.len_eq
  have hregs0 : st.regs 0 = uH := by simp [hregs, argRegs]
  have hregs1 : st.regs 1 = 2 ^ b - 1 := by simp [hregs, argRegs]
  have hpt : ∀ v (hv : v < l.length) (j : ℕ) (ω : ℕ → Bool),
      ω ∈ rbmRoundSet w l.length b st.pos j v →
      costOfO O w p (uSampleFan fRandMask)
        (fun o _ ds' => ((uSampleFanSpec w).toOSpec σ).post
          (cCfg, uCfg, G, χ, U, idMap, dsD, b) [uH, 2 ^ b - 1] ds o.value ds')
        st ds hf ω ≤ ((39 + (j + 1) * 10 : ℕ) : ENNReal) := by
    intro v hv j ω ⟨hrej, hacc⟩
    obtain ⟨st', hrun, hmem', -⟩ :=
      runsO_uSampleFan_of_round hOfRbm hpRbm hmem hregs0 hregs1 (hlen ▸ hk1) (hlen ▸ hkb) hb hw5
        hv hrej hacc
    have hid_fan : l[v] ∈ fanIdSet uCfg.m idMap := hmem.toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hv)
    obtain ⟨-, gf, hgf⟩ := mem_fanIdSet.mp hid_fan
    have hend : OEndsAt O w p ω (uSampleFan fRandMask)
        (fun o _ ds' => ((uSampleFanSpec w).toOSpec σ).post
          (cCfg, uCfg, G, χ, U, idMap, dsD, b) [uH, 2 ^ b - 1] ds o.value ds')
        st ds hf (39 + (j + 1) * 10) := by
      refine ⟨.returned l[v], st', ds, h₂, hrun, ?_, hd, by rwa [hmem'], hok⟩
      refine ⟨h₂, Heap.empty, c₂, 0 - c₂, Heap.disjoint_empty_right h₂, by simp, by omega, ?_,
        by simp [Assn.gc_apply]; omega⟩
      simp only [Spec.toOSpec, uSampleFanSpec, Outcome.value]
      refine Assn.pure_mul_apply.mpr ⟨trivial, ?_⟩
      rw [Assn.iSup_apply]
      exact ⟨uH, Assn.pure_mul_apply.mpr ⟨⟨rfl, hid_fan, gf, hgf, hid_mem_U _ _ hgf⟩, hU⟩⟩
    rw [costOfO_eq_nat_iff.mpr hend]
  have hae := coins_rbm_all_rounds_ae' (hlen ▸ hk1) (hlen ▸ hkb) hb st.pos
  calc (∫⁻ ω, costOfO O w p (uSampleFan fRandMask) _ st ds hf ω ∂coins)
      = ∫⁻ ω in Set.univ, costOfO O w p (uSampleFan fRandMask) _ st ds hf ω ∂coins :=
        (setLIntegral_univ _).symm
    _ = ∫⁻ ω in ⋃ v ∈ Finset.range l.length, ⋃ j : ℕ, rbmRoundSet w l.length b st.pos j v,
          costOfO O w p (uSampleFan fRandMask) _ st ds hf ω ∂coins :=
        (setLIntegral_congr hae).symm
    _ = ∑ v ∈ Finset.range l.length, ∫⁻ ω in ⋃ j : ℕ, rbmRoundSet w l.length b st.pos j v,
          costOfO O w p (uSampleFan fRandMask) _ st ds hf ω ∂coins := by
        rw [lintegral_biUnion_finset]
        · intro v₁ hv₁ v₂ hv₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h₁ h₂
          simp only [Set.mem_iUnion] at h₁ h₂
          obtain ⟨j₁, hm₁⟩ := h₁; obtain ⟨j₂, hm₂⟩ := h₂
          exact (Set.disjoint_left.mp (rbmRoundSet_disjoint (Finset.mem_range.mp hv₁)
            (Finset.mem_range.mp hv₂) (fun h => hne (congrArg Prod.snd h)))) hm₁ hm₂
        · intro v _; exact MeasurableSet.iUnion fun j => measurableSet_rbmRoundSet w l.length b st.pos j v hb
    _ ≤ ∑ v ∈ Finset.range l.length,
          (l.length : ENNReal)⁻¹ * ((39 : ENNReal) + 10 * ((2 ^ b : ENNReal) / (l.length : ENNReal))) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv_lt := Finset.mem_range.mp hv
        rw [lintegral_iUnion (fun j => measurableSet_rbmRoundSet w l.length b st.pos j v hb)
          (fun j₁ j₂ hne => rbmRoundSet_disjoint hv_lt hv_lt (fun h => hne (congrArg Prod.fst h)))]
        calc (∑' j : ℕ, ∫⁻ ω in rbmRoundSet w l.length b st.pos j v,
                costOfO O w p (uSampleFan fRandMask) _ st ds hf ω ∂coins)
            ≤ ∑' j : ℕ, ∫⁻ _ in rbmRoundSet w l.length b st.pos j v,
                ((39 + (j + 1) * 10 : ℕ) : ENNReal) ∂coins :=
              ENNReal.tsum_le_tsum fun j =>
                setLIntegral_mono_ae' (measurableSet_rbmRoundSet w l.length b st.pos j v hb)
                  (Filter.Eventually.of_forall (hpt v hv_lt j))
          _ = ∑' j : ℕ, ((39 + (j + 1) * 10 : ℕ) : ENNReal) * coins (rbmRoundSet w l.length b st.pos j v) := by
              simp_rw [setLIntegral_const]
          _ = (l.length : ENNReal)⁻¹ * ((39 : ENNReal) + 10 * ((2 ^ b : ENNReal) / (l.length : ENNReal))) :=
              tsum_cost_coins_rbmRoundSet' (hlen ▸ hk1) (hlen ▸ hkb) hb st.pos v 39 hv_lt
    _ = (39 : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (by simp), one_mul, hlen]

/-- Private-region-parametric `OMeetsE` under `Oracle.priv isPriv` for `uSampleFan`. -/
theorem uSampleFan_omeetsE_priv {w : ℕ} {p : Program} {f fRandMask : ℕ}
    (hp : p.procs[f]? = some (uSampleFan fRandMask))
    (hpRbm : p.procs[fRandMask]? = some randBelowMask) (isPriv : ℕ → Bool) :
    OMeetsE (Oracle.priv isPriv) w p f ((uSampleFanSpec w).toOSpec Unit)
      (fun x _ _ => (39 : ENNReal) + 10 * ((2 ^ x.2.2.2.2.2.2.2 : ENNReal) /
        ((fanIdSet x.2.1.m x.2.2.2.2.2.1).card : ENNReal))) :=
  uSampleFan_omeetsE rfl rfl hp hpRbm

/-- Oracle-parametric `OMeetsP` failure-probability bound for `uSampleFan`:
at step budget `39 + R * 10`, failure probability is at most `((2 ^ b - |fanIdSet|) / 2 ^ b) ^ R`. -/
theorem uSampleFan_omeetsP {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {f fRandMask : ℕ}
    (hOf : O.call f = none) (hOfRbm : O.call fRandMask = none)
    (hp : p.procs[f]? = some (uSampleFan fRandMask))
    (hpRbm : p.procs[fRandMask]? = some randBelowMask) (R : ℕ) :
    OMeetsP O w p f
      (((uSampleFanSpec w).withCost fun _ _ => 39 + R * 10).toOSpec σ)
      (fun x _ _ => (((2 ^ x.2.2.2.2.2.2.2 - (fanIdSet x.2.1.m x.2.2.2.2.2.1).card : ℕ) : ENNReal) /
        (2 ^ x.2.2.2.2.2.2.2 : ENNReal)) ^ R) := by
  rw [OMeetsP, hOf]
  refine ⟨uSampleFan fRandMask, hp, fun ⟨cCfg, uCfg, G, χ, U, idMap, dsD, b⟩ args ds₀ => ?_⟩
  intro st ds h hf c hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨⟨hregs, hds⟩, h1e, hc1⟩, hspec⟩ := hpre
  subst h1e; subst hc1; subst hds
  obtain ⟨h₂a, h₂b, c₂a, c₂b, -, rfl, rfl, hU_pre, hcred⟩ := hspec
  obtain ⟨h2be, hc2b⟩ := hcred
  subst h2be; subst hc2b
  simp only [uSampleFanSpec, Assn.iSup_apply] at hU_pre
  obtain ⟨uH, hU_pre⟩ := hU_pre
  obtain ⟨⟨rfl, hk1, hkb, hb, hw5⟩, hU⟩ := Assn.pure_mul_apply.mp hU_pre
  simp only [Heap.union_empty] at hd hin hok
  obtain ⟨hid_mem_U, l, hmem⟩ := uCompDS_activeFans_mem hU hok hin hw.2
  set k := (fanIdSet uCfg.m idMap).card
  have hlen : l.length = k := hmem.len_eq
  have hregs0 : st.regs 0 = uH := by simp [hregs, argRegs]
  have hregs1 : st.regs 1 = 2 ^ b - 1 := by simp [hregs, argRegs]
  let S : Set (ℕ → Bool) :=
    ⋃ j ∈ Finset.range R, ⋃ v ∈ Finset.range l.length, rbmRoundSet w l.length b st.pos j v
  have hsub : {ω | ¬ ∃ o st' ds' k' h' c',
      RunsO O w p ω (uSampleFan fRandMask) st ds o st' ds' k' ∧
      (((uSampleFanSpec w).toOSpec σ).post (cCfg, uCfg, G, χ, U, idMap, dsD, b)
        [uH, 2 ^ b - 1] ds o.value ds' * Assn.gc) h' c' ∧
      h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOkO O.isPriv w ∧
      (k' : ℤ) + c' ≤ 0 + (c₂a + ↑(39 + R * 10))} ⊆ Sᶜ := by
    intro ω hω hS
    apply hω
    simp only [S, Set.mem_iUnion] at hS
    obtain ⟨j, hj, v, hv, hrej, hacc⟩ := hS
    have hj_lt : j < R := Finset.mem_range.mp hj
    have hv_lt : v < l.length := Finset.mem_range.mp hv
    obtain ⟨st', hrun, hmem', -⟩ :=
      runsO_uSampleFan_of_round hOfRbm hpRbm hmem hregs0 hregs1 (hlen ▸ hk1) (hlen ▸ hkb) hb hw5
        hv_lt hrej hacc
    have hid_fan : l[v] ∈ fanIdSet uCfg.m idMap :=
      hmem.toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hv_lt)
    obtain ⟨-, gf, hgf⟩ := mem_fanIdSet.mp hid_fan
    refine ⟨.returned l[v], st', ds, 39 + (j + 1) * 10, h₂a, c₂a, hrun, ?_, hd, by rwa [hmem'], hok,
      by omega⟩
    refine ⟨h₂a, Heap.empty, c₂a, 0, Heap.disjoint_empty_right h₂a, by simp, by omega, ?_,
      by simp [Assn.gc_apply]⟩
    simp only [Spec.toOSpec, uSampleFanSpec, Outcome.value]
    refine Assn.pure_mul_apply.mpr ⟨trivial, ?_⟩
    rw [Assn.iSup_apply]
    exact ⟨uH, Assn.pure_mul_apply.mpr ⟨⟨rfl, hid_fan, gf, hgf, hid_mem_U _ _ hgf⟩, hU⟩⟩
  calc coins {ω | ¬ ∃ o st' ds' k' h' c', _}
      ≤ coins Sᶜ := measure_mono hsub
    _ = (((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)) ^ R := by
        rw [← hlen]; exact coins_rbm_compl_ge_rounds (hlen ▸ hkb) hb st.pos R

/-- Private-region-parametric `MeetsPPriv` form of `uSampleFan_omeetsP`. -/
theorem uSampleFan_meetsPPriv {w : ℕ} {p : Program} {f fRandMask : ℕ}
    (hp : p.procs[f]? = some (uSampleFan fRandMask))
    (hpRbm : p.procs[fRandMask]? = some randBelowMask) (R : ℕ) :
    MeetsPPriv w p f ((uSampleFanSpec w).withCost fun _ _ => 39 + R * 10)
      (fun x _ => (((2 ^ x.2.2.2.2.2.2.2 - (fanIdSet x.2.1.m x.2.2.2.2.2.1).card : ℕ) : ENNReal) /
        (2 ^ x.2.2.2.2.2.2.2 : ENNReal)) ^ R) :=
  fun _ => uSampleFan_omeetsP rfl rfl hp hpRbm R

/-- Oracle-parametric exponential tail bound (`OMeetsTail`) for `uSampleFan`:
`Pr[cost ≥ (1 + δ) * (49 * 2 ^ b / |fanIdSet|)] ≤ exp(-δ * 1)` for every `δ > 0`. -/
theorem uSampleFan_omeetsTail {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {f fRandMask : ℕ}
    (hOf : O.call f = none) (hOfRbm : O.call fRandMask = none)
    (hp : p.procs[f]? = some (uSampleFan fRandMask))
    (hpRbm : p.procs[fRandMask]? = some randBelowMask) :
    OMeetsTail O w p f ((uSampleFanSpec w).toOSpec σ)
      (fun x _ _ => 49 * ((2 ^ x.2.2.2.2.2.2.2 : ℝ) / ((fanIdSet x.2.1.m x.2.2.2.2.2.1).card : ℝ)))
      (fun _ _ _ => 1) := by
  rw [OMeetsTail, hOf]
  refine ⟨uSampleFan fRandMask, hp, fun ⟨cCfg, uCfg, G, χ, U, idMap, dsD, b⟩ args ds₀ => ?_⟩
  intro st ds h hf c hc hpre hd hin hok hw δ hδ
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨⟨hregs, hds⟩, h1e, hc1⟩, hspec⟩ := hpre
  subst h1e; subst hc1; subst hds
  simp only [Spec.toOSpec, uSampleFanSpec, Assn.iSup_apply] at hspec
  obtain ⟨uH, hspec⟩ := hspec
  obtain ⟨⟨rfl, hk1, hkb, hb, hw5⟩, hU⟩ := Assn.pure_mul_apply.mp hspec
  obtain ⟨hid_mem_U, l, hmem⟩ := uCompDS_activeFans_mem hU hok hin hw.2
  set k := (fanIdSet uCfg.m idMap).card
  have hlen : l.length = k := hmem.len_eq
  have hregs0 : st.regs 0 = uH := by simp [hregs, argRegs]
  have hregs1 : st.regs 1 = 2 ^ b - 1 := by simp [hregs, argRegs]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2bR : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hr1 : (1 : ℝ) ≤ (2 ^ b : ℝ) / (k : ℝ) := by
    rw [one_le_div hkR]; exact_mod_cast hkb
  set r : ℝ := (2 ^ b : ℝ) / (k : ℝ)
  have hr_nn : 0 ≤ r := div_nonneg (le_of_lt h2bR) (le_of_lt hkR)
  set R : ℕ := Nat.ceil (δ * r)
  have hR_ge : δ * r ≤ (R : ℝ) := Nat.le_ceil (δ * r)
  have hR_lt : (R : ℝ) < δ * r + 1 := Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hδ) hr_nn)
  have hcost_lt : (39 + R * 10 : ℝ) < (1 + δ) * (49 * r) := by nlinarith
  let S : Set (ℕ → Bool) :=
    ⋃ j ∈ Finset.range R, ⋃ v ∈ Finset.range l.length, rbmRoundSet w l.length b st.pos j v
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * (49 * r)) ≤
      costOfO O w p (uSampleFan fRandMask)
        (fun o _ ds' => ((uSampleFanSpec w).toOSpec σ).post
          (cCfg, uCfg, G, χ, U, idMap, dsD, b) [uH, 2 ^ b - 1] ds o.value ds') st ds hf ω} ⊆ Sᶜ := by
    intro ω hω hS
    simp only [S, Set.mem_iUnion] at hS
    obtain ⟨j, hj, v, hv, hrej, hacc⟩ := hS
    have hj_lt : j < R := Finset.mem_range.mp hj
    have hv_lt : v < l.length := Finset.mem_range.mp hv
    obtain ⟨st', hrun, hmem', -⟩ :=
      runsO_uSampleFan_of_round hOfRbm hpRbm hmem hregs0 hregs1 (hlen ▸ hk1) (hlen ▸ hkb) hb hw5
        hv_lt hrej hacc
    have hid_fan : l[v] ∈ fanIdSet uCfg.m idMap :=
      hmem.toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hv_lt)
    obtain ⟨-, gf, hgf⟩ := mem_fanIdSet.mp hid_fan
    have hend : OEndsAt O w p ω (uSampleFan fRandMask)
        (fun o _ ds' => ((uSampleFanSpec w).toOSpec σ).post
          (cCfg, uCfg, G, χ, U, idMap, dsD, b) [uH, 2 ^ b - 1] ds o.value ds')
        st ds hf (39 + (j + 1) * 10) := by
      refine ⟨.returned l[v], st', ds, h₂, hrun, ?_, hd, by rwa [hmem'], hok⟩
      refine ⟨h₂, Heap.empty, c₂, 0 - c₂, Heap.disjoint_empty_right h₂, by simp, by omega, ?_,
        by simp [Assn.gc_apply]; omega⟩
      simp only [Spec.toOSpec, uSampleFanSpec, Outcome.value]
      refine Assn.pure_mul_apply.mpr ⟨trivial, ?_⟩
      rw [Assn.iSup_apply]
      exact ⟨uH, Assn.pure_mul_apply.mpr ⟨⟨rfl, hid_fan, gf, hgf, hid_mem_U _ _ hgf⟩, hU⟩⟩
    rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend, ← ENNReal.ofReal_natCast] at hω
    have hge : (1 + δ) * (49 * r) ≤ ((39 + (j + 1) * 10 : ℕ) : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hω
    have hleR : ((39 + (j + 1) * 10 : ℕ) : ℝ) ≤ (39 + R * 10 : ℝ) := by
      exact_mod_cast (by omega : 39 + (j + 1) * 10 ≤ 39 + R * 10)
    linarith
  have hpow_le : (((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ)) ^ R ≤ Real.exp (-δ * 1) := by
    have hbase_nn : 0 ≤ ((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ) := by positivity
    have hbase_eq : ((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ) = 1 - (k : ℝ) / (2 ^ b : ℝ) := by
      rw [Nat.cast_sub hkb, Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self h2bR.ne']
    have hbase_exp : ((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ) ≤ Real.exp (-((k : ℝ) / (2 ^ b : ℝ))) := by
      rw [hbase_eq]
      have := Real.add_one_le_exp (-((k : ℝ) / (2 ^ b : ℝ)))
      linarith
    calc (((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ)) ^ R
        ≤ (Real.exp (-((k : ℝ) / (2 ^ b : ℝ)))) ^ R := pow_le_pow_left₀ hbase_nn hbase_exp R
      _ = Real.exp ((R : ℝ) * -((k : ℝ) / (2 ^ b : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-δ * 1) := by
          apply Real.exp_le_exp.mpr
          have hprod : (δ * r) * ((k : ℝ) / (2 ^ b : ℝ)) = δ := by
            dsimp only [r]; field_simp [hkR.ne', h2bR.ne']
          have hmul : (δ * r) * ((k : ℝ) / (2 ^ b : ℝ)) ≤ (R : ℝ) * ((k : ℝ) / (2 ^ b : ℝ)) :=
            mul_le_mul_of_nonneg_right hR_ge (div_nonneg (le_of_lt hkR) (le_of_lt h2bR))
          linarith
  calc coins {ω | ENNReal.ofReal ((1 + δ) * (49 * r)) ≤ _}
      ≤ coins Sᶜ := measure_mono hsub
    _ = (((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)) ^ R := by
        rw [← hlen]; exact coins_rbm_compl_ge_rounds (hlen ▸ hkb) hb st.pos R
    _ = ENNReal.ofReal ((((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ)) ^ R) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos h2bR,
          ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
        simp
    _ ≤ ENNReal.ofReal (Real.exp (-δ * 1)) := ENNReal.ofReal_le_ofReal hpow_le

/-- Private-region-parametric `OMeetsTail` under `Oracle.priv isPriv` for `uSampleFan`. -/
theorem uSampleFan_omeetsTail_priv {w : ℕ} {p : Program} {f fRandMask : ℕ}
    (hp : p.procs[f]? = some (uSampleFan fRandMask))
    (hpRbm : p.procs[fRandMask]? = some randBelowMask) (isPriv : ℕ → Bool) :
    OMeetsTail (Oracle.priv isPriv) w p f ((uSampleFanSpec w).toOSpec Unit)
      (fun x _ _ => 49 * ((2 ^ x.2.2.2.2.2.2.2 : ℝ) / ((fanIdSet x.2.1.m x.2.2.2.2.2.1).card : ℝ)))
      (fun _ _ _ => 1) :=
  uSampleFan_omeetsTail rfl rfl hp hpRbm

/-! ### Caller uniform-averaging and success-probability rules (`OTriE`) -/

/-- **Oracle-parametric expected-cost caller averaging rule for `uSampleFan`**:
calling `r := uSampleFan(euH, emask)` followed by `t` averages `E id` uniformly over all live
u-fan IDs `id ∈ fanIdSet uCfg.m idMap`. -/
theorem call_uSampleFan {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {f fRandMask r : ℕ} {euH emask : Expr} {t : Stmt}
    {ρ : Regs} {ds₀ : σ} {H F : Assn} {Q : Outcome → Regs → σ → Assn}
    {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {dsD : DictState}
    {uH b : ℕ} {E : ℕ → ENNReal}
    (hOf : O.call f = none) (hOfRbm : O.call fRandMask = none)
    (hp : p.procs[f]? = some (uSampleFan fRandMask))
    (hpRbm : p.procs[fRandMask]? = some randBelowMask)
    (hH : H = uCompDS w uH cCfg uCfg G χ U idMap dsD * F)
    (hk1 : 1 ≤ (fanIdSet uCfg.m idMap).card)
    (hkb : (fanIdSet uCfg.m idMap).card ≤ 2 ^ b) (hb : b ≤ w) (hw5 : 5 < 2 ^ w)
    (hargs : EvalsArgsO O.isPriv w ρ H [euH, emask] [uH, 2 ^ b - 1])
    (ht : ∀ id ∈ fanIdSet uCfg.m idMap,
      OTriE O w p (fun ρ' ds' => ⌜ρ' = Function.update ρ r id ∧ ds' = ds₀⌝ * H) t Q (E id)) :
    OTriE O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) (.seq (.call r f [euH, emask]) t) Q
      (((argsSize [euH, emask] + 41 : ℕ) : ENNReal) +
        10 * ((2 ^ b : ENNReal) / ((fanIdSet uCfg.m idMap).card : ENNReal)) +
        ((fanIdSet uCfg.m idMap).card : ENNReal)⁻¹ * ∑ id ∈ fanIdSet uCfg.m idMap, E id) := by
  intro st ds h hf c hc hpre hd hin hok hw
  obtain ⟨⟨rfl, rfl⟩, hH'⟩ := Assn.pure_mul_apply.mp hpre
  have hvs := hargs.eval rfl hH' hok hin.of_union_left
  subst hH
  obtain ⟨hU_h, hF_h, cU, cF, hdUF, rfl, rfl, hU, hF⟩ := hH'
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.addrOkO_union] at hok
  have hin_U : (hU_h.union (hF_h.union hf)).In st.mem := by rwa [← Heap.union_assoc]
  obtain ⟨-, l, hmem⟩ := uCompDS_activeFans_mem hU hok.1 hin_U hw.2
  set k := (fanIdSet uCfg.m idMap).card
  have hlen : l.length = k := hmem.len_eq
  let a : ℕ := argsSize [euH, emask] + 41
  let stjv : ℕ → ℕ → State := fun j v =>
    { st with regs := Function.update st.regs r (l.getD v 0), pos := st.pos + (j + 1) * w }
  have hstjv_w : ∀ j v (hv : v < l.length), WordsOk w (stjv j v) := fun j v hv => by
    have hlv : l.getD v 0 = l[v] := List.getD_eq_getElem l 0 hv
    have hlt := (hmem.elem_ok v hv).2.2.2
    refine ⟨fun i => ?_, hw.2⟩
    by_cases hi : i = r
    · subst hi; simp only [stjv, Function.update_self]; rwa [hlv]
    · simp only [stjv, Function.update_of_ne hi]; exact hw.1 i
  have hpiece : ∀ v ∈ Finset.range l.length, ∀ j : ℕ,
      (∫⁻ ω in rbmRoundSet w l.length b st.pos j v,
          costOfO O w p (.seq (.call r f [euH, emask]) t) Q st ds hf ω ∂coins) ≤
        coins (rbmRoundSet w l.length b st.pos j v) *
          (((a + (j + 1) * 10 : ℕ) : ENNReal) + E (l.getD v 0)) := by
    intro v hv j
    have hv_lt : v < l.length := Finset.mem_range.mp hv
    have hlv : l.getD v 0 = l[v] := List.getD_eq_getElem l 0 hv_lt
    have hid_fan : l[v] ∈ fanIdSet uCfg.m idMap :=
      hmem.toFinset ▸ List.mem_toFinset.mpr (List.getElem_mem hv_lt)
    have hpt : ∀ ω ∈ rbmRoundSet w l.length b st.pos j v,
        costOfO O w p (.seq (.call r f [euH, emask]) t) Q st ds hf ω ≤
          ((a + (j + 1) * 10 : ℕ) : ENNReal) + costOfO O w p t Q (stjv j v) ds hf ω := by
      intro ω ⟨hrej, hacc⟩
      let st0 : State := startState [uH, 2 ^ b - 1] st.mem st.pos
      obtain ⟨st₁, hrun₁, hmem₁, hpos₁⟩ :=
        runsO_uSampleFan_of_round (st := st0) hOfRbm hpRbm hmem
          (by rfl) (by rfl)
          (hlen ▸ hk1) (hlen ▸ hkb) hb hw5 hv_lt hrej hacc
      have hcall : RunsO O w p ω (.call r f [euH, emask]) st ds .normal (stjv j v) ds
          (argsSize [euH, emask] + (39 + (j + 1) * 10) + 1) := by
        refine (runsO_call_proc_iff hOf).mpr ⟨[uH, 2 ^ b - 1], uSampleFan fRandMask, .returned l[v],
          st₁, 39 + (j + 1) * 10, hvs, hp, hrun₁, rfl, ?_, rfl⟩
        cases st₁; dsimp only [stjv, st0, startState] at hmem₁ hpos₁ ⊢
        rw [hmem₁, hpos₁, hlv]; rfl
      by_cases h2 : ∃ k₂ : ℕ, OEndsAt O w p ω t Q (stjv j v) ds hf k₂
      · obtain ⟨k₂, o₂, st₂, ds₂, h₂, hrun₂, hq₂, hd₂, hin₂, hok₂⟩ := h2
        have hend : OEndsAt O w p ω (.seq (.call r f [euH, emask]) t) Q st ds hf
            ((argsSize [euH, emask] + (39 + (j + 1) * 10) + 1) + k₂ + 1) :=
          ⟨o₂, st₂, ds₂, h₂, runsO_seq_iff.mpr (Or.inr ⟨stjv j v, ds, _, k₂, hcall, hrun₂, rfl⟩),
            hq₂, hd₂, hin₂, hok₂⟩
        rw [costOfO_eq_nat_iff.mpr hend,
          costOfO_eq_nat_iff.mpr ⟨o₂, st₂, ds₂, h₂, hrun₂, hq₂, hd₂, hin₂, hok₂⟩]
        have hnat : (argsSize [euH, emask] + (39 + (j + 1) * 10) + 1) + k₂ + 1 =
            (a + (j + 1) * 10) + k₂ := by dsimp only [a]; omega
        rw [hnat, Nat.cast_add]
      · rw [costOfO_eq_top_iff.mpr h2]; simp
    have hA_dep : DependsOn (rbmRoundSet w l.length b st.pos j v) {i | i < st.pos + (j + 1) * w} :=
      (dependsOn_rbmRoundSet w l.length b st.pos j v hb).mono fun _ hi => hi.2
    have hf_dep : DependsOn (fun ω => ((a + (j + 1) * 10 : ℕ) : ENNReal) +
        costOfO O w p t Q (stjv j v) ds hf ω) {i | st.pos + (j + 1) * w ≤ i} := by
      intro ω₁ ω₂ heq
      have hcost := dependsOn_costOfO O w p t Q (stjv j v) ds hf
        (fun i hi => heq i (by simpa [stjv] using hi))
      simp only [hcost]
    have hf_meas : Measurable (fun ω => ((a + (j + 1) * 10 : ℕ) : ENNReal) +
        costOfO O w p t Q (stjv j v) ds hf ω) :=
      measurable_const.add (measurable_costOfO O w p t Q (stjv j v) ds hf)
    calc (∫⁻ ω in rbmRoundSet w l.length b st.pos j v,
            costOfO O w p (.seq (.call r f [euH, emask]) t) Q st ds hf ω ∂coins)
        ≤ ∫⁻ ω in rbmRoundSet w l.length b st.pos j v,
            (((a + (j + 1) * 10 : ℕ) : ENNReal) + costOfO O w p t Q (stjv j v) ds hf ω) ∂coins :=
          setLIntegral_mono_ae' (measurableSet_rbmRoundSet w l.length b st.pos j v hb)
            (Filter.Eventually.of_forall hpt)
      _ = coins (rbmRoundSet w l.length b st.pos j v) *
            ∫⁻ ω, (((a + (j + 1) * 10 : ℕ) : ENNReal) +
              costOfO O w p t Q (stjv j v) ds hf ω) ∂coins :=
          coins_setLIntegral_eq_mul_lt_ge (st.pos + (j + 1) * w) hA_dep hf_meas hf_dep
      _ = coins (rbmRoundSet w l.length b st.pos j v) *
            (((a + (j + 1) * 10 : ℕ) : ENNReal) +
              ∫⁻ ω, costOfO O w p t Q (stjv j v) ds hf ω ∂coins) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ coins (rbmRoundSet w l.length b st.pos j v) * (((a + (j + 1) * 10 : ℕ) : ENNReal) + E (l.getD v 0)) := by
          gcongr
          rw [hlv]
          have hpre_v : (fun ρ' ds' => ⌜ρ' = Function.update st.regs r l[v] ∧ ds' = ds⌝ *
              (uCompDS w uH cCfg uCfg G χ U idMap dsD * F)) (stjv j v).regs ds (hU_h.union hF_h) (cU + cF) :=
            Assn.pure_mul_apply.mpr ⟨⟨by simp only [stjv, hlv], rfl⟩,
              ⟨hU_h, hF_h, cU, cF, hdUF, rfl, rfl, hU, hF⟩⟩
          exact ht l[v] hid_fan (stjv j v) ds (hU_h.union hF_h) hf (cU + cF) hc hpre_v
            (Heap.disjoint_union_left.mpr hd) hin (Heap.addrOkO_union.mpr hok) (hstjv_w j v hv_lt)
  have hsum_E : (∑ v ∈ Finset.range l.length, E (l.getD v 0)) = ∑ id ∈ fanIdSet uCfg.m idMap, E id := by
    rw [← hmem.toFinset]
    symm
    refine Finset.sum_bij (fun id _ => l.idxOf id) ?_ ?_ ?_ ?_
    · intro id hid; exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hid))
    · intro id₁ hid₁ id₂ hid₂ heq
      have h1 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hid₁)
      have h2 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hid₂)
      have hg1 := List.getElem_idxOf h1
      have hg2 := List.getElem_idxOf h2
      rw [← hg1, ← hg2]; congr 1
    · intro v hv
      have hv_lt := Finset.mem_range.mp hv
      exact ⟨l[v], List.mem_toFinset.mpr (List.getElem_mem hv_lt), List.Nodup.idxOf_getElem hmem.nodup v hv_lt⟩
    · intro id hid
      have hi := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hid)
      rw [List.getD_eq_getElem l 0 hi, List.getElem_idxOf hi]
  have hae := coins_rbm_all_rounds_ae' (hlen ▸ hk1) (hlen ▸ hkb) hb st.pos
  calc (∫⁻ ω, costOfO O w p (.seq (.call r f [euH, emask]) t) Q st ds hf ω ∂coins)
      = ∫⁻ ω in Set.univ, costOfO O w p (.seq (.call r f [euH, emask]) t) Q st ds hf ω ∂coins :=
        (setLIntegral_univ _).symm
    _ = ∫⁻ ω in ⋃ v ∈ Finset.range l.length, ⋃ j : ℕ, rbmRoundSet w l.length b st.pos j v,
          costOfO O w p (.seq (.call r f [euH, emask]) t) Q st ds hf ω ∂coins :=
        (setLIntegral_congr hae).symm
    _ = ∑ v ∈ Finset.range l.length, ∫⁻ ω in ⋃ j : ℕ, rbmRoundSet w l.length b st.pos j v,
          costOfO O w p (.seq (.call r f [euH, emask]) t) Q st ds hf ω ∂coins := by
        rw [lintegral_biUnion_finset]
        · intro v₁ hv₁ v₂ hv₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h₁ h₂
          simp only [Set.mem_iUnion] at h₁ h₂
          obtain ⟨j₁, hm₁⟩ := h₁; obtain ⟨j₂, hm₂⟩ := h₂
          exact (Set.disjoint_left.mp (rbmRoundSet_disjoint (Finset.mem_range.mp hv₁)
            (Finset.mem_range.mp hv₂) (fun h => hne (congrArg Prod.snd h)))) hm₁ hm₂
        · intro v _; exact MeasurableSet.iUnion fun j => measurableSet_rbmRoundSet w l.length b st.pos j v hb
    _ ≤ ∑ v ∈ Finset.range l.length,
          ((l.length : ENNReal)⁻¹ * ((a : ENNReal) + 10 * ((2 ^ b : ENNReal) / (l.length : ENNReal))) +
            (l.length : ENNReal)⁻¹ * E (l.getD v 0)) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv_lt := Finset.mem_range.mp hv
        rw [lintegral_iUnion (fun j => measurableSet_rbmRoundSet w l.length b st.pos j v hb)
          (fun j₁ j₂ hne => rbmRoundSet_disjoint hv_lt hv_lt (fun h => hne (congrArg Prod.fst h)))]
        calc (∑' j : ℕ, ∫⁻ ω in rbmRoundSet w l.length b st.pos j v,
                costOfO O w p (.seq (.call r f [euH, emask]) t) Q st ds hf ω ∂coins)
            ≤ ∑' j : ℕ, coins (rbmRoundSet w l.length b st.pos j v) *
                (((a + (j + 1) * 10 : ℕ) : ENNReal) + E (l.getD v 0)) :=
              ENNReal.tsum_le_tsum fun j => hpiece v hv j
          _ = (∑' j : ℕ, (((a + (j + 1) * 10 : ℕ) : ENNReal)) * coins (rbmRoundSet w l.length b st.pos j v)) +
                (∑' j : ℕ, coins (rbmRoundSet w l.length b st.pos j v)) * E (l.getD v 0) := by
              simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, mul_comm (coins _)]
          _ = (l.length : ENNReal)⁻¹ * ((a : ENNReal) + 10 * ((2 ^ b : ENNReal) / (l.length : ENNReal))) +
                (l.length : ENNReal)⁻¹ * E (l.getD v 0) := by
              rw [tsum_cost_coins_rbmRoundSet' (hlen ▸ hk1) (hlen ▸ hkb) hb st.pos v a hv_lt,
                tsum_coins_rbmRoundSet' (hlen ▸ hkb) hb st.pos v hv_lt]
    _ = (a : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal)) +
          (k : ENNReal)⁻¹ * ∑ id ∈ fanIdSet uCfg.m idMap, E id := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (by simp), one_mul,
          ← Finset.mul_sum, hsum_E, hlen]

/-- **Oracle-parametric success-probability lower bound after `uSampleFan`**:
for any subset `GoodIds ⊆ fanIdSet uCfg.m idMap` on which the continuation `t` reaches `Q_good`
with finite expected cost, `r := uSampleFan(euH, emask); t` reaches `Q_good` with probability at
least `GoodIds.card / (fanIdSet uCfg.m idMap).card`. -/
theorem call_uSampleFan_prob {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {f fRandMask r : ℕ} {euH emask : Expr} {t : Stmt}
    {ρ : Regs} {ds₀ : σ} {H F : Assn} {Q_good : Outcome → Regs → σ → Assn}
    {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {dsD : DictState}
    {uH b : ℕ} {GoodIds : Finset ℕ} {E_good : ℕ → ENNReal}
    (hOf : O.call f = none) (hOfRbm : O.call fRandMask = none)
    (hp : p.procs[f]? = some (uSampleFan fRandMask))
    (hpRbm : p.procs[fRandMask]? = some randBelowMask)
    (hH : H = uCompDS w uH cCfg uCfg G χ U idMap dsD * F)
    (hk1 : 1 ≤ (fanIdSet uCfg.m idMap).card)
    (hkb : (fanIdSet uCfg.m idMap).card ≤ 2 ^ b) (hb : b ≤ w) (hw5 : 5 < 2 ^ w)
    (hargs : EvalsArgsO O.isPriv w ρ H [euH, emask] [uH, 2 ^ b - 1])
    (hGood : GoodIds ⊆ fanIdSet uCfg.m idMap)
    (ht : ∀ id ∈ GoodIds,
      OTriE O w p (fun ρ' ds' => ⌜ρ' = Function.update ρ r id ∧ ds' = ds₀⌝ * H) t Q_good (E_good id))
    (hfin : ∀ id ∈ GoodIds, E_good id ≠ ⊤)
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hpre : (⌜st.regs = ρ⌝ * H) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO O.isPriv w)
    (hw : WordsOk w st) :
    (GoodIds.card : ENNReal) / ((fanIdSet uCfg.m idMap).card : ENNReal) ≤
      coins {ω | ∃ k', OEndsAt O w p ω (.seq (.call r f [euH, emask]) t) Q_good st ds₀ hf k'} := by
  obtain ⟨rfl, hH'⟩ := Assn.pure_mul_apply.mp hpre
  have hvs := hargs.eval rfl hH' hok hin.of_union_left
  subst hH
  obtain ⟨hU_h, hF_h, cU, cF, hdUF, rfl, rfl, hU, hF⟩ := hH'
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.addrOkO_union] at hok
  have hin_U : (hU_h.union (hF_h.union hf)).In st.mem := by rwa [← Heap.union_assoc]
  obtain ⟨-, l, hmem⟩ := uCompDS_activeFans_mem hU hok.1 hin_U hw.2
  set k := (fanIdSet uCfg.m idMap).card
  have hlen : l.length = k := hmem.len_eq
  let GoodIdx : Finset ℕ := GoodIds.image (fun id => l.idxOf id)
  have hGoodIdx_card : GoodIdx.card = GoodIds.card := by
    refine Finset.card_image_of_injOn fun id₁ hid₁ id₂ hid₂ heq => ?_
    have h1 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (hmem.toFinset.symm ▸ hGood hid₁))
    have h2 := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (hmem.toFinset.symm ▸ hGood hid₂))
    rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]; congr 1
  have hGoodIdx_sub : GoodIdx ⊆ Finset.range l.length := by
    intro v hv
    obtain ⟨id, hid, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (hmem.toFinset.symm ▸ hGood hid)))
  let stjv : ℕ → ℕ → State := fun j v =>
    { st with regs := Function.update st.regs r (l.getD v 0), pos := st.pos + (j + 1) * w }
  let Ev : Set (ℕ → Bool) :=
    {ω | ∃ k', OEndsAt O w p ω (.seq (.call r f [euH, emask]) t) Q_good st ds₀ hf k'}
  -- On each `(v ∈ GoodIdx, j)`, the continuation terminates a.e.
  have hpiece : ∀ v ∈ GoodIdx, ∀ j : ℕ,
      coins (rbmRoundSet w l.length b st.pos j v) ≤
        coins (Ev ∩ rbmRoundSet w l.length b st.pos j v) := by
    intro v hv j
    obtain ⟨id, hid, rfl⟩ := Finset.mem_image.mp hv
    have hv_lt : l.idxOf id < l.length :=
      List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (hmem.toFinset.symm ▸ hGood hid))
    have hlv : l.getD (l.idxOf id) 0 = id := by
      rw [List.getD_eq_getElem l 0 hv_lt, List.getElem_idxOf hv_lt]
    have hstjv_w : WordsOk w (stjv j (l.idxOf id)) := by
      have hlt := (hmem.elem_ok (l.idxOf id) hv_lt).2.2.2
      rw [List.getElem_idxOf hv_lt] at hlt
      refine ⟨fun i => ?_, hw.2⟩
      by_cases hi : i = r
      · subst hi; simp only [stjv, Function.update_self]; rwa [hlv]
      · simp only [stjv, Function.update_of_ne hi]; exact hw.1 i
    have hpre_v : (fun ρ' ds' => ⌜ρ' = Function.update st.regs r id ∧ ds' = ds₀⌝ *
        (uCompDS w uH cCfg uCfg G χ U idMap dsD * F)) (stjv j (l.idxOf id)).regs ds₀
        (hU_h.union hF_h) (cU + cF) :=
      Assn.pure_mul_apply.mpr ⟨⟨by simp only [stjv, hlv], rfl⟩,
        ⟨hU_h, hF_h, cU, cF, hdUF, rfl, rfl, hU, hF⟩⟩
    have hlint_lt : (∫⁻ ω, costOfO O w p t Q_good (stjv j (l.idxOf id)) ds₀ hf ω ∂coins) < ⊤ :=
      lt_of_le_of_lt
        (ht id hid (stjv j (l.idxOf id)) ds₀ (hU_h.union hF_h) hf (cU + cF) hc hpre_v
          (Heap.disjoint_union_left.mpr hd) hin (Heap.addrOkO_union.mpr hok) hstjv_w)
        (lt_top_iff_ne_top.mpr (hfin id hid))
    have hae_fin : ∀ᵐ ω ∂coins, ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂ := by
      have hne := ae_lt_top (measurable_costOfO O w p t Q_good (stjv j (l.idxOf id)) ds₀ hf) hlint_lt.ne
      filter_upwards [hne] with ω hlt
      by_contra hnot
      exact (lt_irrefl ⊤) (costOfO_eq_top_iff.mpr hnot ▸ hlt)
    have hsub_t : {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} ∩
        rbmRoundSet w l.length b st.pos j (l.idxOf id) ⊆
        Ev ∩ rbmRoundSet w l.length b st.pos j (l.idxOf id) := by
      intro ω ⟨⟨k₂, o₂, st₂, ds₂, h₂, hrun₂, hq₂, hd₂, hin₂, hok₂⟩, hrej, hacc⟩
      refine ⟨?_, hrej, hacc⟩
      let st0 : State := startState [uH, 2 ^ b - 1] st.mem st.pos
      obtain ⟨st₁, hrun₁, hmem₁, hpos₁⟩ :=
        runsO_uSampleFan_of_round (st := st0) hOfRbm hpRbm hmem
          (by rfl) (by rfl)
          (hlen ▸ hk1) (hlen ▸ hkb) hb hw5 hv_lt hrej hacc
      have hcall : RunsO O w p ω (.call r f [euH, emask]) st ds₀ .normal (stjv j (l.idxOf id)) ds₀
          (argsSize [euH, emask] + (39 + (j + 1) * 10) + 1) := by
        refine (runsO_call_proc_iff hOf).mpr ⟨[uH, 2 ^ b - 1], uSampleFan fRandMask,
          .returned l[l.idxOf id], st₁, 39 + (j + 1) * 10, hvs, hp, hrun₁, rfl, ?_, rfl⟩
        cases st₁; dsimp only [stjv, st0, startState] at hmem₁ hpos₁ ⊢
        rw [hmem₁, hpos₁, hlv, List.getElem_idxOf hv_lt]; rfl
      exact ⟨_, o₂, st₂, ds₂, h₂, runsO_seq_iff.mpr (Or.inr ⟨stjv j (l.idxOf id), ds₀, _, k₂, hcall, hrun₂, rfl⟩),
        hq₂, hd₂, hin₂, hok₂⟩
    have hmeas_t : coins {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} = 1 := by
      have hc0 : coins {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂}ᶜ = 0 :=
        ae_iff.mp hae_fin
      have hmeas_set : MeasurableSet {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} := by
        have heq : {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} =
            (costOfO O w p t Q_good (stjv j (l.idxOf id)) ds₀ hf) ⁻¹' {x | x < ⊤} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          constructor
          · rintro ⟨k₂, hk₂⟩; rw [costOfO_eq_nat_iff.mpr hk₂]; exact ENNReal.coe_lt_top
          · intro hlt; by_contra hnot; exact (lt_irrefl ⊤) (costOfO_eq_top_iff.mpr hnot ▸ hlt)
        rw [heq]
        exact (measurable_costOfO O w p t Q_good (stjv j (l.idxOf id)) ds₀ hf) measurableSet_Iio
      have := prob_compl_eq_one_sub (μ := coins) hmeas_set
      rw [hc0] at this
      have hle1 : coins {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} ≤ 1 :=
        prob_le_one
      exact le_antisymm hle1 (tsub_eq_zero_iff_le.mp this.symm)
    have hA_dep : DependsOn (rbmRoundSet w l.length b st.pos j (l.idxOf id)) {i | i < st.pos + (j + 1) * w} :=
      (dependsOn_rbmRoundSet w l.length b st.pos j (l.idxOf id) hb).mono fun _ hi => hi.2
    have hB_dep : DependsOn {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂}
        {i | st.pos + (j + 1) * w ≤ i} := by
      intro ω₁ ω₂ heq
      have hcost := dependsOn_costOfO O w p t Q_good (stjv j (l.idxOf id)) ds₀ hf
        (fun i hi => heq i (by simpa [stjv] using hi))
      have hiff : ∀ ω, (∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂) ↔
          costOfO O w p t Q_good (stjv j (l.idxOf id)) ds₀ hf ω ≠ ⊤ := fun ω => by
        constructor
        · rintro ⟨k₂, hk₂⟩; rw [costOfO_eq_nat_iff.mpr hk₂]; exact ENNReal.natCast_ne_top k₂
        · intro hne; by_contra hnot; exact hne (costOfO_eq_top_iff.mpr hnot)
      exact propext (show (∃ k₂, OEndsAt O w p ω₁ t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂) ↔
        (∃ k₂, OEndsAt O w p ω₂ t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂) by
          rw [hiff ω₁, hiff ω₂, hcost])
    have hB_meas : MeasurableSet {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} := by
      have heq : {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} =
          (costOfO O w p t Q_good (stjv j (l.idxOf id)) ds₀ hf) ⁻¹' {x | x < ⊤} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        constructor
        · rintro ⟨k₂, hk₂⟩; rw [costOfO_eq_nat_iff.mpr hk₂]; exact ENNReal.coe_lt_top
        · intro hlt; by_contra hnot; exact (lt_irrefl ⊤) (costOfO_eq_top_iff.mpr hnot ▸ hlt)
      rw [heq]
      exact (measurable_costOfO O w p t Q_good (stjv j (l.idxOf id)) ds₀ hf) measurableSet_Iio
    have hindep : coins ({ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} ∩
        rbmRoundSet w l.length b st.pos j (l.idxOf id)) =
        coins (rbmRoundSet w l.length b st.pos j (l.idxOf id)) *
          coins {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} := by
      let B : Set (ℕ → Bool) := {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂}
      change coins (B ∩ rbmRoundSet w l.length b st.pos j (l.idxOf id)) =
        coins (rbmRoundSet w l.length b st.pos j (l.idxOf id)) * coins B
      rw [Set.inter_comm]
      have h1 := coins_setLIntegral_eq_mul_lt_ge (st.pos + (j + 1) * w) hA_dep
        ((measurable_const (a := (1 : ENNReal))).indicator hB_meas) (fun ω₁ ω₂ heq => by
          show B.indicator (fun _ => (1 : ENNReal)) ω₁ = B.indicator (fun _ => (1 : ENNReal)) ω₂
          have hbe : (ω₁ ∈ B) = (ω₂ ∈ B) := hB_dep heq
          by_cases h : ω₁ ∈ B
          · have h' : ω₂ ∈ B := hbe ▸ h; simp [Set.indicator, h, h']
          · have h' : ω₂ ∉ B := by rwa [← hbe]
            simp [Set.indicator, h, h'])
      simp only [lintegral_indicator hB_meas, setLIntegral_const, one_mul,
        Measure.restrict_apply hB_meas, Set.inter_comm] at h1
      exact h1
    calc coins (rbmRoundSet w l.length b st.pos j (l.idxOf id))
        = coins (rbmRoundSet w l.length b st.pos j (l.idxOf id)) *
            coins {ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} := by
          rw [hmeas_t, mul_one]
      _ = coins ({ω | ∃ k₂, OEndsAt O w p ω t Q_good (stjv j (l.idxOf id)) ds₀ hf k₂} ∩
            rbmRoundSet w l.length b st.pos j (l.idxOf id)) := hindep.symm
      _ ≤ coins (Ev ∩ rbmRoundSet w l.length b st.pos j (l.idxOf id)) := measure_mono hsub_t
  -- Sum over `(v ∈ GoodIdx, j : ℕ)`
  have hmeas_Ev : MeasurableSet Ev := by
    have heq : Ev = (costOfO O w p (.seq (.call r f [euH, emask]) t) Q_good st ds₀ hf) ⁻¹' {x | x < ⊤} := by
      ext ω; simp only [Ev, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨k', hk'⟩; rw [costOfO_eq_nat_iff.mpr hk']; exact ENNReal.coe_lt_top
      · intro hlt; by_contra hnot; exact (lt_irrefl ⊤) (costOfO_eq_top_iff.mpr hnot ▸ hlt)
    rw [heq]
    exact (measurable_costOfO O w p (.seq (.call r f [euH, emask]) t) Q_good st ds₀ hf) measurableSet_Iio
  calc (GoodIds.card : ENNReal) / (k : ENNReal)
      = ∑ v ∈ GoodIdx, (l.length : ENNReal)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, hGoodIdx_card, hlen, div_eq_mul_inv]
    _ = ∑ v ∈ GoodIdx, ∑' j : ℕ, coins (rbmRoundSet w l.length b st.pos j v) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        exact (tsum_coins_rbmRoundSet' (hlen ▸ hkb) hb st.pos v
          (Finset.mem_range.mp (hGoodIdx_sub hv))).symm
    _ ≤ ∑ v ∈ GoodIdx, ∑' j : ℕ, coins (Ev ∩ rbmRoundSet w l.length b st.pos j v) :=
        Finset.sum_le_sum fun v hv => ENNReal.tsum_le_tsum fun j => hpiece v hv j
    _ = ∑ v ∈ GoodIdx, coins (⋃ j : ℕ, (Ev ∩ rbmRoundSet w l.length b st.pos j v)) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv_lt := Finset.mem_range.mp (hGoodIdx_sub hv)
        rw [measure_iUnion]
        · intro j₁ j₂ hne
          exact (rbmRoundSet_disjoint hv_lt hv_lt (fun h => hne (congrArg Prod.fst h))).mono
            Set.inter_subset_right Set.inter_subset_right
        · intro j; exact hmeas_Ev.inter (measurableSet_rbmRoundSet w l.length b st.pos j v hb)
    _ = coins (⋃ v ∈ GoodIdx, ⋃ j : ℕ, (Ev ∩ rbmRoundSet w l.length b st.pos j v)) := by
        rw [measure_biUnion_finset]
        · intro v₁ hv₁ v₂ hv₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h₁ h₂
          simp only [Set.mem_iUnion] at h₁ h₂
          obtain ⟨j₁, -, hm₁⟩ := h₁; obtain ⟨j₂, -, hm₂⟩ := h₂
          exact (Set.disjoint_left.mp (rbmRoundSet_disjoint (Finset.mem_range.mp (hGoodIdx_sub hv₁))
            (Finset.mem_range.mp (hGoodIdx_sub hv₂)) (fun h => hne (congrArg Prod.snd h)))) hm₁ hm₂
        · intro v _
          exact MeasurableSet.iUnion fun j => hmeas_Ev.inter (measurableSet_rbmRoundSet w l.length b st.pos j v hb)
    _ ≤ coins Ev := measure_mono (by
        intro ω hω
        simp only [Set.mem_iUnion] at hω
        obtain ⟨_, _, _, hEv, _⟩ := hω
        exact hEv)

end Vizing.DS9
