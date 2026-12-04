module

public import Vizing.DS9.IntrusiveDLLDef
public import WordRAM.Std.ListFacts
public import WordRAM.Module
public import WordRAM.Syntax

/-!
# Intrusive doubly-linked list operations and array zeroing (`MeetsPriv`)

Verified WordRAM procedures for `dllBuckets` (`Vizing/DS9/IntrusiveDLLDef.lean`) and linear-time
array zeroing, all proved in `MeetsPriv` form (valid for every private dictionary region `isPriv`):

* `arrZero (a, n)` — zeroes `n` cells returning `Assn.free a n` in `O(n + 1)` time.
* `dllPrepend (aHead, aPrev, aNext, b, x)` — prepends `x` into bucket `b` in `O(1)` time.
* `dllUnlink (aHead, aPrev, aNext, b, x)` — unlinks `x` from bucket `b` in `O(1)` time.
* `dllCopy (aHead, aNext, b, dst)` — enumerates bucket `b` into `dst` in `O(|bucket b| + 1)` time.
* `dllMod` — self-contained leaf module bundling all four procedures.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.DS9

/-! ### `arrZero` -/

/-- Zero `n` contiguous cells starting at `a`. -/
wram_def arrZero (a, n) {
  for i in 0 .. n {
    mem[a + i] := 0
  }
  return 0
}

/-- Specification of `arrZero`: overwrites `xs` at `a` with `Assn.free a xs.length`. -/
def arrZeroSpec : Spec (List ℕ) where
  pre xs args := ⨆ (a : ℕ), ⌜args = [a, xs.length]⌝ * Assn.list a xs
  post xs args v := ⨆ (a : ℕ), ⌜args = [a, xs.length] ∧ v = 0⌝ * Assn.free a xs.length

private theorem set_zero_prefix {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (List.replicate i 0 ++ xs.drop i).set i 0 = List.replicate (i + 1) 0 ++ xs.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero, List.replicate_succ', List.append_assoc]
  rfl

theorem arrZero_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some arrZero) :
    MeetsPriv w p f (arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter xs
  sep_for fun i => ⟨[a, xs.length, i], (), i ≤ xs.length, 6 * (xs.length - i) + 4,
    [Assn.list a (List.replicate i 0 ++ xs.drop i)]⟩
  · sep_run
    exact set_zero_prefix hhi
  · sep_run
    rw [List.drop_length, List.append_nil, ← Assn.free]
    sep_entail

theorem arrZero_noOracle {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ}
    (hO : O.call f = none) (hp : p.procs[f]? = some arrZero) : p.NoOracle O f :=
  noOracle_of_noCalls hO hp fun _ h => by simp [arrZero, forRange, forUp, Stmt.DirectCalls] at h

/-! ### `dllPrepend` -/

/-- Prepend an unassigned element `x` into bucket `b` in `O(1)` time. -/
wram_def dllPrepend (aHead, aPrev, aNext, b, x) {
  old := mem[aHead + b]
  mem[aPrev + x] := 0
  mem[aNext + x] := old
  if 0 < old {
    mem[aPrev + (old - 1)] := x + 1
  }
  mem[aHead + b] := x + 1
  return 0
}

/-- Specification of `dllPrepend`: prepends `x` (`bucket x = none`) into bucket `b`. -/
def dllPrependSpec (w : ℕ) : Spec (ℕ × ℕ × (ℕ → Option ℕ)) where
  pre := fun (K, N, bucket) args => ⨆ (aHead : ℕ) (aPrev : ℕ) (aNext : ℕ) (b : ℕ) (x : ℕ),
    ⌜args = [aHead, aPrev, aNext, b, x] ∧ b < K ∧ x < N ∧ bucket x = none ∧ N < 2 ^ w⌝ *
    dllBuckets aHead aPrev aNext K N bucket
  post := fun (K, N, bucket) args v => ⨆ (aHead : ℕ) (aPrev : ℕ) (aNext : ℕ) (b : ℕ) (x : ℕ),
    ⌜args = [aHead, aPrev, aNext, b, x] ∧ v = 0⌝ *
    dllBuckets aHead aPrev aNext K N (Function.update bucket x (some b))

theorem dllPrepend_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dllPrepend) :
    MeetsPriv w p f ((dllPrependSpec w).withCost fun _ _ => 65) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨K, N, bucket⟩ with hb hx hnone hNw
  sep_words
  sep_apply dllBuckets_eq aHead aPrev aNext K N bucket
  have hhl := h.head_len; have hpl := h.prev_len; have hnl := h.next_len
  have hhead_b : head[b]'(by wr_omega) = match lists b with | [] => 0 | y0 :: _ => y0 + 1 := by
    have := h.head_eq b hb; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  cases hlb : lists b with
  | nil =>
    rw [hlb] at hhead_b; dsimp at hhead_b
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    rw [hhead_b]
    sep_apply dllBuckets_intro (h.prepend_nil hb hx hnone hlb)
    sep_run
  | cons y0 rest =>
    rw [hlb] at hhead_b; dsimp at hhead_b
    have hy0_N : y0 < N := h.lt_N b hb y0 (hlb ▸ List.mem_cons_self ..)
    have hprev_len' : (prev.set x 0).length = N := by simp [hpl]
    have hhb_lt : head[b]'(by wr_omega) - 1 < (prev.set x 0).length := by
      rw [hhead_b, hprev_len', Nat.add_sub_cancel]; exact hy0_N
    sep_step; sep_step; sep_step; sep_step
    · sep_step; sep_step
      have hset_eq : (prev.set x 0).set (head[b]'(by wr_omega) - 1) (x + 1) =
          (prev.set x 0).set y0 (x + 1) := by rw [hhead_b]; simp
      rw [hset_eq, hhead_b]
      sep_apply dllBuckets_intro (h.prepend_cons hb hx hnone hlb)
      sep_run
    · rw [hhead_b] at hcond; exact absurd hcond (Nat.not_succ_le_zero y0)

theorem dllPrepend_noOracle {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ}
    (hO : O.call f = none) (hp : p.procs[f]? = some dllPrepend) : p.NoOracle O f :=
  noOracle_of_noCalls hO hp fun _ h => by simp [dllPrepend, Stmt.DirectCalls] at h

/-! ### `dllUnlink` -/

/-- Unlink element `x` from its bucket `b` in `O(1)` time. -/
wram_def dllUnlink (aHead, aPrev, aNext, b, x) {
  p := mem[aPrev + x]
  q := mem[aNext + x]
  if 0 < p {
    mem[aNext + (p - 1)] := q
  } else {
    mem[aHead + b] := q
  }
  if 0 < q {
    mem[aPrev + (q - 1)] := p
  }
  mem[aPrev + x] := 0
  mem[aNext + x] := 0
  return 0
}

/-- Specification of `dllUnlink`: removes `x` (`bucket x = some b`) from bucket `b`. -/
def dllUnlinkSpec : Spec (ℕ × ℕ × (ℕ → Option ℕ)) where
  pre := fun (K, N, bucket) args => ⨆ (aHead : ℕ) (aPrev : ℕ) (aNext : ℕ) (b : ℕ) (x : ℕ),
    ⌜args = [aHead, aPrev, aNext, b, x] ∧ b < K ∧ x < N ∧ bucket x = some b⌝ *
    dllBuckets aHead aPrev aNext K N bucket
  post := fun (K, N, bucket) args v => ⨆ (aHead : ℕ) (aPrev : ℕ) (aNext : ℕ) (b : ℕ) (x : ℕ),
    ⌜args = [aHead, aPrev, aNext, b, x] ∧ v = 0⌝ *
    dllBuckets aHead aPrev aNext K N (Function.update bucket x none)

theorem dllUnlink_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some dllUnlink) :
    MeetsPriv w p f (dllUnlinkSpec.withCost fun _ _ => 95) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨K, N, bucket⟩ with hb hx hmem
  sep_words
  sep_apply dllBuckets_eq aHead aPrev aNext K N bucket
  have hhl := h.head_len; have hpl := h.prev_len; have hnl := h.next_len
  have hx_mem : x ∈ lists b := (h.mem_iff b hb x hx).mpr hmem
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hx_mem
  have hI' := h.unlink hb hx hmem hsplit
  have hpx_eq : prev[x]'(by wr_omega) = prev.getD x 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hqx_eq : next[x]'(by wr_omega) = next.getD x 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hp_lt : ∀ hp : 0 < prev.getD x 0, prev.getD x 0 - 1 < N := by
    intro hp0
    have hidx : l₁.length < (lists b).length := by rw [hsplit]; simp
    have hpa := h.prev_active b hb l₁.length hidx
    have hgx : (lists b)[l₁.length]'hidx = x := by simp [hsplit]
    rw [hgx] at hpa
    rw [hpa] at hp0 ⊢
    split_ifs at hp0 ⊢ with h0
    · omega
    · simp only [Nat.add_sub_cancel]
      exact h.lt_N b hb _ (List.getElem_mem _)
  have hq_lt : ∀ hq : 0 < next.getD x 0, next.getD x 0 - 1 < N := by
    intro hq0
    have hidx : l₁.length < (lists b).length := by rw [hsplit]; simp
    have hna := h.next_active b hb l₁.length hidx
    have hgx : (lists b)[l₁.length]'hidx = x := by simp [hsplit]
    rw [hgx] at hna
    rw [hna] at hq0 ⊢
    split_ifs at hq0 ⊢ with hlast
    · simp only [Nat.add_sub_cancel]
      exact h.lt_N b hb _ (List.getElem_mem _)
    · omega
  sep_step; sep_step
  by_cases hp0 : 0 < prev.getD x 0
  · have hp_N : prev.getD x 0 - 1 < N := hp_lt hp0
    by_cases hq0 : 0 < next.getD x 0
    · have hq_N : next.getD x 0 - 1 < N := hq_lt hq0
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      simp only [hp0, hq0, ↓reduceIte] at hI'
      rw [hpx_eq, hqx_eq]
      sep_apply dllBuckets_intro hI'
      sep_run
    · sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      simp only [hp0, hq0, ↓reduceIte] at hI'
      rw [hpx_eq, hqx_eq]
      sep_apply dllBuckets_intro hI'
      sep_run
  · by_cases hq0 : 0 < next.getD x 0
    · have hq_N : next.getD x 0 - 1 < N := hq_lt hq0
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      simp only [hp0, hq0, ↓reduceIte] at hI'
      rw [hpx_eq, hqx_eq]
      sep_apply dllBuckets_intro hI'
      sep_run
    · sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      simp only [hp0, hq0, ↓reduceIte] at hI'
      rw [hpx_eq, hqx_eq]
      sep_apply dllBuckets_intro hI'
      sep_run

theorem dllUnlink_noOracle {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ}
    (hO : O.call f = none) (hp : p.procs[f]? = some dllUnlink) : p.NoOracle O f :=
  noOracle_of_noCalls hO hp fun _ h => by simp [dllUnlink, Stmt.DirectCalls] at h

/-! ### `dllCopy` -/

/-- Copy all elements of bucket `b` into `dst[0 .. len - 1]`, returning `len = |bucket b|`. -/
wram_def dllCopy (aHead, aNext, b, dst) {
  cur := mem[aHead + b]
  len := 0
  while 0 < cur {
    x := cur - 1
    mem[dst + len] := x
    len := len + 1
    cur := mem[aNext + x]
  }
  return len
}

/-- Specification of `dllCopy`: writes a duplicate-free list `ls` with
`ls.toFinset = bucketSet N bucket b` into the prefix of `dst` and returns
`ls.length = (bucketSet N bucket b).card` in `O(|bucket b| + 1)` time. -/
def dllCopySpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × (ℕ → Option ℕ) × ℕ × List ℕ) where
  pre := fun (aPrev, K, N, bucket, b, ys) args => ⨆ (aHead : ℕ) (aNext : ℕ) (dst : ℕ),
    ⌜args = [aHead, aNext, b, dst] ∧ b < K ∧ (bucketSet N bucket b).card ≤ ys.length ∧ N < 2 ^ w⌝ *
    dllBuckets aHead aPrev aNext K N bucket * Assn.list dst ys
  post := fun (aPrev, K, N, bucket, b, ys) args v =>
    ⨆ (aHead : ℕ) (aNext : ℕ) (dst : ℕ) (ls : List ℕ),
      ⌜args = [aHead, aNext, b, dst] ∧ v = ls.length ∧
        ls.length = (bucketSet N bucket b).card ∧ ls.Nodup ∧
        ls.toFinset = bucketSet N bucket b⌝ *
      dllBuckets aHead aPrev aNext K N bucket * Assn.list dst (ls ++ ys.drop ls.length)

private theorem set_prefix_append_drop {ls ys : List ℕ} {i : ℕ}
    (hi : i < ls.length) (hle : ls.length ≤ ys.length) :
    (ls.take i ++ ys.drop i).set i ls[i] = ls.take (i + 1) ++ ys.drop (i + 1) := by
  have h1 : (ls.take i).length = i := by simp; omega
  rw [List.set_append_right _ _ (by omega), h1, Nat.sub_self,
    List.drop_eq_getElem_cons (by omega : i < ys.length), List.set_cons_zero,
    List.take_succ_eq_append_getElem hi, List.append_assoc]
  rfl

theorem dllCopy_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some dllCopy) :
    MeetsPriv w p f ((dllCopySpec w).withCost fun x _ => 30 * (bucketSet x.2.2.1 x.2.2.2.1 x.2.2.2.2.1).card + 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨aPrev, K, N, bucket, b, ys⟩ with hb hcard hNw
  sep_words
  sep_apply dllBuckets_eq aHead aPrev aNext K N bucket
  have hhl := h.head_len; have hpl := h.prev_len; have hnl := h.next_len
  have hlen_card : (lists b).length = (bucketSet N bucket b).card := h.length_eq_card hb
  have hlen_le_N : (lists b).length ≤ N := by
    rw [hlen_card]; exact (Finset.card_filter_le _ _).trans (by simp)
  have hhead_b : head[b]'(by wr_omega) =
      if h0 : 0 < (lists b).length then (lists b)[0]'h0 + 1 else 0 := by
    have hq := h.head_eq b hb
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hq
    cases hlb : lists b with
    | nil => simp [hlb] at hq ⊢; exact hq
    | cons x t => simp [hlb] at hq ⊢; exact hq
  sep_step; sep_step
  sep_while
    (fun (st : ℕ × ℕ) =>
      ⟨[aHead, aNext, b, dst,
          if hlt : st.1 < (lists b).length then (lists b)[st.1]'hlt + 1 else 0,
          st.1, st.2],
        (),
        st.1 ≤ (lists b).length,
        26 * ((lists b).length - st.1) + 8,
        [Assn.list aHead head, Assn.list aPrev prev, Assn.list aNext next,
          Assn.list dst ((lists b).take st.1 ++ ys.drop st.1)]⟩)
    (fun st => (lists b).length - st.1) from (0, 0) with ⟨i, xtmp⟩
  · have hilt : i < (lists b).length := by
      by_contra hnot
      simp only [hnot, ↓reduceDIte] at hcond
      omega
    have hcur_eq : (if hlt : i < (lists b).length then (lists b)[i]'hlt + 1 else 0) =
        (lists b)[i]'hilt + 1 := by simp [hilt]
    have hxi_N : (lists b)[i]'hilt < N := h.lt_N b hb _ (List.getElem_mem hilt)
    have hnext_i : next[(lists b)[i]'hilt]'(by wr_omega) =
        if hlast : i + 1 < (lists b).length then (lists b)[i + 1]'hlast + 1 else 0 := by
      have hna := h.next_active b hb i hilt
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hna
    have hdst_len : ((lists b).take i ++ ys.drop i).length = ys.length := by
      simp; wr_omega
    rw [hcur_eq]
    sep_run
    rw [hx]
    exact set_prefix_append_drop hilt (by wr_omega)
  · have hieq : i = (lists b).length := by
      by_contra hne
      have hilt : i < (lists b).length := by omega
      simp only [hilt, ↓reduceDIte] at hcond
      omega
    subst hieq
    sep_apply dllBuckets_intro h
    rw [List.take_length]
    sep_run
    · exact h.nodup b hb
    · exact h.toFinset_eq hb

theorem dllCopy_noOracle {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ}
    (hO : O.call f = none) (hp : p.procs[f]? = some dllCopy) : p.NoOracle O f :=
  noOracle_of_noCalls hO hp fun _ h => by simp [dllCopy, Stmt.DirectCalls] at h

/-! ### Module bundling the intrusive DLL and zeroing helpers -/

/-- Module providing `arrZero`, `dllPrepend`, `dllUnlink`, and `dllCopy` (all leaf procedures,
deterministic and non-recursive). -/
def dllMod : Module String :=
  ⟨[("ds9ArrZero", fun _ => arrZero),
    ("ds9DllPrepend", fun _ => dllPrepend),
    ("ds9DllUnlink", fun _ => dllUnlink),
    ("ds9DllCopy", fun _ => dllCopy)]⟩

theorem dllMod_noRand : dllMod.NoRand := by
  unfold dllMod; wram_no_rand

end Vizing.DS9
