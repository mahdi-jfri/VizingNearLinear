module

public import Vizing.DS.ColorCountDef
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated
public import WordRAM.Std.ListFacts
public import Vizing.Prob.OracleGlue

/-!
# Counts of colors: lookup, least-common query, inc/dec, zero-init, and clear

Core operations on `colorCount a M maxC cnt` (`Vizing/DS/ColorCountDef.lean`):

* `colorCountGet (a, c)`: return `cnt c` in `O(1)`.
* `colorCountMin (a)`: return a color `c < M` of minimum count in `O(1)` (for `0 < M`).
* `colorCountLeast (a, j, dst)`: write the `j` least common colors (`j ≤ M`) into `dst` in
  `O(j + 1)` time, certified distinct in `{0, …, M - 1}` with counts `≤` all other colors.
* `colorCountInc (a, c)`: increment `cnt c` (when `cnt c < maxC`) in `O(1)` (branchless).
* `colorCountDec (a, c)`: decrement `cnt c` (when `0 < cnt c`) in `O(1)` (branchless).
* `colorCountInitZero (a, M, maxC)`: initialize all counts to `0` from `Assn.free a (3 * M + maxC + 4)`
  in `O(M + 1)` time.
* `colorCountClear (a)`: zero all modified cells in `O(M + maxCount M cnt + 1)` (hence
  `O(M + totalCount M cnt + 1)`) time, returning `Assn.free a (3 * M + maxC + 4)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Get count and minimum color -/

wram_def colorCountGet (a, c) {
  return mem[a + 2 + c]
}

/-- Query `cnt c` for `c < M` in `O(1)` time. -/
def colorCountGetSpec : Spec (ℕ × ℕ × (ℕ → ℕ)) where
  pre := fun (M, maxC, cnt) args => ⨆ (a : ℕ) (c : ℕ),
    ⌜args = [a, c] ∧ c < M⌝ * colorCount a M maxC cnt
  post := fun (M, maxC, cnt) args v => ⨆ (a : ℕ) (c : ℕ),
    ⌜args = [a, c] ∧ v = cnt c⌝ * colorCount a M maxC cnt

theorem colorCountGet_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountGet) :
    MeetsPriv w p f (colorCountGetSpec.withCost fun _ _ => 14) := by
  intro isPriv
  sep_enter ⟨M, maxC, cnt⟩ with hc
  sep_words
  sep_apply colorCount_eq a M maxC cnt
  have hcl := h.cntL_len
  sep_run
  · sep_apply colorCount_intro h
    sep_entail
  · have := h.cntL_eq c hc
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this

theorem colorCountGet_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountGet) :
    Meets w p f (colorCountGetSpec.withCost fun _ _ => 14) :=
  (colorCountGet_meetsPriv hp).meets

wram_def colorCountMin (a) {
  M := mem[a]
  return mem[a + 2 + M]
}

/-- Query a least common color `c < M` (for `0 < M`) in `O(1)` time. -/
def colorCountMinSpec : Spec (ℕ × ℕ × (ℕ → ℕ)) where
  pre := fun (M, maxC, cnt) args => ⨆ (a : ℕ),
    ⌜args = [a] ∧ 0 < M⌝ * colorCount a M maxC cnt
  post := fun (M, maxC, cnt) args v => ⨆ (a : ℕ),
    ⌜args = [a] ∧ v < M ∧ ∀ c' < M, cnt v ≤ cnt c'⌝ * colorCount a M maxC cnt

theorem colorCountMin_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountMin) :
    MeetsPriv w p f (colorCountMinSpec.withCost fun _ _ => 20) := by
  intro isPriv
  sep_enter ⟨M, maxC, cnt⟩ with hM
  sep_words
  sep_apply colorCount_eq a M maxC cnt
  have hol := h.ord_len
  sep_run
  · sep_apply colorCount_intro h
    sep_entail
  · have hlt := h.ord_lt 0 hM
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hlt
  · intro c' hc'
    have hsort := h.ord_sorted (i := 0) (j := pos.getD c' 0) (Nat.zero_le _) (h.pos_lt c' hc')
    rw [h.ord_pos c' hc', List.getD_eq_getElem _ _ (by wr_omega)] at hsort
    exact hsort

theorem colorCountMin_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountMin) :
    Meets w p f (colorCountMinSpec.withCost fun _ _ => 20) :=
  (colorCountMin_meetsPriv hp).meets

/-! ### Extract the `j` least common colors -/

wram_def colorCountLeast (a, j, dst) {
  M := mem[a]
  for i in 0 .. j {
    mem[dst + i] := mem[a + 2 + M + i]
  }
  return 0
}

/-- Extract the `j` least common colors (`j ≤ M`) into `dst` in `O(j + 1)` time. The output list
`ls` has length `j`, no duplicates, all entries `< M`, and every entry has count at most the count
of every color `< M` not in `ls`. -/
def colorCountLeastSpec : Spec (ℕ × ℕ × (ℕ → ℕ) × List ℕ) where
  pre := fun (M, maxC, cnt, ys) args => ⨆ (a : ℕ) (dst : ℕ),
    ⌜args = [a, ys.length, dst] ∧ ys.length ≤ M⌝ * colorCount a M maxC cnt * Assn.list dst ys
  post := fun (M, maxC, cnt, ys) args v => ⨆ (a : ℕ) (dst : ℕ) (ls : List ℕ),
    ⌜args = [a, ys.length, dst] ∧ v = 0 ∧
      ls.length = ys.length ∧ ls.Nodup ∧ (∀ c ∈ ls, c < M) ∧
      (∀ c ∈ ls, ∀ c' < M, c' ∉ ls → cnt c ≤ cnt c')⌝ *
    colorCount a M maxC cnt * Assn.list dst ls

theorem colorCountLeast_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountLeast) :
    MeetsPriv w p f (colorCountLeastSpec.withCost fun x _ => 30 * x.2.2.2.length + 30) := by
  intro isPriv
  sep_enter ⟨M, maxC, cnt, ys⟩ with hj
  sep_words
  sep_apply colorCount_eq a M maxC cnt
  have hol := h.ord_len
  sep_run
  sep_for fun i => ⟨[a, ys.length, dst, M, i], (), i ≤ ys.length, 16 * (ys.length - i) + 4,
    [a ↦ M, a + 1 ↦ maxC, Assn.list (a + 2) cntL, Assn.list (a + 2 + M) ord,
      Assn.list (a + 2 + 2 * M) pos, Assn.list (a + 2 + 3 * M) ge,
      Assn.list dst ((ord.take ys.length).take i ++ ys.drop i)]⟩
  · have hi_ord : i < ord.length := by wr_omega
    have hlen_t : (ord.take ys.length).length = ys.length := by simp [hol, hj]
    sep_run
    exact set_take_append_drop (by wr_omega) (by wr_omega) (by simp)
  · sep_run
    · sep_apply colorCount_intro h
      sep_entail
    · rw [List.drop_length, List.append_nil, List.take_of_length_le (by simp [hol, hj])]
      exact (h.least_spec hj).2.1
    · rw [List.drop_length, List.append_nil, List.take_of_length_le (by simp [hol, hj])]
      exact (h.least_spec hj).2.2.1
    · rw [List.drop_length, List.append_nil, List.take_of_length_le (by simp [hol, hj])]
      exact (h.least_spec hj).2.2.2

theorem colorCountLeast_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountLeast) :
    Meets w p f (colorCountLeastSpec.withCost fun x _ => 30 * x.2.2.2.length + 30) :=
  (colorCountLeast_meetsPriv hp).meets

/-! ### Increment and Decrement -/

wram_def colorCountInc (a, c) {
  M := mem[a]
  v := mem[a + 2 + c]
  i := mem[a + 2 + 2 * M + c]
  g := mem[a + 2 + 3 * M + v + 1]
  last := M - g - 1
  d := mem[a + 2 + M + last]
  mem[a + 2 + M + i] := d
  mem[a + 2 + M + last] := c
  mem[a + 2 + 2 * M + d] := i
  mem[a + 2 + 2 * M + c] := last
  mem[a + 2 + 3 * M + v + 1] := g + 1
  mem[a + 2 + c] := v + 1
  return 0
}

/-- Increment `cnt c` by `1` (for `c < M` and `cnt c < maxC`) in `O(1)` time. -/
def colorCountIncSpec : Spec (ℕ × ℕ × (ℕ → ℕ)) where
  pre := fun (M, maxC, cnt) args => ⨆ (a : ℕ) (c : ℕ),
    ⌜args = [a, c] ∧ c < M ∧ cnt c < maxC⌝ * colorCount a M maxC cnt
  post := fun (M, maxC, cnt) args v => ⨆ (a : ℕ) (c : ℕ),
    ⌜args = [a, c] ∧ v = 0⌝ * colorCount a M maxC (Function.update cnt c (cnt c + 1))

theorem colorCountInc_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountInc) :
    MeetsPriv w p f (colorCountIncSpec.withCost fun _ _ => 140) := by
  intro isPriv
  sep_enter ⟨M, maxC, cnt⟩ with hc hvc
  sep_words
  sep_apply colorCount_eq a M maxC cnt
  have hcl := h.cntL_len
  have hol := h.ord_len
  have hpl := h.pos_len
  have hgl := h.ge_len
  have hcnt_eq : cntL[c]'(by wr_omega) = cnt c := by
    have := h.cntL_eq c hc; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hpos_eq : pos[c]'(by wr_omega) = pos.getD c 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hpos_lt : pos[c]'(by wr_omega) < M := by rw [hpos_eq]; exact h.pos_lt c hc
  have hge_eq : ge[cnt c + 1]'(by wr_omega) = countGE M cnt (cnt c + 1) := by
    have := h.ge_eq (cnt c + 1) (by wr_omega)
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hge_lt : countGE M cnt (cnt c + 1) < M := countGE_lt_of_exists_lt hc (Nat.lt_succ_self _)
  have hlast_lt : M - countGE M cnt (cnt c + 1) - 1 < M := by wr_omega
  have hord_eq : ord[M - countGE M cnt (cnt c + 1) - 1]'(by wr_omega) =
      ord.getD (M - countGE M cnt (cnt c + 1) - 1) 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hd_lt : ord[M - countGE M cnt (cnt c + 1) - 1]'(by wr_omega) < M := by
    rw [hord_eq]; exact h.ord_lt _ hlast_lt
  have hI' := h.inc hc hvc
  dsimp only at hI'
  sep_step; sep_step
  rw [hcnt_eq]
  sep_step; sep_step
  subst hg
  rw [hge_eq]
  sep_step; sep_step
  subst hlast
  sep_run
  rw [hpos_eq, hord_eq]
  sep_apply colorCount_intro hI'
  sep_entail

theorem colorCountInc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountInc) :
    Meets w p f (colorCountIncSpec.withCost fun _ _ => 140) :=
  (colorCountInc_meetsPriv hp).meets

wram_def colorCountDec (a, c) {
  M := mem[a]
  v := mem[a + 2 + c]
  i := mem[a + 2 + 2 * M + c]
  g := mem[a + 2 + 3 * M + v]
  first := M - g
  d := mem[a + 2 + M + first]
  mem[a + 2 + M + i] := d
  mem[a + 2 + M + first] := c
  mem[a + 2 + 2 * M + d] := i
  mem[a + 2 + 2 * M + c] := first
  mem[a + 2 + 3 * M + v] := g - 1
  mem[a + 2 + c] := v - 1
  return 0
}

/-- Decrement `cnt c` by `1` (for `c < M` and `0 < cnt c`) in `O(1)` time. -/
def colorCountDecSpec : Spec (ℕ × ℕ × (ℕ → ℕ)) where
  pre := fun (M, maxC, cnt) args => ⨆ (a : ℕ) (c : ℕ),
    ⌜args = [a, c] ∧ c < M ∧ 0 < cnt c⌝ * colorCount a M maxC cnt
  post := fun (M, maxC, cnt) args v => ⨆ (a : ℕ) (c : ℕ),
    ⌜args = [a, c] ∧ v = 0⌝ * colorCount a M maxC (Function.update cnt c (cnt c - 1))

theorem colorCountDec_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountDec) :
    MeetsPriv w p f (colorCountDecSpec.withCost fun _ _ => 140) := by
  intro isPriv
  sep_enter ⟨M, maxC, cnt⟩ with hc hpos_c
  sep_words
  sep_apply colorCount_eq a M maxC cnt
  have hvc : cnt c ≤ maxC := h.cnt_le c hc
  have hcl := h.cntL_len
  have hol := h.ord_len
  have hpl := h.pos_len
  have hgl := h.ge_len
  have hcnt_eq : cntL[c]'(by wr_omega) = cnt c := by
    have := h.cntL_eq c hc; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hpos_eq : pos[c]'(by wr_omega) = pos.getD c 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hpos_lt : pos[c]'(by wr_omega) < M := by rw [hpos_eq]; exact h.pos_lt c hc
  have hge_eq : ge[cnt c]'(by wr_omega) = countGE M cnt (cnt c) := by
    have := h.ge_eq (cnt c) (by wr_omega)
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hge_pos : 0 < countGE M cnt (cnt c) := countGE_pos_of_exists_ge hc le_rfl
  have hge_le : countGE M cnt (cnt c) ≤ M := countGE_le M cnt (cnt c)
  have hfirst_lt : M - countGE M cnt (cnt c) < M := by wr_omega
  have hord_eq : ord[M - countGE M cnt (cnt c)]'(by wr_omega) =
      ord.getD (M - countGE M cnt (cnt c)) 0 :=
    (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hd_lt : ord[M - countGE M cnt (cnt c)]'(by wr_omega) < M := by
    rw [hord_eq]; exact h.ord_lt _ hfirst_lt
  have hI' := h.dec hc hpos_c
  dsimp only at hI'
  sep_step; sep_step
  rw [hcnt_eq]
  sep_step; sep_step
  subst hg
  rw [hge_eq]
  sep_step; sep_step
  subst hfirst
  sep_run
  rw [hpos_eq, hord_eq]
  sep_apply colorCount_intro hI'
  sep_entail

theorem colorCountDec_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountDec) :
    Meets w p f (colorCountDecSpec.withCost fun _ _ => 140) :=
  (colorCountDec_meetsPriv hp).meets

/-! ### Zero-initialization -/

wram_def colorCountInitZero (a, M, maxC) {
  mem[a] := M
  mem[a + 1] := maxC
  for i in 0 .. M {
    mem[a + 2 + M + i] := i
    mem[a + 2 + 2 * M + i] := i
  }
  mem[a + 2 + 3 * M] := M
  return 0
}

/-- Initialize a `colorCount` with all counts `0` from `3 * M + maxC + 4` zeroed cells in
`O(M + 1)` time (independent of `maxC`). -/
def colorCountInitZeroSpec : Spec (ℕ × ℕ) where
  pre := fun (M, maxC) args => ⨆ (a : ℕ),
    ⌜args = [a, M, maxC]⌝ * Assn.free a (3 * M + maxC + 4)
  post := fun (M, maxC) args v => ⨆ (a : ℕ),
    ⌜args = [a, M, maxC] ∧ v = 0⌝ * colorCount a M maxC (fun _ => 0)

theorem set_range_replicate_cc {M i : ℕ} (hi : i < M) :
    (List.range i ++ List.replicate (M - i) 0).set i i =
      List.range (i + 1) ++ List.replicate (M - (i + 1)) 0 := by
  refine List.ext_getElem (by simp; wr_omega) fun j hj₁ hj₂ => ?_
  rw [List.getElem_set]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [List.getElem_append_left (by simp), List.getElem_range]
  · simp only [hij, ↓reduceIte]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
        List.getElem_range, List.getElem_range]
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega),
        List.getElem_replicate, List.getElem_replicate]

theorem colorCountInitZero_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountInitZero) :
    MeetsPriv w p f (colorCountInitZeroSpec.withCost fun x _ => 50 * x.1 + 50) := by
  intro isPriv
  sep_enter ⟨M, maxC⟩
  sep_apply free_split_colorCount a M maxC
  sep_words
  have hge_end := hwords_6 (List.ne_nil_of_length_pos (by simp))
  simp only [List.length_replicate] at hge_end
  have h3 : 3 < 2 ^ w := by wr_omega
  sep_run
  sep_for fun i => ⟨[a, M, maxC, i], (), i ≤ M, 35 * (M - i) + 20,
    [a ↦ M, a + 1 ↦ maxC,
      Assn.list (a + 2) (List.replicate M 0),
      Assn.list (a + 2 + M) (List.range i ++ List.replicate (M - i) 0),
      Assn.list (a + 2 + 2 * M) (List.range i ++ List.replicate (M - i) 0),
      Assn.list (a + 2 + 3 * M) (List.replicate (maxC + 2) 0)]⟩
  · sep_run
    · exact set_range_replicate_cc hhi
    · exact set_range_replicate_cc hhi
  · sep_run
    have hr : List.range M ++ List.replicate (M - M) 0 = List.range M := by simp
    rw [hr]
    sep_apply colorCount_intro (ColorCountInv.initZero M maxC)
    sep_entail

theorem colorCountInitZero_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountInitZero) :
    Meets w p f (colorCountInitZeroSpec.withCost fun x _ => 50 * x.1 + 50) :=
  (colorCountInitZero_meetsPriv hp).meets

/-! ### Clear -/

wram_def colorCountClear (a) {
  M := mem[a]
  mx := 0
  if 0 < M {
    lastC := mem[a + 2 + M + M - 1]
    mx := mem[a + 2 + lastC]
  }
  for i in 0 .. M {
    mem[a + 2 + i] := 0
    mem[a + 2 + M + i] := 0
    mem[a + 2 + 2 * M + i] := 0
  }
  for v in 0 .. mx + 1 {
    mem[a + 2 + 3 * M + v] := 0
  }
  mem[a] := 0
  mem[a + 1] := 0
  return 0
}

/-- Clear a `colorCount` in `O(M + maxCount M cnt + 1)` time (hence `O(M + totalCount M cnt + 1)`),
returning all `3 * M + maxC + 4` cells completely zeroed (`Assn.free`). -/
def colorCountClearSpec : Spec (ℕ × ℕ × (ℕ → ℕ)) where
  pre := fun (M, maxC, cnt) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * colorCount a M maxC cnt
  post := fun (M, maxC, _) args v => ⨆ (a : ℕ),
    ⌜args = [a] ∧ v = 0⌝ * Assn.free a (3 * M + maxC + 4)

private theorem set_zero_prefix (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (List.replicate i 0 ++ xs.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ xs.drop (i + 1) := by
  refine List.ext_getElem (by simp; wr_omega) fun j hj₁ hj₂ => ?_
  rw [List.getElem_set]
  simp only [List.getElem_append, List.length_replicate, List.getElem_replicate, List.getElem_drop]
  split_ifs <;> try omega
  congr 1; omega

private theorem ge_zero_after_mx {M maxC : ℕ} {cnt : ℕ → ℕ} {cntL ord pos ge : List ℕ}
    (hI : ColorCountInv M maxC cnt cntL ord pos ge) :
    List.replicate (maxCount M cnt + 1) 0 ++ ge.drop (maxCount M cnt + 1) =
      List.replicate (maxC + 2) 0 := by
  have hmx : maxCount M cnt ≤ maxC := maxCount_le_of_forall hI.cnt_le
  refine List.ext_getElem (by simp [hI.ge_len]; wr_omega) fun v hv₁ hv₂ => ?_
  simp only [List.getElem_append, List.length_replicate, List.getElem_replicate, List.getElem_drop]
  split_ifs with hv
  · rfl
  · have hv_le : maxCount M cnt + 1 + (v - (maxCount M cnt + 1)) ≤ maxC + 1 := by
      simp only [List.length_replicate] at hv₂; wr_omega
    have hge := hI.ge_eq _ hv_le
    rw [List.getD_eq_getElem _ _ (by rw [hI.ge_len]; wr_omega)] at hge
    rw [hge]
    exact countGE_eq_zero_of_gt fun c hc => by
      have := le_maxCount (cnt := cnt) hc; wr_omega

theorem colorCountClear_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountClear) :
    MeetsPriv w p f (colorCountClearSpec.withCost fun x _ =>
      60 * x.1 + 30 * maxCount x.1 x.2.2 + 115) := by
  intro isPriv
  sep_enter ⟨M, maxC, cnt⟩
  sep_words
  sep_apply colorCount_eq a M maxC cnt
  have hcl := h.cntL_len
  have hol := h.ord_len
  have hpl := h.pos_len
  have hgl := h.ge_len
  have hmx_le : maxCount M cnt ≤ maxC := maxCount_le_of_forall h.cnt_le
  -- Run `M := mem[a]; mx := 0; if 0 < M { ... }`
  sep_step; sep_step; sep_step
  · have hlast_eq : ord[M - 1]'(by wr_omega) = ord.getD (M - 1) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hlast_lt : ord[M - 1]'(by wr_omega) < M := by rw [hlast_eq]; exact h.ord_lt _ (by wr_omega)
    have hmx_eq : cntL[ord[M - 1]'(by wr_omega)]'(by wr_omega) = maxCount M cnt := by
      have hc1 := h.cntL_eq _ hlast_lt
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hc1
      rw [hc1, hlast_eq, h.cnt_last_eq_maxCount hcond]
    sep_step; sep_step; sep_step
    subst hlastC
    rw [hmx_eq]
    sep_for fun i => ⟨[a, M, maxCount M cnt, ord[M - 1]'(by wr_omega), i, 0], (),
      i ≤ M, 45 * (M - i) + 30 * maxCount M cnt + 60,
      [a ↦ M, a + 1 ↦ maxC,
        Assn.list (a + 2) (List.replicate i 0 ++ cntL.drop i),
        Assn.list (a + 2 + M) (List.replicate i 0 ++ ord.drop i),
        Assn.list (a + 2 + 2 * M) (List.replicate i 0 ++ pos.drop i),
        Assn.list (a + 2 + 3 * M) ge]⟩
    · sep_run
      · exact set_zero_prefix cntL (by wr_omega)
      · exact set_zero_prefix ord (by wr_omega)
      · exact set_zero_prefix pos (by wr_omega)
    · have hc0 : List.replicate M 0 ++ cntL.drop M = List.replicate M 0 := by simp [hcl]
      have ho0 : List.replicate M 0 ++ ord.drop M = List.replicate M 0 := by simp [hol]
      have hp0 : List.replicate M 0 ++ pos.drop M = List.replicate M 0 := by simp [hpl]
      rw [hc0, ho0, hp0]
      sep_for fun v => ⟨[a, M, maxCount M cnt, ord[M - 1]'(by wr_omega), M, v], (),
        v ≤ maxCount M cnt + 1, 16 * (maxCount M cnt + 1 - v) + 20,
        [a ↦ M, a + 1 ↦ maxC,
          Assn.list (a + 2) (List.replicate M 0),
          Assn.list (a + 2 + M) (List.replicate M 0),
          Assn.list (a + 2 + 2 * M) (List.replicate M 0),
          Assn.list (a + 2 + 3 * M) (List.replicate v 0 ++ ge.drop v)]⟩
      · sep_run
        exact set_zero_prefix ge (by wr_omega)
      · sep_run
        rw [ge_zero_after_mx h]
        sep_apply free_of_colorCount_zero a M maxC
        sep_entail
  · have hM0 : M = 0 := by wr_omega
    have hmx0 : maxCount M cnt = 0 := by subst hM0; rfl
    sep_step
    sep_for fun i => ⟨[a, M, 0, 0, i, 0], (),
      i ≤ M, 45 * (M - i) + 30 * maxCount M cnt + 60,
      [a ↦ M, a + 1 ↦ maxC,
        Assn.list (a + 2) (List.replicate i 0 ++ cntL.drop i),
        Assn.list (a + 2 + M) (List.replicate i 0 ++ ord.drop i),
        Assn.list (a + 2 + 2 * M) (List.replicate i 0 ++ pos.drop i),
        Assn.list (a + 2 + 3 * M) ge]⟩
    · wr_omega
    · have hc0 : List.replicate M 0 ++ cntL.drop M = List.replicate M 0 := by simp [hcl]
      have ho0 : List.replicate M 0 ++ ord.drop M = List.replicate M 0 := by simp [hol]
      have hp0 : List.replicate M 0 ++ pos.drop M = List.replicate M 0 := by simp [hpl]
      rw [hc0, ho0, hp0]
      sep_for fun v => ⟨[a, M, 0, 0, M, v], (),
        v ≤ 1, 16 * (1 - v) + 20,
        [a ↦ M, a + 1 ↦ maxC,
          Assn.list (a + 2) (List.replicate M 0),
          Assn.list (a + 2 + M) (List.replicate M 0),
          Assn.list (a + 2 + 2 * M) (List.replicate M 0),
          Assn.list (a + 2 + 3 * M) (List.replicate v 0 ++ ge.drop v)]⟩
      · sep_run
        exact set_zero_prefix ge (by wr_omega)
      · sep_run
        have hge0 := ge_zero_after_mx h
        rw [hmx0] at hge0
        rw [hge0]
        sep_apply free_of_colorCount_zero a M maxC
        sep_entail

theorem colorCountClear_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorCountClear) :
    Meets w p f (colorCountClearSpec.withCost fun x _ =>
      60 * x.1 + 30 * maxCount x.1 x.2.2 + 115) :=
  (colorCountClear_meetsPriv hp).meets

/-! ### Costs up to a constant -/

variable {w : ℕ} {p : Program} {f : ℕ}

theorem colorCountGet_meetsPrivO (hp : p.procs[f]? = some colorCountGet) :
    MeetsPrivO w p f colorCountGetSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (colorCountGet_meetsPriv hp) ⟨14, fun _ => by simp⟩

theorem colorCountGet_meetsO (hp : p.procs[f]? = some colorCountGet) :
    MeetsO w p f colorCountGetSpec fun _ _ => 1 :=
  (colorCountGet_meetsPrivO hp).meetsO

theorem colorCountMin_meetsPrivO (hp : p.procs[f]? = some colorCountMin) :
    MeetsPrivO w p f colorCountMinSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (colorCountMin_meetsPriv hp) ⟨20, fun _ => by simp⟩

theorem colorCountMin_meetsO (hp : p.procs[f]? = some colorCountMin) :
    MeetsO w p f colorCountMinSpec fun _ _ => 1 :=
  (colorCountMin_meetsPrivO hp).meetsO

theorem colorCountLeast_meetsPrivO (hp : p.procs[f]? = some colorCountLeast) :
    MeetsPrivO w p f colorCountLeastSpec fun x _ => x.2.2.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (colorCountLeast_meetsPriv hp) (by wram_dominated)

theorem colorCountLeast_meetsO (hp : p.procs[f]? = some colorCountLeast) :
    MeetsO w p f colorCountLeastSpec fun x _ => x.2.2.2.length + 1 :=
  (colorCountLeast_meetsPrivO hp).meetsO

theorem colorCountInc_meetsPrivO (hp : p.procs[f]? = some colorCountInc) :
    MeetsPrivO w p f colorCountIncSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (colorCountInc_meetsPriv hp) ⟨140, fun _ => by simp⟩

theorem colorCountInc_meetsO (hp : p.procs[f]? = some colorCountInc) :
    MeetsO w p f colorCountIncSpec fun _ _ => 1 :=
  (colorCountInc_meetsPrivO hp).meetsO

theorem colorCountDec_meetsPrivO (hp : p.procs[f]? = some colorCountDec) :
    MeetsPrivO w p f colorCountDecSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (colorCountDec_meetsPriv hp) ⟨140, fun _ => by simp⟩

theorem colorCountDec_meetsO (hp : p.procs[f]? = some colorCountDec) :
    MeetsO w p f colorCountDecSpec fun _ _ => 1 :=
  (colorCountDec_meetsPrivO hp).meetsO

theorem colorCountInitZero_meetsPrivO (hp : p.procs[f]? = some colorCountInitZero) :
    MeetsPrivO w p f colorCountInitZeroSpec fun x _ => x.1 + 1 :=
  MeetsPrivO.of_meetsPriv (colorCountInitZero_meetsPriv hp) (by wram_dominated)

theorem colorCountInitZero_meetsO (hp : p.procs[f]? = some colorCountInitZero) :
    MeetsO w p f colorCountInitZeroSpec fun x _ => x.1 + 1 :=
  (colorCountInitZero_meetsPrivO hp).meetsO

theorem colorCountClear_meetsPrivO (hp : p.procs[f]? = some colorCountClear) :
    MeetsPrivO w p f colorCountClearSpec fun x _ => x.1 + totalCount x.1 x.2.2 + 1 := by
  refine MeetsPrivO.of_meetsPriv (colorCountClear_meetsPriv hp) ⟨115, fun x => ?_⟩
  have hle := maxCount_le_totalCount x.1.1 x.1.2.2
  dsimp only; wr_omega

theorem colorCountClear_meetsO (hp : p.procs[f]? = some colorCountClear) :
    MeetsO w p f colorCountClearSpec fun x _ => x.1 + totalCount x.1 x.2.2 + 1 :=
  (colorCountClear_meetsPrivO hp).meetsO

end Vizing
