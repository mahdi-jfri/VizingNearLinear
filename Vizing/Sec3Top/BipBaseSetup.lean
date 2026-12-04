module

public import Vizing.Sec3Top.BipBasePopulate
public import WordRAM.Std.Array
import Mathlib.Tactic.Ring

/-!
# Combine-step setup and teardown on `bipBase` (`BipBaseSetup`)

Composes the deterministic helpers of `CombineHelpers` and `BipBasePopulate` into three
small procedures (3–4 calls each) that implement the combine/uncolor setup and teardown around
the Lemma 3.2 matching-extension loops in Theorem 3.1:

* `bipPrepTwoLeastProg` and `bipPrepTwoLeastProg_meets`: shifts `sub[m1 .. m' - 1]` colors by
  `d1`, counts color frequencies `1 .. dH + 2`, and finds the two least common colors `a < b`
  (writing them to `work + 2..3` and zeroing the frequency table `cnt`), proving
  `colorCount a ≤ m' / dH` and `colorCount b ≤ m' / dH` via `colorCount_le_div_of_isTwoLeastCommon`.
* `bipPrepBaseProg` and `bipPrepBaseProg_meets`: runs `bipPrepTwoLeastProg`, extracts local
  endpoints into `locU, locV`, initializes `bipBase` at `baseH`, and populates `bipBase` with
  `dropTwoColoring a b χ_loc` while collecting the two uncolored matchings `U₁, U₂` into
  `u1Buf, u2Buf` and storing `(u1Len, u2Len)` at `work[0..1]`.
* `bipTeardownProg` and `bipTeardownProg_meets`: zeroes `work[0..1]`, writes the full `dH`-coloring
  from `bipBase` back to global `col` (yielding a full `dH`-coloring of `subEdgeGraph`), clears
  `bipBase`, zeroes `locU, locV` via `fill`, and reassembles `Assn.free work ...`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3Top

open EdgeGraph Bipartite Sec3 WordRAM.Std

/-! ### Helper lemmas connecting `countColorsPrefix` and `localEdgeGraph.colorCount` -/

private theorem list_filter_length_eq_fin_card (l : List ℕ) (P : ℕ → Bool) :
    (l.filter P).length = (Finset.univ.filter fun i : Fin l.length => P l[i.1]).card := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.filter_cons, Finset.card_filter]
    change _ = ∑ i : Fin (tl.length + 1), if P (a :: tl)[i.1] = true then 1 else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      ← Finset.card_filter]
    by_cases h : P a = true
    · simp only [h, ↓reduceIte, List.length_cons]; rw [ih, Nat.add_comm]
    · simp [h, ih]

theorem countColorsPrefix_getD_eq_colorCount {n K : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {sub col : List ℕ} {hsub : ∀ e ∈ sub, e < es.length}
    {γ : ℕ} (hγ1 : 1 ≤ γ) (hγK : γ ≤ K) :
    (countColorsPrefix sub col K sub.length).getD γ 0 =
      (localEdgeGraph es hloop sub hsub).colorCount (localColOfGlobal col sub) γ := by
  have hlt : γ < K + 1 := by omega
  rw [List.getD_eq_getElem _ 0 (by simp [hlt]),
      countColorsPrefix_getElem sub col K sub.length γ hlt, List.take_length]
  unfold EdgeGraph.colorCount EdgeGraph.colorClass
  have hfilter_eq : (Finset.univ.filter fun i : Fin sub.length =>
        localColOfGlobal col sub i = some γ) =
      Finset.univ.filter fun i : Fin sub.length => decide (col.getD (sub[i.1]'i.2) 0 = γ) = true := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, localColOfGlobal_eq_some_iff,
      decide_eq_true_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  simp only [localEdgeGraph]
  rw [hfilter_eq]
  exact list_filter_length_eq_fin_card sub (fun e => decide (col.getD e 0 = γ))

private theorem free_split2 (a k₁ k₂ : ℕ) :
    Assn.free a (k₁ + k₂) = Assn.free a k₁ * Assn.free (a + k₁) k₂ := Assn.free_add' a k₁ k₂

private theorem pt_congr {a b v : ℕ} (h : a = b) : (a ↦ v) = (b ↦ v) := h ▸ rfl
private theorem free_congr {a b n : ℕ} (h : a = b) : Assn.free a n = Assn.free b n := h ▸ rfl

theorem free_split_work_prep {n m' dH work : ℕ} (hdH : dH ≤ n) :
    Assn.free work ((n + 7) + 4 * m' + bipBaseSpace n m' dH) =
      (work ↦ 0) * (work + 1 ↦ 0) *
      (work + 2 ↦ 0) * (work + 3 ↦ 0) *
      Assn.free (work + 4) (dH + 3) *
      Assn.free (work + 4 + (dH + 3)) (n - dH) *
      Assn.free (work + n + 7) m' *
      Assn.free (work + n + 7 + m') m' *
      Assn.free (work + n + 7 + 2 * m') m' *
      Assn.free (work + n + 7 + 3 * m') m' *
      Assn.free (work + n + 7 + 4 * m') (bipBaseSpace n m' dH) := by
  have h0 : (n + 7) + 4 * m' + bipBaseSpace n m' dH =
      1 + (1 + (1 + (1 + ((dH + 3) + ((n - dH) + (m' + (m' + (m' + (m' + bipBaseSpace n m' dH))))))))) := by
    omega
  rw [h0]
  repeat rw [free_split2]
  simp only [Assn.free_succ, Assn.free_zero, mul_one, mul_assoc]
  rw [pt_congr (show work + 1 + 1 = work + 2 by omega),
      pt_congr (show work + 1 + 1 + 1 = work + 3 by omega),
      free_congr (show work + 1 + 1 + 1 + 1 = work + 4 by omega),
      free_congr (show work + 1 + 1 + 1 + 1 + (dH + 3) = work + 4 + (dH + 3) by omega),
      free_congr (show work + 1 + 1 + 1 + 1 + (dH + 3) + (n - dH) = work + n + 7 by omega),
      free_congr (show work + 1 + 1 + 1 + 1 + (dH + 3) + (n - dH) + m' = work + n + 7 + m' by omega),
      free_congr (show work + 1 + 1 + 1 + 1 + (dH + 3) + (n - dH) + m' + m' = work + n + 7 + 2 * m' by omega),
      free_congr (show work + 1 + 1 + 1 + 1 + (dH + 3) + (n - dH) + m' + m' + m' = work + n + 7 + 3 * m' by omega),
      free_congr (show work + 1 + 1 + 1 + 1 + (dH + 3) + (n - dH) + m' + m' + m' + m' = work + n + 7 + 4 * m' by omega)]

theorem free_reassemble_work_mid {n dH work : ℕ} (hdH : dH ≤ n) :
    (work + 2 ↦ 0) * (work + 3 ↦ 0) *
      Assn.free (work + 4) (dH + 3) * Assn.free (work + 4 + (dH + 3)) (n - dH) =
    Assn.free (work + 2) (n + 5) := by
  symm
  have h0 : n + 5 = 1 + (1 + ((dH + 3) + (n - dH))) := by omega
  rw [h0]
  repeat rw [free_split2]
  simp only [Assn.free_succ, Assn.free_zero, mul_one, mul_assoc]

theorem free_reassemble_work_full {n m' dH work : ℕ} :
    (work ↦ 0) * (work + 1 ↦ 0) * Assn.free (work + 2) (n + 5) *
      Assn.free (work + n + 7) (2 * m') *
      Assn.free (work + n + 7 + 2 * m') m' *
      Assn.free (work + n + 7 + 3 * m') m' *
      Assn.free (work + n + 7 + 4 * m') (bipBaseSpace n m' dH) =
    Assn.free work ((n + 7) + 4 * m' + bipBaseSpace n m' dH) := by
  symm
  have h0 : (n + 7) + 4 * m' + bipBaseSpace n m' dH =
      1 + (1 + ((n + 5) + (2 * m' + (m' + (m' + bipBaseSpace n m' dH))))) := by omega
  rw [h0]
  repeat rw [free_split2]
  simp only [Assn.free_succ, Assn.free_zero, mul_one, mul_assoc]
  rw [free_congr (show work + 1 + 1 = work + 2 by omega),
      free_congr (show work + 1 + 1 + (n + 5) = work + n + 7 by omega),
      free_congr (show work + 1 + 1 + (n + 5) + 2 * m' = work + n + 7 + 2 * m' by omega),
      free_congr (show work + 1 + 1 + (n + 5) + 2 * m' + m' = work + n + 7 + 3 * m' by omega),
      free_congr (show work + 1 + 1 + (n + 5) + 2 * m' + m' + m' = work + n + 7 + 4 * m' by omega)]

/-! ### 1. Shift `sub₂`, count colors, and find two least common colors (`bipPrepTwoLeastProg`) -/

/-- Shift `sub[m1 .. m' - 1]` colors by `d1`, count frequencies of colors `1 .. dH + 2` in
`work + 4`, and write the two least common colors `a < b` to `work + 2..3` (zeroing `cnt`). -/
wram_def bipPrepTwoLeastProg (fShift fCount fFind2 : ℕ) (sub, m1, m', d1, dH, col, work) {
  s2 := sub + m1
  m2 := m' - m1
  r := fShift(s2, m2, d1, col)
  cnt := work + 4
  out2 := work + 2
  r := fCount(sub, m', col, cnt)
  K := dH + 2
  r := fFind2(K, cnt, out2)
  return 0
}

def bipPrepTwoLeastSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun ⟨_, es, sub, m1, d1, dH, col⟩ args => ⨆ (subP : ℕ) (colP : ℕ) (work : ℕ),
    ⌜args = [subP, m1, sub.length, d1, dH, colP, work] ∧
      ∃ (hloop : IsLoopless es) (_hsub : ∀ e ∈ sub, e < es.length),
        sub.Nodup ∧ m1 ≤ sub.length ∧ col.length = es.length ∧
        2 ≤ dH ∧ 2 * d1 ≤ dH + 2 ∧
        (subEdgeGraph es hloop (sub.take m1)).IsFullColoring d1 (colOfList es.length col) ∧
        (subEdgeGraph es hloop (sub.drop m1)).IsFullColoring d1 (colOfList es.length col) ∧
        subP + sub.length < 2 ^ w ∧ sub.length + 1 < 2 ^ w ∧ dH + 4 < 2 ^ w⌝ *
    Assn.list subP sub * Assn.list colP col *
    (work + 2 ↦ 0) * (work + 3 ↦ 0) * Assn.free (work + 4) (dH + 3)
  post := fun ⟨_, es, sub, _, _, dH, col⟩ args r => ⨆ (subP : ℕ) (colP : ℕ) (work : ℕ)
      (col1 : List ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [subP, args.getD 1 0, sub.length, args.getD 3 0, dH, colP, work] ∧ r = 0 ∧
      AgreeOutsideSub sub col col1 ∧
      1 ≤ a ∧ a < b ∧ b ≤ dH + 2 ∧
      ∀ (hloop : IsLoopless es) (hsub : ∀ e ∈ sub, e < es.length),
        (localEdgeGraph es hloop sub hsub).IsFullColoring (dH + 2) (localColOfGlobal col1 sub) ∧
        (localEdgeGraph es hloop sub hsub).colorCount (localColOfGlobal col1 sub) a ≤
          sub.length / dH ∧
        (localEdgeGraph es hloop sub hsub).colorCount (localColOfGlobal col1 sub) b ≤
          sub.length / dH⌝ *
    Assn.list subP sub * Assn.list colP col1 *
    (work + 2 ↦ a) * (work + 3 ↦ b) * Assn.free (work + 4) (dH + 3)

def bipPrepTwoLeastCost (m' dH : ℕ) : ℕ := 95 * m' + 95 * dH + 450

theorem bipPrepTwoLeastProg_meets {w : ℕ} {p : Program} {f fShift fCount fFind2 : ℕ}
    (hp : p.procs[f]? = some (bipPrepTwoLeastProg fShift fCount fFind2))
    (hShift : Meets w p fShift ((bipShiftSub2Spec w).withCost fun x _ => bipShiftSub2Cost x.1.length))
    (hCount : Meets w p fCount ((bipCountColorsSpec w).withCost fun x _ => bipCountColorsCost x.1.length))
    (hFind2 : Meets w p fFind2 ((bipFindTwoLeastSpec w).withCost fun x _ => bipFindTwoLeastCost x.1)) :
    Meets w p f ((bipPrepTwoLeastSpec w).withCost fun x _ =>
      bipPrepTwoLeastCost x.2.2.1.length x.2.2.2.2.2.1) := by
  sep_enter ⟨n, es, sub, m1, d1, dH, col⟩ with hpre
  obtain ⟨hloop, hsub, hnd, hm1, hcolL, hdH2, hd12, hfull1, hfull2, hspw, hmw, hdw⟩ := hpre
  have hcost : bipPrepTwoLeastCost sub.length dH = 95 * sub.length + 95 * dH + 450 := rfl
  have hscost : ∀ k, bipShiftSub2Cost k = 40 * k + 20 := fun _ => rfl
  have hccost : bipCountColorsCost sub.length = 45 * sub.length + 20 := rfl
  have hfcost : bipFindTwoLeastCost (dH + 2) = 95 * (dH + 2) + 170 := rfl
  sep_words
  set sub1 := sub.take m1
  set sub2 := sub.drop m1
  have hsub_app : sub = sub1 ++ sub2 := (List.take_append_drop m1 sub).symm
  have hlen1 : sub1.length = m1 := List.length_take_of_le hm1
  have hlen2 : sub2.length = sub.length - m1 := List.length_drop
  have hnd2 : sub2.Nodup := (List.nodup_append.mp (hsub_app ▸ hnd)).2.1
  have hsub2_bounds : ∀ e ∈ sub2, e < col.length ∧ col.getD e 0 + d1 < 2 ^ w := by
    intro e he
    have he_sub : e ∈ sub := hsub_app ▸ List.mem_append_right _ he
    have he_lt : e < es.length := hsub e he_sub
    refine ⟨by omega, ?_⟩
    have he_mem : (⟨e, he_lt⟩ : Fin es.length) ∈ (subEdgeGraph es hloop sub2).edges :=
      (mem_subFinset_iff es sub2 ⟨e, he_lt⟩).mpr he
    have hne := hfull2.2 ⟨e, he_lt⟩ he_mem
    have hnz : col.getD e 0 ≠ 0 := by
      intro h0; apply hne; unfold colOfList; simp only [h0, ↓reduceIte]
    have hsome : colOfList es.length col ⟨e, he_lt⟩ = some (col.getD e 0) := by
      unfold colOfList; simp only [hnz, ↓reduceIte]
    have hle := (hfull2.1.1 ⟨e, he_lt⟩ he_mem _ hsome).2
    omega
  have hs2_lt : subP + m1 < 2 ^ w := by omega
  have hsplit_sub : Assn.list subP sub = Assn.list subP sub1 * Assn.list (subP + m1) sub2 := by
    conv_lhs => rw [hsub_app]
    rw [Assn.list_append, hlen1]
  sep_apply hsplit_sub
  sep_step; sep_step
  sep_step from ⟨sub2, d1, col⟩
  have hcol1L : col'.length = col.length := by assumption
  have hshift : ∀ e < col.length, col'.getD e 0 =
      if e ∈ sub2 then col.getD e 0 + d1 else col.getD e 0 := by assumption
  have hjoin_sub : Assn.list subP sub1 * Assn.list (subP + m1) sub2 = Assn.list subP sub :=
    hsplit_sub.symm
  sep_apply hjoin_sub
  have hagree : AgreeOutsideSub sub col col' := by
    refine ⟨hcol1L.symm, fun e he hnot => ?_⟩
    have hnot2 : e ∉ sub2 := fun h => hnot (hsub_app ▸ List.mem_append_right _ h)
    have := hshift e he
    simpa [hnot2] using this.symm
  have hperm : (sub1 ++ sub2).Perm sub := by rw [← hsub_app]
  have hfull_loc_2d1 :
      (localEdgeGraph es hloop sub hsub).IsFullColoring (2 * d1) (localColOfGlobal col' sub) :=
    shiftSub2_isFullColoring hnd hsub hperm hcolL (by omega) hfull1 hfull2
      (fun e he => hshift e (by omega))
  have hfull_loc :
      (localEdgeGraph es hloop sub hsub).IsFullColoring (dH + 2) (localColOfGlobal col' sub) :=
    IsFullColoring.mono hfull_loc_2d1 hd12
  have hcol1_le : ∀ e ∈ sub, e < col'.length ∧ col'.getD e 0 ≤ dH + 2 := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have he_lt : sub[j]'hj < es.length := hsub _ (List.getElem_mem hj)
    refine ⟨by omega, ?_⟩
    have hne := hfull_loc.2 ⟨j, hj⟩ (by simp [localEdgeGraph])
    have hnz : col'.getD (sub[j]'hj) 0 ≠ 0 := fun h0 =>
      hne (localColOfGlobal_eq_none_iff.mpr h0)
    have hsome : localColOfGlobal col' sub ⟨j, hj⟩ = some (col'.getD (sub[j]'hj) 0) :=
      localColOfGlobal_eq_some_iff.mpr ⟨rfl, hnz⟩
    exact (hfull_loc.1.1 ⟨j, hj⟩ (by simp [localEdgeGraph]) _ hsome).2
  have hcnt0 : Assn.free (work + 4) (dH + 3) =
      Assn.list (work + 4) (List.replicate (dH + 2 + 1) 0) := rfl
  sep_apply hcnt0
  sep_words
  have hw4_lt : work + 4 < 2 ^ w := by
    have hne : List.replicate (dH + 2 + 1) 0 ≠ [] := by simp
    have hle : work + 4 + (List.replicate (dH + 2 + 1) 0).length ≤ 2 ^ w :=
      (by assumption : List.replicate (dH + 2 + 1) 0 ≠ [] → _) hne
    simp at hle; omega
  sep_step; sep_step
  sep_step from ⟨sub, col', dH + 2⟩
  sep_step
  sep_step from ⟨dH + 2, countColorsPrefix sub col' (dH + 2) sub.length⟩
  have hleast : ∀ γ, 1 ≤ γ → γ ≤ dH + 2 → γ ≠ a → γ ≠ b →
      (countColorsPrefix sub col' (dH + 2) sub.length).getD a 0 ≤
        (countColorsPrefix sub col' (dH + 2) sub.length).getD γ 0 ∧
      (countColorsPrefix sub col' (dH + 2) sub.length).getD b 0 ≤
        (countColorsPrefix sub col' (dH + 2) sub.length).getD γ 0 := by assumption
  have hcnt_free : Assn.list (work + 4) (List.replicate (dH + 2 + 1) 0) =
      Assn.free (work + 4) (dH + 3) := rfl
  sep_apply hcnt_free
  sep_run
  · have := hscost sub2.length; omega
  · intro hloop' hsub'
    have hG_eq : localEdgeGraph es hloop' sub hsub' = localEdgeGraph es hloop sub hsub := rfl
    rw [hG_eq]
    refine ⟨hfull_loc, ?_⟩
    have hlc : (localEdgeGraph es hloop sub hsub).IsTwoLeastCommon (dH + 2)
        (localColOfGlobal col' sub) a b := by
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, fun γ hγ hne1 hne2 => ?_⟩
      obtain ⟨hγ1, hγ2⟩ := Finset.mem_Icc.mp hγ
      have hba := hleast γ hγ1 hγ2 hne1 hne2
      rw [countColorsPrefix_getD_eq_colorCount (hloop := hloop) (hsub := hsub) (γ := a) (by omega) (by omega),
          countColorsPrefix_getD_eq_colorCount (hloop := hloop) (hsub := hsub) (γ := b) (by omega) (by omega),
          countColorsPrefix_getD_eq_colorCount (hloop := hloop) (hsub := hsub) (γ := γ) hγ1 hγ2] at hba
      exact hba
    have hdiv := colorCount_le_div_of_isTwoLeastCommon (by omega) hlc
    have hcard : (localEdgeGraph es hloop sub hsub).edges.card = sub.length := by
      simp [localEdgeGraph]
    rw [hcard] at hdiv
    exact hdiv

/-! ### 2. Full combine setup on `work` (`bipPrepBaseProg`) -/

/-- Full setup before the Lemma 3.2 matching-extension loops:
1. shifts `sub₂`, counts colors, finds the two least common colors `a < b` via `fTwoLeast`,
2. reads and zeroes `out2`,
3. extracts local endpoints into `locU, locV` via `fExtract`,
4. initializes `bipBase` at `baseH` via `fInitStruct`,
5. populates `bipBase` with `dropTwoColoring a b χ_loc` and extracts `U₁, U₂` via `fPop`. -/
wram_def bipPrepBaseProg (fTwoLeast fExtract fInitStruct fPop : ℕ)
    (edges, n, sub, m1, m', d1, dH, col, deg, work) {
  r := fTwoLeast(sub, m1, m', d1, dH, col, work)
  a := mem[work + 2]
  b := mem[work + 3]
  mem[work + 2] := 0
  mem[work + 3] := 0
  locU := work + n + 7
  locV := locU + m'
  u1Buf := locU + 2 * m'
  u2Buf := locU + 3 * m'
  baseH := locU + 4 * m'
  r := fExtract(edges, sub, m', locU, locV)
  r := fInitStruct(baseH, n, m', dH, locU, locV, deg)
  r := fPop(baseH, sub, m', col, a, b, u1Buf, u2Buf, work)
  return 0
}

def bipPrepBaseSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun ⟨n, es, sub, m1, d1, dH, col⟩ args =>
    ⨆ (eP : ℕ) (subP : ℕ) (colP : ℕ) (degP : ℕ) (work : ℕ),
      ⌜args = [eP, n, subP, m1, sub.length, d1, dH, colP, degP, work] ∧
        ∃ (hloop : IsLoopless es) (hsub : ∀ e ∈ sub, e < es.length),
          sub.Nodup ∧ m1 ≤ sub.length ∧ col.length = es.length ∧
          2 ≤ dH ∧ dH ≤ n ∧ 2 * d1 ≤ dH + 2 ∧
          (localEdgeGraph es hloop sub hsub).maxDeg ≤ dH ∧
          (subEdgeGraph es hloop (sub.take m1)).IsFullColoring d1 (colOfList es.length col) ∧
          (subEdgeGraph es hloop (sub.drop m1)).IsFullColoring d1 (colOfList es.length col) ∧
          subP + sub.length < 2 ^ w ∧
          work + ((n + 7) + 4 * sub.length + bipBaseSpace n sub.length dH) < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list subP sub * Assn.list colP col *
      Assn.free degP n *
      Assn.free work ((n + 7) + 4 * sub.length + bipBaseSpace n sub.length dH)
  post := fun ⟨n, es, sub, m1, d1, dH, col⟩ args r =>
    ⨆ (eP : ℕ) (subP : ℕ) (colP : ℕ) (degP : ℕ) (work : ℕ)
      (col1 : List ℕ) (χ₀ : Fin sub.length → Option ℕ) (u1L : List ℕ) (u2L : List ℕ)
      (hloop : IsLoopless es) (hsub : ∀ e ∈ sub, e < es.length),
      let locU := work + n + 7
      let locV := locU + sub.length
      let u1Buf := locU + 2 * sub.length
      let u2Buf := locU + 3 * sub.length
      let baseH := locU + 4 * sub.length
      let cfg := BipBaseCfg.sequential baseH n sub.length dH locU locV
      ⌜args = [eP, n, subP, m1, sub.length, d1, dH, colP, degP, work] ∧ r = 0 ∧
        AgreeOutsideSub sub col col1 ∧
        u1L.length ≤ sub.length / dH ∧ u2L.length ≤ sub.length / dH ∧
        u1L.length ≤ sub.length ∧ u2L.length ≤ sub.length ∧
        u1L.Nodup ∧ u2L.Nodup ∧
        (∀ x ∈ u1L, x < sub.length) ∧ (∀ x ∈ u2L, x < sub.length) ∧
        (localEdgeGraph es hloop sub hsub).IsMatching (edgeFinsetOfList sub.length u1L) ∧
        (localEdgeGraph es hloop sub hsub).IsMatching (edgeFinsetOfList sub.length u2L) ∧
        ∀ e : Fin sub.length, χ₀ e = none ↔
          e ∈ edgeFinsetOfList sub.length u1L ∨ e ∈ edgeFinsetOfList sub.length u2L⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list subP sub * Assn.list colP col1 *
      Assn.free degP n *
      (work ↦ u1L.length) * (work + 1 ↦ u2L.length) *
      Assn.free (work + 2) (n + 5) *
      Assn.list u1Buf (u1L ++ List.replicate (sub.length - u1L.length) 0) *
      Assn.list u2Buf (u2L ++ List.replicate (sub.length - u2L.length) 0) *
      bipBase baseH cfg (localEdgeGraph es hloop sub hsub) χ₀

def bipPrepBaseCost (m' dH : ℕ) : ℕ := 2100 * (m' + dH + 1)

theorem bipPrepBaseProg_meets {w : ℕ} {p : Program}
    {f fTwoLeast fExtract fInitStruct fPop : ℕ}
    (hp : p.procs[f]? = some (bipPrepBaseProg fTwoLeast fExtract fInitStruct fPop))
    (hTL : Meets w p fTwoLeast ((bipPrepTwoLeastSpec w).withCost fun x _ =>
      bipPrepTwoLeastCost x.2.2.1.length x.2.2.2.2.2.1))
    (hExt : Meets w p fExtract ((bipExtractEndsSpec w).withCost fun x _ =>
      bipExtractEndsCost x.2.2.length))
    (hInit : Meets w p fInitStruct ((bipInitBaseStructSpec w).withCost fun x _ =>
      bipInitBaseStructCost x.2.1 x.2.2.1))
    (hPop : Meets w p fPop ((bipPopulateBaseSpec w).withCost fun x _ =>
      bipPopulateBaseCost x.2.1.length)) :
    Meets w p f ((bipPrepBaseSpec w).withCost fun x _ =>
      bipPrepBaseCost x.2.2.1.length x.2.2.2.2.2.1) := by
  sep_enter ⟨n, es, sub, m1, d1, dH, col⟩ with hpre
  obtain ⟨hloop, hsub, hnd, hm1, hcolL, hdH2, hdHn, hd12, hmax, hfull1, hfull2, hspw, hspace⟩ := hpre
  have hcost : bipPrepBaseCost sub.length dH = 2100 * (sub.length + dH + 1) := rfl
  have hsp : bipBaseSpace n sub.length dH = n * dH + n + 4 * dH + 14 * sub.length + 22 := rfl
  have htlcost : bipPrepTwoLeastCost sub.length dH = 95 * sub.length + 95 * dH + 450 := rfl
  have hecost : bipExtractEndsCost sub.length = 55 * sub.length + 20 := rfl
  have hicost : bipInitBaseStructCost sub.length dH = 900 * (sub.length + dH + 1) + 250 := rfl
  have hpcost : bipPopulateBaseCost sub.length = 750 * sub.length + 80 := rfl
  sep_words
  sep_apply free_split_work_prep (m' := sub.length) (work := work) hdHn
  sep_step from ⟨n, es, sub, m1, d1, dH, col⟩
  · have hagree : AgreeOutsideSub sub col col1 := by assumption
    have ha : 1 ≤ a := by assumption
    have hab : a < b := by assumption
    have hb : b ≤ dH + 2 := by assumption
    have htl_post : ∀ (hloop : IsLoopless es) (hsub : ∀ e ∈ sub, e < es.length),
        (localEdgeGraph es hloop sub hsub).IsFullColoring (dH + 2) (localColOfGlobal col1 sub) ∧
        (localEdgeGraph es hloop sub hsub).colorCount (localColOfGlobal col1 sub) a ≤
          sub.length / dH ∧
        (localEdgeGraph es hloop sub hsub).colorCount (localColOfGlobal col1 sub) b ≤
          sub.length / dH := by assumption
    obtain ⟨hfull_loc, hcnt_a, hcnt_b⟩ := htl_post hloop hsub
    sep_step; sep_step; sep_step; sep_step
    sep_apply free_reassemble_work_mid (work := work) hdHn
    sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from ⟨n, es, sub⟩
    have hrep := bipGraphRep_localEdgeGraph es hloop sub hsub
    sep_step from ⟨n, sub.length, dH, localEdgeGraph es hloop sub hsub,
      localUList es sub, localVList es sub⟩
    · have hcol1_sub : ∀ e ∈ sub, e < col1.length := fun e he => by
        rw [← hagree.1, hcolL]; exact hsub e he
      sep_step from ⟨n, sub, localEdgeGraph es hloop sub hsub,
        baseH, dH, locU, locV, col1, a, b⟩
      · have hu1_nd : (popColorList sub col1 a sub.length).Nodup := by assumption
        have hu2_nd : (popColorList sub col1 b sub.length).Nodup := by assumption
        have hu1_lt : ∀ x ∈ popColorList sub col1 a sub.length, x < sub.length := by assumption
        have hu2_lt : ∀ x ∈ popColorList sub col1 b sub.length, x < sub.length := by assumption
        have hu1_eq : edgeFinsetOfList sub.length (popColorList sub col1 a sub.length) =
            (localEdgeGraph es hloop sub hsub).colorClass (localColOfGlobal col1 sub) a := by assumption
        have hu2_eq : edgeFinsetOfList sub.length (popColorList sub col1 b sub.length) =
            (localEdgeGraph es hloop sub hsub).colorClass (localColOfGlobal col1 sub) b := by assumption
        have hdrop := dropTwoColoring_spec hfull_loc ha hab hb
        have hu1_card : (popColorList sub col1 a sub.length).length ≤ sub.length / dH := by
          rw [← card_edgeFinsetOfList_of_nodup hu1_nd hu1_lt, hu1_eq]
          exact hcnt_a
        have hu2_card : (popColorList sub col1 b sub.length).length ≤ sub.length / dH := by
          rw [← card_edgeFinsetOfList_of_nodup hu2_nd hu2_lt, hu2_eq]
          exact hcnt_b
        sep_step
        rw [hbaseH, hu2Buf, hu1Buf, hlocV, hlocU]
        sep_exists eP, subP, colP, degP, work, col1,
          dropTwoColoring a b (localColOfGlobal col1 sub),
          popColorList sub col1 a sub.length, popColorList sub col1 b sub.length, hloop, hsub
        all_goals first
          | omega
          | (rw [hu1_eq]; exact hdrop.2.1)
          | (rw [hu2_eq]; exact hdrop.2.2.1)
          | (intro e; rw [hu1_eq, hu2_eq]; exact hdrop.2.2.2 e (by simp [localEdgeGraph]))
  · exact ⟨hloop, hsub, hnd, hm1, hcolL, hdH2, hd12, hfull1, hfull2, hspw, by omega, by omega⟩

/-! ### 3. Write back `bipBase`, clear `bipBase`, and zero workspace (`bipTeardownProg`) -/

/-- Zero `work[0..1]`, write the full `dH`-coloring from `bipBase` back to global `col`, clear
`bipBase`, and zero `locU, locV` via `fill`, returning the entire workspace slice zeroed. -/
wram_def bipTeardownProg (fWriteBack fBaseClear fFill : ℕ) (n, sub, m', dH, col, work) {
  mem[work] := 0
  mem[work + 1] := 0
  locU := work + n + 7
  baseH := locU + 4 * m'
  r := fWriteBack(baseH, sub, m', col)
  r := fBaseClear(baseH)
  lenUV := 2 * m'
  r := fFill(locU, lenUV, 0)
  return 0
}

/-- Specification of `bipTeardownProg`. -/
def bipTeardownSpec (w : ℕ) :
    Spec (Σ (n : ℕ) (sub : List ℕ),
      List (Fin n × Fin n) × ℕ × List ℕ × (Fin sub.length → Option ℕ) × ℕ × ℕ) where
  pre := fun ⟨n, sub, es, dH, col, χ, u1v, u2v⟩ args =>
    ⨆ (subP : ℕ) (colP : ℕ) (work : ℕ) (hloop : IsLoopless es) (hsub : ∀ e ∈ sub, e < es.length),
      let locU := work + n + 7
      let locV := locU + sub.length
      let u1Buf := locU + 2 * sub.length
      let u2Buf := locU + 3 * sub.length
      let baseH := locU + 4 * sub.length
      let cfg := BipBaseCfg.sequential baseH n sub.length dH locU locV
      ⌜args = [n, subP, sub.length, dH, colP, work] ∧
        sub.Nodup ∧ col.length = es.length ∧
        (localEdgeGraph es hloop sub hsub).IsFullColoring dH χ ∧
        work + ((n + 7) + 4 * sub.length + bipBaseSpace n sub.length dH) < 2 ^ w⌝ *
      Assn.list subP sub * Assn.list colP col *
      (work ↦ u1v) * (work + 1 ↦ u2v) *
      Assn.free (work + 2) (n + 5) *
      Assn.free u1Buf sub.length * Assn.free u2Buf sub.length *
      bipBase baseH cfg (localEdgeGraph es hloop sub hsub) χ
  post := fun ⟨n, sub, es, dH, col, _, _, _⟩ args r =>
    ⨆ (subP : ℕ) (colP : ℕ) (work : ℕ) (col' : List ℕ),
      ⌜args = [n, subP, sub.length, dH, colP, work] ∧ r = 0 ∧
        AgreeOutsideSub sub col col' ∧
        ∀ (hloop : IsLoopless es),
          (subEdgeGraph es hloop sub).IsFullColoring dH (colOfList es.length col')⌝ *
      Assn.list subP sub * Assn.list colP col' *
      Assn.free work ((n + 7) + 4 * sub.length + bipBaseSpace n sub.length dH)

def bipTeardownCost (m' dH : ℕ) : ℕ := 1400 * (m' + dH + 1)

theorem bipTeardownProg_meets {w : ℕ} {p : Program} {f fWriteBack fBaseClear fFill : ℕ}
    (hp : p.procs[f]? = some (bipTeardownProg fWriteBack fBaseClear fFill))
    (hWB : Meets w p fWriteBack ((bipWriteBackSpec w).withCost fun x _ =>
      bipWriteBackCost x.2.2.2.1.length))
    (hClr : Meets w p fBaseClear (bipBaseClearSpec.withCost fun x _ =>
      1200 * (x.1.m + x.1.Δ + 1)))
    (hFill : Meets w p fFill ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((bipTeardownSpec w).withCost fun x _ =>
      bipTeardownCost x.2.1.length x.2.2.2.1) := by
  sep_enter ⟨n, sub, es, dH, col, χ, u1v, u2v⟩ with hloop hsub hnd hcolL hfull hspace
  have hcost : bipTeardownCost sub.length dH = 1400 * (sub.length + dH + 1) := rfl
  have hsp : bipBaseSpace n sub.length dH = n * dH + n + 4 * dH + 14 * sub.length + 22 := rfl
  have hwbcost : bipWriteBackCost sub.length = 75 * sub.length + 30 := rfl
  sep_words
  set locU := work + n + 7
  set locV := locU + sub.length
  set baseH := locU + 4 * sub.length
  set cfg := BipBaseCfg.sequential baseH n sub.length dH locU locV
  have hcol_sub : ∀ e ∈ sub, e < col.length := fun e he => hcolL ▸ hsub e he
  sep_step; sep_step; sep_step; sep_step
  sep_step from ⟨cfg, localEdgeGraph es hloop sub hsub, χ, sub, col⟩
  sep_step from ⟨cfg, localEdgeGraph es hloop sub hsub, χ⟩
  have huL : uArr.length = sub.length := h_3.uArr_len
  have hvL : vArr.length = sub.length := h_3.vArr_len
  have hjoin_uv : Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr =
      Assn.list locU (uArr ++ vArr) := by
    rw [Assn.list_append, huL]; rfl
  have hjoin_base :
      Assn.free baseH 12 * Assn.free cfg.phiBase cfg.m * Assn.free cfg.incBase (cfg.n * cfg.Δ) *
      Assn.free cfg.ccBase (3 * cfg.Δ + cfg.m + 4) * Assn.free cfg.ccHeadBase (cfg.Δ + 1) *
      Assn.free cfg.ccPrevBase cfg.m * Assn.free cfg.ccNextBase cfg.m *
      Assn.free cfg.vsH 5 * Assn.free cfg.vsAddrBase cfg.n *
      Assn.free cfg.vsTouchedBase (2 * cfg.m) * Assn.free cfg.vsPoolBase (8 * cfg.m) =
      Assn.free baseH (bipBaseSpace n sub.length dH) :=
    (free_split_bipBase baseH n sub.length dH locU locV).symm
  sep_apply hjoin_uv
  sep_apply hjoin_base
  sep_step
  sep_step from ⟨uArr ++ vArr, 0⟩
  have hrep_zero : Assn.list locU (List.replicate (uArr ++ vArr).length 0) =
      Assn.free locU (2 * sub.length) := by
    rw [List.length_append, huL, hvL, show sub.length + sub.length = 2 * sub.length by omega]
    rfl
  sep_apply hrep_zero
  sep_apply free_reassemble_work_full (n := n) (m' := sub.length) (dH := dH) (work := work)
  sep_run
  · dsimp only [cfg, BipBaseCfg.sequential]
    rw [List.length_append, huL, hvL]; omega
  · intro hloop'
    have hloc_col : localColOfGlobal col' sub = χ := by
      funext i
      have h1 : col'.getD (sub[i.1]'i.2) 0 = optColorWord (χ i) := h_2 i i.2
      cases hχi : χ i with
      | none =>
        exact absurd hχi (hfull.2 i (by simp [localEdgeGraph]))
      | some c =>
        have hc1 : 1 ≤ c := (hfull.1.1 i (by simp [localEdgeGraph]) c hχi).1
        rw [hχi] at h1
        exact localColOfGlobal_eq_some_iff.mpr ⟨h1, by omega⟩
    have hfull_loc' :
        (localEdgeGraph es hloop' sub hsub).IsFullColoring dH (localColOfGlobal col' sub) := by
      rw [hloc_col]; exact hfull
    exact subEdgeGraph_isFullColoring_of_local hnd hsub hfull_loc'

end Sec3Top

end Vizing
