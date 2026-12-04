module

public import WordRAM.Sep.Tactic
public import WordRAM.Module
public import Vizing.Bipartite.WhileAnalysis
public import Vizing.Sec3Prog.BipColorBaseOps
public import Vizing.Sec3Prog.Alg1Path

/-!
# Copy-local state and zeroing helpers for Algorithm 1 (`Alg1CopyState`)

Defines the compact WordRAM memory layout `alg1CopyMem` maintained by each parallel copy of the
**while** loop of Algorithm 1 (`bipartite.tex`, Lines 84–108), together with:

* `zeroPrefix`: zeros `arr[0..len-1]` in `O(len + 1)` steps.
* `alg1InitCopyHdr` / `alg1ResetCopyHdr` / `alg1FreeCopyHdr`: `O(1)` management of the 12-word
  copy-state header `cs`.
* `alg1ClearCopyState`: resets `vInPhi`, `inPhiC`, `phiArr`, `cArr`, and the header counts back to
  zero in `O(|Φ| + |C| + 1)` steps without scanning `0..n-1` or `0..m-1`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### 1. Pure list representations for `vInPhi` and `inPhiC` -/

/-- `n`-word `0/1` indicator array: `1` at vertex `u` iff `u` is incident to some edge in `phiL`. -/
noncomputable def vInPhiList {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m))
    (phiL : List (Fin m)) : List ℕ :=
  List.ofFn fun u : Fin n => if ∃ e ∈ phiL, u ∈ G.ends e then 1 else 0

/-- `m`-word `0/1` indicator array: `1` at edge `e` iff `e ∈ phiL` or `e ∈ cL`. -/
def inPhiCList (m : ℕ) (phiL cL : List (Fin m)) : List ℕ :=
  List.ofFn fun e : Fin m => if e ∈ phiL ∨ e ∈ cL then 1 else 0

@[simp]
theorem length_vInPhiList {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (phiL : List (Fin m)) :
    (vInPhiList G phiL).length = n := by
  simp [vInPhiList]

@[simp]
theorem length_inPhiCList (m : ℕ) (phiL cL : List (Fin m)) :
    (inPhiCList m phiL cL).length = m := by
  simp [inPhiCList]

theorem vInPhiList_nil {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) :
    vInPhiList G [] = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [vInPhiList]

theorem inPhiCList_nil (m : ℕ) :
    inPhiCList m [] [] = List.replicate m 0 := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [inPhiCList]

theorem getElem_vInPhiList {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m))
    (phiL : List (Fin m)) (i : ℕ) (hi : i < n) :
    (vInPhiList G phiL)[i]'(by simp [hi]) =
      if ∃ e ∈ phiL, (⟨i, hi⟩ : Fin n) ∈ G.ends e then 1 else 0 := by
  simp [vInPhiList]

theorem getElem_inPhiCList (m : ℕ) (phiL cL : List (Fin m)) (i : ℕ) (hi : i < m) :
    (inPhiCList m phiL cL)[i]'(by simp [hi]) =
      if (⟨i, hi⟩ : Fin m) ∈ phiL ∨ (⟨i, hi⟩ : Fin m) ∈ cL then 1 else 0 := by
  simp [inPhiCList]

theorem vInPhiList_set_append {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m))
    (phiL : List (Fin m)) {e : Fin m} {u v : Fin n} (hends : G.ends e = s(u, v)) :
    ((vInPhiList G phiL).set u.1 1).set v.1 1 = vInPhiList G (phiL ++ [e]) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  by_cases hiv : i = v.1
  · subst hiv
    rw [List.getElem_set_self]
    rw [getElem_vInPhiList G (phiL ++ [e]) v.1 hin]
    have hex : ∃ f ∈ phiL ++ [e], (⟨v.1, hin⟩ : Fin n) ∈ G.ends f :=
      ⟨e, by simp, by rw [hends]; exact Sym2.mem_mk_right _ _⟩
    exact (ite_eq_left hex).symm
  · rw [List.getElem_set_ne (Ne.symm hiv)]
    by_cases hiu : i = u.1
    · subst hiu
      rw [List.getElem_set_self]
      rw [getElem_vInPhiList G (phiL ++ [e]) u.1 hin]
      have hex : ∃ f ∈ phiL ++ [e], (⟨u.1, hin⟩ : Fin n) ∈ G.ends f :=
        ⟨e, by simp, by rw [hends]; exact Sym2.mem_mk_left _ _⟩
      exact (ite_eq_left hex).symm
    · rw [List.getElem_set_ne (Ne.symm hiu)]
      rw [getElem_vInPhiList G phiL i hin, getElem_vInPhiList G (phiL ++ [e]) i hin]
      have hnot : (⟨i, hin⟩ : Fin n) ∉ G.ends e := by
        rw [hends, Sym2.mem_iff]
        rintro (h | h)
        · exact hiu (congrArg Fin.val h)
        · exact hiv (congrArg Fin.val h)
      have hiff : (∃ f ∈ phiL, (⟨i, hin⟩ : Fin n) ∈ G.ends f) ↔
          (∃ f ∈ phiL ++ [e], (⟨i, hin⟩ : Fin n) ∈ G.ends f) := by
        constructor
        · rintro ⟨f, hf, hmem⟩; exact ⟨f, List.mem_append_left _ hf, hmem⟩
        · rintro ⟨f, hf, hmem⟩
          rw [List.mem_append, List.mem_singleton] at hf
          rcases hf with hf | rfl
          · exact ⟨f, hf, hmem⟩
          · exact absurd hmem hnot
      exact if_congr hiff rfl rfl

theorem vInPhiList_clear_cons {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m))
    {e : Fin m} {rest : List (Fin m)} {u v : Fin n} (hends : G.ends e = s(u, v))
    (hdisj : ∀ f ∈ rest, u ∉ G.ends f ∧ v ∉ G.ends f) :
    ((vInPhiList G (e :: rest)).set u.1 0).set v.1 0 = vInPhiList G rest := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  by_cases hiv : i = v.1
  · subst hiv
    rw [List.getElem_set_self, getElem_vInPhiList G rest v.1 hin]
    have hno : ¬ ∃ f ∈ rest, (⟨v.1, hin⟩ : Fin n) ∈ G.ends f := by
      rintro ⟨f, hf, hmem⟩; exact (hdisj f hf).2 hmem
    simp [hno]
  · rw [List.getElem_set_ne (Ne.symm hiv)]
    by_cases hiu : i = u.1
    · subst hiu
      rw [List.getElem_set_self, getElem_vInPhiList G rest u.1 hin]
      have hno : ¬ ∃ f ∈ rest, (⟨u.1, hin⟩ : Fin n) ∈ G.ends f := by
        rintro ⟨f, hf, hmem⟩; exact (hdisj f hf).1 hmem
      simp [hno]
    · rw [List.getElem_set_ne (Ne.symm hiu)]
      rw [getElem_vInPhiList G (e :: rest) i hin, getElem_vInPhiList G rest i hin]
      have hnot : (⟨i, hin⟩ : Fin n) ∉ G.ends e := by
        rw [hends, Sym2.mem_iff]
        rintro (h | h)
        · exact hiu (congrArg Fin.val h)
        · exact hiv (congrArg Fin.val h)
      have hiff : (∃ f ∈ e :: rest, (⟨i, hin⟩ : Fin n) ∈ G.ends f) ↔
          (∃ f ∈ rest, (⟨i, hin⟩ : Fin n) ∈ G.ends f) := by
        constructor
        · rintro ⟨f, hf, hmem⟩
          rcases List.mem_cons.mp hf with rfl | hf
          · exact absurd hmem hnot
          · exact ⟨f, hf, hmem⟩
        · rintro ⟨f, hf, hmem⟩; exact ⟨f, List.mem_cons_of_mem _ hf, hmem⟩
      exact if_congr hiff rfl rfl

theorem inPhiCList_set_append_phi (m : ℕ) (phiL cL : List (Fin m)) (e : Fin m) :
    (inPhiCList m phiL cL).set e.1 1 = inPhiCList m (phiL ++ [e]) cL := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have him : i < m := by simpa using hi
  by_cases hie : i = e.1
  · subst hie
    rw [List.getElem_set_self, getElem_inPhiCList m (phiL ++ [e]) cL e.1 him]
    simp
  · rw [List.getElem_set_ne (Ne.symm hie), getElem_inPhiCList m phiL cL i him,
      getElem_inPhiCList m (phiL ++ [e]) cL i him]
    have hne : (⟨i, him⟩ : Fin m) ≠ e := fun h => hie (congrArg Fin.val h)
    simp [hne]

theorem inPhiCList_set_append_c (m : ℕ) (phiL cL : List (Fin m)) (e : Fin m) :
    (inPhiCList m phiL cL).set e.1 1 = inPhiCList m phiL (cL ++ [e]) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have him : i < m := by simpa using hi
  by_cases hie : i = e.1
  · subst hie
    rw [List.getElem_set_self, getElem_inPhiCList m phiL (cL ++ [e]) e.1 him]
    simp
  · rw [List.getElem_set_ne (Ne.symm hie), getElem_inPhiCList m phiL cL i him,
      getElem_inPhiCList m phiL (cL ++ [e]) i him]
    have hne : (⟨i, him⟩ : Fin m) ≠ e := fun h => hie (congrArg Fin.val h)
    simp [hne]

theorem inPhiCList_clear_phi_cons (m : ℕ) {e : Fin m} {rest cL : List (Fin m)}
    (hnot_r : e ∉ rest) (hnot_c : e ∉ cL) :
    (inPhiCList m (e :: rest) cL).set e.1 0 = inPhiCList m rest cL := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have him : i < m := by simpa using hi
  by_cases hie : i = e.1
  · subst hie
    rw [List.getElem_set_self, getElem_inPhiCList m rest cL e.1 him]
    simp [hnot_r, hnot_c]
  · rw [List.getElem_set_ne (Ne.symm hie), getElem_inPhiCList m (e :: rest) cL i him,
      getElem_inPhiCList m rest cL i him]
    have hne : (⟨i, him⟩ : Fin m) ≠ e := fun h => hie (congrArg Fin.val h)
    simp [hne]

theorem inPhiCList_clear_c_cons (m : ℕ) {e : Fin m} {rest : List (Fin m)}
    (hnot_r : e ∉ rest) :
    (inPhiCList m [] (e :: rest)).set e.1 0 = inPhiCList m [] rest := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have him : i < m := by simpa using hi
  by_cases hie : i = e.1
  · subst hie
    rw [List.getElem_set_self, getElem_inPhiCList m [] rest e.1 him]
    simp [hnot_r]
  · rw [List.getElem_set_ne (Ne.symm hie), getElem_inPhiCList m [] (e :: rest) i him,
      getElem_inPhiCList m [] rest i him]
    have hne : (⟨i, him⟩ : Fin m) ≠ e := fun h => hie (congrArg Fin.val h)
    simp [hne]

theorem edgeBuf_set_append {m : ℕ} (L : List (Fin m)) (cap : ℕ) (e : Fin m)
    (hlt : L.length < cap) :
    (edgeNatList L ++ List.replicate (cap - L.length) 0).set L.length e.1 =
      edgeNatList (L ++ [e]) ++ List.replicate (cap - (L ++ [e]).length) 0 := by
  unfold edgeNatList
  rw [List.map_append, List.map_singleton, List.append_assoc]
  have hlen : (List.map Fin.val L).length = L.length := List.length_map _
  simp only [List.set_append, hlen, lt_irrefl, ↓reduceIte, Nat.sub_self, List.length_append,
    List.length_singleton]
  have hrep : cap - L.length = (cap - (L.length + 1)) + 1 := by omega
  rw [hrep, List.replicate_succ, List.set_cons_zero, List.cons_append, List.nil_append]

/-! ### 2. Copy-state configuration and separation-logic predicate -/

/-- Pointer layout and capacities for one Algorithm 1 copy's scratch state. -/
structure Alg1CopyCfg where
  n : ℕ
  m : ℕ
  capPC : ℕ
  bufCap : ℕ
  vInPhi : ℕ
  inPhiC : ℕ
  phiArr : ℕ
  cArr : ℕ
  bufU : ℕ
  bufV : ℕ
  tmp4 : ℕ

/-- 12-word header for the copy state at `cs`:
`[vInPhi, inPhiC, phiArr, cArr, bufU, bufV, tmp4, lenPhi, lenC, remCap, trunc, 0]`. -/
def alg1CopyHdr (cs : ℕ) (ccfg : Alg1CopyCfg) (lenPhi lenC remCap trunc : ℕ) : Assn :=
  Assn.list cs [ccfg.vInPhi, ccfg.inPhiC, ccfg.phiArr, ccfg.cArr,
                ccfg.bufU, ccfg.bufV, ccfg.tmp4, lenPhi, lenC, remCap, trunc, 0]

/-- Bundled copy-local memory for Algorithm 1: header `cs`, indicator arrays `vInPhi[n]` and
`inPhiC[m]`, dense edge lists `phiArr[capPC]` and `cArr[capPC]`, zeroed path buffers `bufU[bufCap]`
and `bufV[bufCap]`, and 4 zeroed scratch words `tmp4`. -/
def alg1CopyMem (cs : ℕ) (ccfg : Alg1CopyCfg) {n m : ℕ}
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ) : Assn :=
  ⌜ccfg.n = n ∧ ccfg.m = m ∧
    phiL.Nodup ∧ cL.Nodup ∧ Disjoint phiL.toFinset cL.toFinset ∧
    phiL.length + cL.length + remCap ≤ ccfg.capPC ∧
    remCap ≤ ccfg.bufCap ∧ trunc ≤ 1⌝ *
  alg1CopyHdr cs ccfg phiL.length cL.length remCap trunc *
  Assn.list ccfg.vInPhi (vInPhiList G phiL) *
  Assn.list ccfg.inPhiC (inPhiCList m phiL cL) *
  Assn.list ccfg.phiArr (edgeNatList phiL ++ List.replicate (ccfg.capPC - phiL.length) 0) *
  Assn.list ccfg.cArr (edgeNatList cL ++ List.replicate (ccfg.capPC - cL.length) 0) *
  Assn.free ccfg.bufU ccfg.bufCap *
  Assn.free ccfg.bufV ccfg.bufCap *
  Assn.free ccfg.tmp4 4

theorem alg1CopyMem_unfold (cs : ℕ) (ccfg : Alg1CopyCfg) {n m : ℕ}
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ) :
    alg1CopyMem cs ccfg G phiL cL remCap trunc =
      ⌜ccfg.n = n ∧ ccfg.m = m ∧
        phiL.Nodup ∧ cL.Nodup ∧ Disjoint phiL.toFinset cL.toFinset ∧
        phiL.length + cL.length + remCap ≤ ccfg.capPC ∧
        remCap ≤ ccfg.bufCap ∧ trunc ≤ 1⌝ *
      alg1CopyHdr cs ccfg phiL.length cL.length remCap trunc *
      Assn.list ccfg.vInPhi (vInPhiList G phiL) *
      Assn.list ccfg.inPhiC (inPhiCList m phiL cL) *
      Assn.list ccfg.phiArr (edgeNatList phiL ++ List.replicate (ccfg.capPC - phiL.length) 0) *
      Assn.list ccfg.cArr (edgeNatList cL ++ List.replicate (ccfg.capPC - cL.length) 0) *
      Assn.free ccfg.bufU ccfg.bufCap *
      Assn.free ccfg.bufV ccfg.bufCap *
      Assn.free ccfg.tmp4 4 :=
  rfl

/-! ### 3. Zeroing a prefix (`alg1ZeroPrefix`) -/

/-- Zero `arr[0..len-1]` in place. -/
wram_def alg1ZeroPrefix (arr, len) {
  for i in 0 .. len {
    mem[arr + i] := 0
  }
  return 0
}

def alg1ZeroPrefixSpec : Spec (List ℕ × ℕ) where
  pre := fun ⟨pref, tailLen⟩ args => ⨆ (arr : ℕ),
    ⌜args = [arr, pref.length]⌝ *
    Assn.list arr (pref ++ List.replicate tailLen 0)
  post := fun ⟨pref, tailLen⟩ args v => ⨆ (arr : ℕ),
    ⌜args = [arr, pref.length] ∧ v = 0⌝ *
    Assn.free arr (pref.length + tailLen)

theorem alg1ZeroPrefix_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some alg1ZeroPrefix) :
    Meets w p f (alg1ZeroPrefixSpec.withCost fun x _ => 25 * x.1.length + 25) := by
  sep_enter ⟨pref, tailLen⟩
  sep_words
  have hinit : Assn.list arr (pref ++ List.replicate tailLen 0) =
      Assn.list arr (List.replicate 0 0 ++ pref.drop 0 ++ List.replicate tailLen 0) := by
    simp
  sep_apply hinit.le
  sep_for (fun i =>
    ⟨[arr, pref.length, i], i ≤ pref.length,
     (pref.length - i) * 14 + 8,
     [Assn.list arr (List.replicate i 0 ++ pref.drop i ++ List.replicate tailLen 0)]⟩)
  · have hlen_i : (List.replicate i 0 ++ pref.drop i ++ List.replicate tailLen 0).length =
        pref.length + tailLen := by
      simp; omega
    have hset : (List.replicate i 0 ++ pref.drop i ++ List.replicate tailLen 0).set i 0 =
        List.replicate (i + 1) 0 ++ pref.drop (i + 1) ++ List.replicate tailLen 0 := by
      refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
      have hj' : j < pref.length + tailLen := by simp only [List.length_set, hlen_i] at hj; exact hj
      by_cases hji : j = i
      · subst hji
        rw [List.getElem_set_self]
        rw [List.getElem_append_left (by simp; omega)]
        rw [List.getElem_append_left (by simp)]
        simp
      · rw [List.getElem_set_ne (Ne.symm hji)]
        by_cases hlt : j < i
        · rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_left (by simp [hlt])]
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_left (by simp; omega)]
          simp
        · have hgt : i < j := by omega
          by_cases hjp : j < pref.length
          · rw [List.getElem_append_left (by simp; omega)]
            rw [List.getElem_append_right (by simp; omega)]
            rw [List.getElem_append_left (by simp; omega)]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_replicate, List.getElem_drop]
            congr 1; omega
          · rw [List.getElem_append_right (by simp; omega)]
            rw [List.getElem_append_right (by simp; omega)]
            simp
    sep_run
  · have hfin : Assn.list arr (List.replicate pref.length 0 ++ pref.drop pref.length ++
        List.replicate tailLen 0) = Assn.free arr (pref.length + tailLen) := by
      rw [List.drop_length, List.append_nil, List.replicate_append_replicate]; rfl
    sep_apply hfin.le
    sep_run

theorem alg1ZeroPrefix_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some alg1ZeroPrefix) :
    MeetsO w p f alg1ZeroPrefixSpec fun x _ => x.1.length + 1 :=
  MeetsO.of_meets (alg1ZeroPrefix_meets hw hp) ⟨25, fun x => by dsimp only; omega⟩

/-! ### 4. Header initialization, reset, and freeing (`O(1)`) -/

/-- Initialize the 12-word copy-state header `cs` from fresh zeroed arrays and initial budget
`remCap`. -/
wram_def alg1InitCopyHdr (cs, vInPhi, inPhiC, phiArr, cArr, bufU, bufV, tmp4, remCap) {
  mem[cs] := vInPhi
  mem[cs + 1] := inPhiC
  mem[cs + 2] := phiArr
  mem[cs + 3] := cArr
  mem[cs + 4] := bufU
  mem[cs + 5] := bufV
  mem[cs + 6] := tmp4
  mem[cs + 7] := 0
  mem[cs + 8] := 0
  mem[cs + 9] := remCap
  mem[cs + 10] := 0
  mem[cs + 11] := 0
  return 0
}

/-- Reset `remCap` and `trunc := 0` in a cleared copy-state header for the next copy. -/
wram_def alg1ResetCopyHdr (cs, remCap) {
  mem[cs + 7] := 0
  mem[cs + 8] := 0
  mem[cs + 9] := remCap
  mem[cs + 10] := 0
  return 0
}

/-- Zero the 12-word copy-state header `cs` back to `Assn.free cs 12`. -/
wram_def alg1FreeCopyHdr (cs) {
  for i in 0 .. 12 {
    mem[cs + i] := 0
  }
  return 0
}

/-- Bundled data for `alg1InitCopyHdr`. -/
structure Alg1InitHdrData where
  n : ℕ
  m : ℕ
  ccfg : Alg1CopyCfg
  G : EdgeGraph (Fin n) (Fin m)
  remCap : ℕ

def alg1InitCopyHdrSpec : Spec Alg1InitHdrData where
  pre := fun D args => ⨆ (cs : ℕ),
    ⌜args = [cs, D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
             D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, D.remCap] ∧
      D.ccfg.n = D.n ∧ D.ccfg.m = D.m ∧
      D.remCap ≤ D.ccfg.capPC ∧ D.remCap ≤ D.ccfg.bufCap⌝ *
    Assn.free cs 12 *
    Assn.free D.ccfg.vInPhi D.n *
    Assn.free D.ccfg.inPhiC D.m *
    Assn.free D.ccfg.phiArr D.ccfg.capPC *
    Assn.free D.ccfg.cArr D.ccfg.capPC *
    Assn.free D.ccfg.bufU D.ccfg.bufCap *
    Assn.free D.ccfg.bufV D.ccfg.bufCap *
    Assn.free D.ccfg.tmp4 4
  post := fun D args v => ⨆ (cs : ℕ),
    ⌜args = [cs, D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
             D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, D.remCap] ∧ v = 0⌝ *
    alg1CopyMem cs D.ccfg D.G [] [] D.remCap 0

theorem alg1InitCopyHdr_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 11 < 2 ^ w)
    (hp : p.procs[f]? = some alg1InitCopyHdr) :
    Meets w p f (alg1InitCopyHdrSpec.withCost fun _ _ => 140) := by
  sep_enter D with hn hm hpc hbuf
  sep_words
  have hcs : Assn.free cs 12 = Assn.list cs (List.replicate 12 0) := rfl
  sep_apply hcs.le
  sep_run
  have h1 : Assn.free D.ccfg.vInPhi D.n = Assn.list D.ccfg.vInPhi (vInPhiList D.G []) := by
    rw [vInPhiList_nil]; rfl
  have h2 : Assn.free D.ccfg.inPhiC D.m = Assn.list D.ccfg.inPhiC (inPhiCList D.m [] []) := by
    rw [inPhiCList_nil]; rfl
  have h3 : Assn.free D.ccfg.phiArr D.ccfg.capPC =
      Assn.list D.ccfg.phiArr (edgeNatList ([] : List (Fin D.m)) ++ List.replicate (D.ccfg.capPC - 0) 0) := by
    simp [edgeNatList, Assn.free]
  have h4 : Assn.free D.ccfg.cArr D.ccfg.capPC =
      Assn.list D.ccfg.cArr (edgeNatList ([] : List (Fin D.m)) ++ List.replicate (D.ccfg.capPC - 0) 0) := by
    simp [edgeNatList, Assn.free]
  unfold alg1CopyMem alg1CopyHdr
  dsimp only [List.length_nil, List.replicate, List.set]
  rw [← h1, ← h2, ← h3, ← h4]
  simp only [List.toFinset_nil, List.nodup_nil, Finset.disjoint_empty_left,
    Nat.zero_add, Nat.zero_le, and_true, true_and]
  sep_entail

def alg1ResetCopyHdrSpec : Spec Alg1InitHdrData where
  pre := fun D args => ⨆ (cs : ℕ) (oldRem : ℕ) (oldTrunc : ℕ),
    ⌜args = [cs, D.remCap] ∧ D.remCap ≤ D.ccfg.capPC ∧ D.remCap ≤ D.ccfg.bufCap⌝ *
    alg1CopyMem cs D.ccfg D.G [] [] oldRem oldTrunc
  post := fun D args v => ⨆ (cs : ℕ),
    ⌜args = [cs, D.remCap] ∧ v = 0⌝ *
    alg1CopyMem cs D.ccfg D.G [] [] D.remCap 0

theorem alg1ResetCopyHdr_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 11 < 2 ^ w)
    (hp : p.procs[f]? = some alg1ResetCopyHdr) :
    Meets w p f (alg1ResetCopyHdrSpec.withCost fun _ _ => 60) := by
  sep_enter D with hpc hbuf
  sep_apply (alg1CopyMem_unfold cs D.ccfg D.G [] [] oldRem oldTrunc).le
  sep_words
  unfold alg1CopyHdr
  sep_run
  unfold alg1CopyMem alg1CopyHdr
  sep_entail

def alg1FreeCopyHdrSpec : Spec Alg1InitHdrData where
  pre := fun D args => ⨆ (cs : ℕ) (oldRem : ℕ) (oldTrunc : ℕ),
    ⌜args = [cs]⌝ *
    alg1CopyMem cs D.ccfg D.G [] [] oldRem oldTrunc
  post := fun D args v => ⨆ (cs : ℕ),
    ⌜args = [cs] ∧ v = 0⌝ *
    Assn.free cs 12 *
    Assn.free D.ccfg.vInPhi D.n *
    Assn.free D.ccfg.inPhiC D.m *
    Assn.free D.ccfg.phiArr D.ccfg.capPC *
    Assn.free D.ccfg.cArr D.ccfg.capPC *
    Assn.free D.ccfg.bufU D.ccfg.bufCap *
    Assn.free D.ccfg.bufV D.ccfg.bufCap *
    Assn.free D.ccfg.tmp4 4

theorem alg1FreeCopyHdr_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 12 < 2 ^ w)
    (hp : p.procs[f]? = some alg1FreeCopyHdr) :
    Meets w p f (alg1FreeCopyHdrSpec.withCost fun _ _ => 300) := by
  sep_enter D
  sep_apply (alg1CopyMem_unfold cs D.ccfg D.G [] [] oldRem oldTrunc).le
  sep_words
  set hlist : List ℕ := [D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
    D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, 0, 0, oldRem, oldTrunc, 0]
  have hhdr_eq : alg1CopyHdr cs D.ccfg ([] : List (Fin D.m)).length ([] : List (Fin D.m)).length oldRem oldTrunc =
      Assn.list cs (List.replicate 0 0 ++ hlist.drop 0) := by
    simp [alg1CopyHdr, hlist]
  sep_apply hhdr_eq.le
  sep_for (fun i =>
    ⟨[cs, i], i ≤ 12, (12 - i) * 14 + 10,
     [Assn.list cs (List.replicate i 0 ++ hlist.drop i),
      Assn.list D.ccfg.vInPhi (vInPhiList D.G []),
      Assn.list D.ccfg.inPhiC (inPhiCList D.m [] []),
      Assn.list D.ccfg.phiArr (edgeNatList ([] : List (Fin D.m)) ++ List.replicate (D.ccfg.capPC - 0) 0),
      Assn.list D.ccfg.cArr (edgeNatList ([] : List (Fin D.m)) ++ List.replicate (D.ccfg.capPC - 0) 0),
      Assn.free D.ccfg.bufU D.ccfg.bufCap,
      Assn.free D.ccfg.bufV D.ccfg.bufCap,
      Assn.free D.ccfg.tmp4 4]⟩)
  · have hlen_hl : hlist.length = 12 := rfl
    have hset : (List.replicate i 0 ++ hlist.drop i).set i 0 =
        List.replicate (i + 1) 0 ++ hlist.drop (i + 1) := by
      refine List.ext_getElem (by simp [hlen_hl]; omega) fun j hj _ => ?_
      have hj12 : j < 12 := by simp only [List.length_set, List.length_append, List.length_replicate,
        List.length_drop, hlen_hl] at hj; omega
      by_cases hji : j = i
      · subst hji; rw [List.getElem_set_self, List.getElem_append_left (by simp)]; simp
      · rw [List.getElem_set_ne (Ne.symm hji)]
        by_cases hlt : j < i
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate, List.getElem_drop]; congr 1; omega
    sep_run
  · have h0 : Assn.list cs (List.replicate 12 0 ++ hlist.drop 12) = Assn.free cs 12 := by
      simp [hlist, Assn.free]
    have h1 : Assn.list D.ccfg.vInPhi (vInPhiList D.G []) = Assn.free D.ccfg.vInPhi D.n := by
      rw [vInPhiList_nil]; rfl
    have h2 : Assn.list D.ccfg.inPhiC (inPhiCList D.m [] []) = Assn.free D.ccfg.inPhiC D.m := by
      rw [inPhiCList_nil]; rfl
    have h3 : Assn.list D.ccfg.phiArr
        (edgeNatList ([] : List (Fin D.m)) ++ List.replicate (D.ccfg.capPC - 0) 0) =
        Assn.free D.ccfg.phiArr D.ccfg.capPC := by
      simp [edgeNatList, Assn.free]
    have h4 : Assn.list D.ccfg.cArr
        (edgeNatList ([] : List (Fin D.m)) ++ List.replicate (D.ccfg.capPC - 0) 0) =
        Assn.free D.ccfg.cArr D.ccfg.capPC := by
      simp [edgeNatList, Assn.free]
    sep_apply h0.le; sep_apply h1.le; sep_apply h2.le; sep_apply h3.le; sep_apply h4.le
    sep_run

/-! ### 5. Clearing copy state in `O(|Φ| + |C| + 1)` (`alg1ClearCopyState`) -/

/-- Clear all copy-local arrays (`vInPhi`, `inPhiC`, `phiArr`, `cArr`) and header counts back to
zero in `O(|Φ| + |C| + 1)` time without scanning `0..n-1` or `0..m-1`. -/
wram_def alg1ClearCopyState (fGetEnds : ℕ) (bh, cs) {
  vInPhi := mem[cs]
  inPhiC := mem[cs + 1]
  phiArr := mem[cs + 2]
  cArr := mem[cs + 3]
  tmp4 := mem[cs + 6]
  lenPhi := mem[cs + 7]
  lenC := mem[cs + 8]
  tmp2 := tmp4 + 2
  e := 0
  r := 0
  u := 0
  v := 0
  for i in 0 .. lenPhi {
    e := mem[phiArr + i]
    mem[phiArr + i] := 0
    mem[inPhiC + e] := 0
    r := fGetEnds(bh, e, tmp2)
    u := mem[tmp2]
    v := mem[tmp2 + 1]
    mem[tmp2] := 0
    mem[tmp2 + 1] := 0
    mem[vInPhi + u] := 0
    mem[vInPhi + v] := 0
  }
  for j in 0 .. lenC {
    e := mem[cArr + j]
    mem[cArr + j] := 0
    mem[inPhiC + e] := 0
  }
  mem[cs + 7] := 0
  mem[cs + 8] := 0
  mem[cs + 9] := 0
  mem[cs + 10] := 0
  return 0
}

/-- Bundled input for `alg1ClearCopyState`. -/
structure Alg1ClearData where
  cfg : BipBaseCfg
  ccfg : Alg1CopyCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  U : Finset (Fin cfg.m)
  phiL : List (Fin cfg.m)
  cL : List (Fin cfg.m)
  remCap : ℕ
  trunc : ℕ

def alg1ClearCopyStateSpec : Spec Alg1ClearData where
  pre := fun D args => ⨆ (bh : ℕ) (cs : ℕ),
    ⌜args = [bh, cs] ∧ D.G.IsMatching D.U ∧
      (∀ e ∈ D.phiL, e ∈ D.U)⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    alg1CopyMem cs D.ccfg D.G D.phiL D.cL D.remCap D.trunc
  post := fun D args v => ⨆ (bh : ℕ) (cs : ℕ),
    ⌜args = [bh, cs] ∧ v = 0⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    alg1CopyMem cs D.ccfg D.G [] [] 0 0

theorem alg1ClearCopyState_meets {w : ℕ} {p : Program} {f fGetEnds FEnds : ℕ}
    (hp : p.procs[f]? = some (alg1ClearCopyState fGetEnds))
    (hEnds : Meets w p fGetEnds (bipBaseGetEndsPairSpec.withCost fun _ _ => FEnds)) :
    Meets w p f (alg1ClearCopyStateSpec.withCost fun D _ =>
      (FEnds + 130) * (D.phiL.length + D.cL.length) + 150) := by
  sep_enter D with hU hphiU
  sep_apply (alg1CopyMem_unfold cs D.ccfg D.G D.phiL D.cL D.remCap D.trunc).le
  unfold alg1CopyHdr
  sep_words
  have htmp4_split : Assn.free D.ccfg.tmp4 4 =
      Assn.free D.ccfg.tmp4 2 * (D.ccfg.tmp4 + 2 ↦ 0) * (D.ccfg.tmp4 + 3 ↦ 0) := by
    simp [Assn.free, Assn.list, mul_assoc]
  have htmp4_add : D.ccfg.tmp4 + 2 + 1 = D.ccfg.tmp4 + 3 := by omega
  have hphi_init : Assn.list D.ccfg.phiArr
      (edgeNatList D.phiL ++ List.replicate (D.ccfg.capPC - D.phiL.length) 0) =
      Assn.list D.ccfg.phiArr
        (List.replicate 0 0 ++ edgeNatList (D.phiL.drop 0) ++
          List.replicate (D.ccfg.capPC - D.phiL.length) 0) := by
    simp
  have hc_init : Assn.list D.ccfg.cArr
      (edgeNatList D.cL ++ List.replicate (D.ccfg.capPC - D.cL.length) 0) =
      Assn.list D.ccfg.cArr
        (List.replicate 0 0 ++ edgeNatList (D.cL.drop 0) ++
          List.replicate (D.ccfg.capPC - D.cL.length) 0) := by
    simp
  sep_apply htmp4_split.le
  sep_apply hphi_init.le
  sep_apply hc_init.le
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hvInPhi hinPhiC hphiArr hcArr htmp4 hlenPhi hlenC
  subst hvInPhi hinPhiC hphiArr hcArr htmp4 hlenPhi hlenC
  sep_run
  -- Loop 1: clear `phiArr[0..lenPhi-1]`, `inPhiC[e]`, and `vInPhi[u], vInPhi[v]`
  sep_for (fun i (s : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[bh, cs, D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
      D.ccfg.tmp4, D.phiL.length, D.cL.length, D.ccfg.tmp4 + 2, s.1, s.2.1, s.2.2.1, s.2.2.2, i, 0],
     i ≤ D.phiL.length,
     (D.phiL.length - i) * (FEnds + 115) + D.cL.length * 45 + 65,
     [bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0,
      Assn.list cs [D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
        D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, D.phiL.length, D.cL.length, D.remCap, D.trunc, 0],
      Assn.list D.ccfg.vInPhi (vInPhiList D.G (D.phiL.drop i)),
      Assn.list D.ccfg.inPhiC (inPhiCList D.cfg.m (D.phiL.drop i) D.cL),
      Assn.list D.ccfg.phiArr
        (List.replicate i 0 ++ edgeNatList (D.phiL.drop i) ++
          List.replicate (D.ccfg.capPC - D.phiL.length) 0),
      Assn.list D.ccfg.cArr
        (List.replicate 0 0 ++ edgeNatList (D.cL.drop 0) ++
          List.replicate (D.ccfg.capPC - D.cL.length) 0),
      Assn.free D.ccfg.bufU D.ccfg.bufCap,
      Assn.free D.ccfg.bufV D.ccfg.bufCap,
      Assn.free D.ccfg.tmp4 2,
      (D.ccfg.tmp4 + 2 ↦ 0), (D.ccfg.tmp4 + 3 ↦ 0)]⟩)
    with ⟨e1, r1, u1, v1⟩
  · have hdrop : D.phiL.drop i = (D.phiL[i]'hhi) :: D.phiL.drop (i + 1) :=
      List.drop_eq_getElem_cons hhi
    have hget : (List.replicate i 0 ++ edgeNatList (D.phiL.drop i) ++
        List.replicate (D.ccfg.capPC - D.phiL.length) 0)[i]'(by
          simp only [List.length_append, List.length_replicate, length_edgeNatList,
            List.length_drop]; omega) = (D.phiL[i]'hhi).1 := by
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate,
        length_edgeNatList, List.length_drop]; omega)]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_replicate, Nat.sub_self, hdrop, edgeNatList, List.map_cons,
        List.getElem_cons_zero]
    have hphi_set : (List.replicate i 0 ++ edgeNatList (D.phiL.drop i) ++
        List.replicate (D.ccfg.capPC - D.phiL.length) 0).set i 0 =
        List.replicate (i + 1) 0 ++ edgeNatList (D.phiL.drop (i + 1)) ++
          List.replicate (D.ccfg.capPC - D.phiL.length) 0 := by
      rw [hdrop]; unfold edgeNatList; simp only [List.map_cons]
      have hlen1 : (List.replicate i 0 ++ (D.phiL[i]'hhi).1 :: List.map Fin.val (D.phiL.drop (i + 1))).length =
          D.phiL.length := by simp; omega
      have hlen_r : (List.replicate i 0).length = i := List.length_replicate
      simp only [List.set_append, hlen1, hhi, hlen_r, lt_irrefl, ↓reduceIte, Nat.sub_self,
        List.set_cons_zero]
      rw [List.replicate_succ']; simp [List.append_assoc]
    have hnodup_d : ((D.phiL[i]'hhi) :: D.phiL.drop (i + 1)).Nodup := by
      rw [← hdrop]; exact (List.drop_sublist i D.phiL).nodup h_2
    have hnot_rest : D.phiL[i]'hhi ∉ D.phiL.drop (i + 1) := (List.nodup_cons.mp hnodup_d).1
    have hnot_c : D.phiL[i]'hhi ∉ D.cL := by
      intro hc
      have hmemP : D.phiL[i]'hhi ∈ D.phiL.toFinset := List.mem_toFinset.mpr (List.getElem_mem hhi)
      have hmemC : D.phiL[i]'hhi ∈ D.cL.toFinset := List.mem_toFinset.mpr hc
      exact Finset.disjoint_left.mp h_4 hmemP hmemC
    have he_lt : (D.phiL[i]'hhi).1 < D.cfg.m := (D.phiL[i]'hhi).2
    have he_lt_in : (D.phiL[i]'hhi).1 < (inPhiCList D.cfg.m (D.phiL.drop i) D.cL).length := by
      simp [he_lt]
    sep_step
    rw [hget] at he; subst he
    sep_step; sep_step
    have hadd_eq : D.ccfg.tmp4 + 2 + 1 = D.ccfg.tmp4 + 3 := by omega
    rw [← hadd_eq]
    sep_step from (⟨D.cfg, D.G, D.χ_base, D.missL0, 0, 0⟩ :
      Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
        (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × ℕ × ℕ) with hu_lt hv_lt hends_raw
    have hu_lt_v : u < (vInPhiList D.G (D.phiL.drop i)).length := by simp [hu_lt]
    have hv_lt_v : w0 < ((vInPhiList D.G (D.phiL.drop i)).set u 0).length := by simp [hv_lt]
    have hends_eq : D.G.ends (D.phiL[i]'hhi) = s(⟨u, hu_lt⟩, ⟨w0, hv_lt⟩) := by
      have h1 := hends_raw he_lt hu_lt hv_lt
      have hfin : (⟨(D.phiL[i]'hhi).1, he_lt⟩ : Fin D.cfg.m) = D.phiL[i]'hhi := Fin.ext rfl
      rwa [hfin] at h1
    have hdisj_ends : ∀ f ∈ D.phiL.drop (i + 1),
        (⟨u, hu_lt⟩ : Fin D.cfg.n) ∉ D.G.ends f ∧ (⟨w0, hv_lt⟩ : Fin D.cfg.n) ∉ D.G.ends f := by
      intro f hf
      have hf_mem : f ∈ D.phiL := List.mem_of_mem_drop hf
      have hf_ne : D.phiL[i]'hhi ≠ f := fun h => hnot_rest (h ▸ hf)
      have h1 := hU.2 (D.phiL[i]'hhi) (hphiU _ (List.getElem_mem hhi)) f (hphiU _ hf_mem) hf_ne
      exact ⟨h1 ⟨u, hu_lt⟩ (by rw [hends_eq]; exact Sym2.mem_mk_left _ _),
             h1 ⟨w0, hv_lt⟩ (by rw [hends_eq]; exact Sym2.mem_mk_right _ _)⟩
    have hin_clr : (inPhiCList D.cfg.m (D.phiL.drop i) D.cL).set (D.phiL[i]'hhi).1 0 =
        inPhiCList D.cfg.m (D.phiL.drop (i + 1)) D.cL := by
      rw [hdrop]; exact inPhiCList_clear_phi_cons D.cfg.m hnot_rest hnot_c
    have hv_clr : ((vInPhiList D.G (D.phiL.drop i)).set u 0).set w0 0 =
        vInPhiList D.G (D.phiL.drop (i + 1)) := by
      rw [hdrop]
      exact vInPhiList_clear_cons D.G (u := ⟨u, hu_lt⟩) (v := ⟨w0, hv_lt⟩) hends_eq hdisj_ends
    sep_run
  · -- Loop 2: clear `cArr[0..lenC-1]` and `inPhiC[e]`
    have hdrop_end : D.phiL.drop D.phiL.length = [] := List.drop_length
    rw [hdrop_end]
    sep_for (fun j (e2 : ℕ) =>
      ⟨[bh, cs, D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
        D.ccfg.tmp4, D.phiL.length, D.cL.length, D.ccfg.tmp4 + 2, e2, r1, u1, v1, D.phiL.length, j],
       j ≤ D.cL.length,
       (D.cL.length - j) * 32 + 45,
       [bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0,
        Assn.list cs [D.ccfg.vInPhi, D.ccfg.inPhiC, D.ccfg.phiArr, D.ccfg.cArr,
          D.ccfg.bufU, D.ccfg.bufV, D.ccfg.tmp4, D.phiL.length, D.cL.length, D.remCap, D.trunc, 0],
        Assn.list D.ccfg.vInPhi (vInPhiList D.G []),
        Assn.list D.ccfg.inPhiC (inPhiCList D.cfg.m [] (D.cL.drop j)),
        Assn.list D.ccfg.phiArr
          (List.replicate D.phiL.length 0 ++ edgeNatList ([] : List (Fin D.cfg.m)) ++
            List.replicate (D.ccfg.capPC - D.phiL.length) 0),
        Assn.list D.ccfg.cArr
          (List.replicate j 0 ++ edgeNatList (D.cL.drop j) ++
            List.replicate (D.ccfg.capPC - D.cL.length) 0),
        Assn.free D.ccfg.bufU D.ccfg.bufCap,
        Assn.free D.ccfg.bufV D.ccfg.bufCap,
        Assn.free D.ccfg.tmp4 2,
        (D.ccfg.tmp4 + 2 ↦ 0), (D.ccfg.tmp4 + 3 ↦ 0)]⟩)
      with e2
    · have hdrop : D.cL.drop j = (D.cL[j]'hhi) :: D.cL.drop (j + 1) :=
        List.drop_eq_getElem_cons hhi
      have hget : (List.replicate j 0 ++ edgeNatList (D.cL.drop j) ++
          List.replicate (D.ccfg.capPC - D.cL.length) 0)[j]'(by
            simp only [List.length_append, List.length_replicate, length_edgeNatList,
              List.length_drop]; omega) = (D.cL[j]'hhi).1 := by
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_replicate,
          length_edgeNatList, List.length_drop]; omega)]
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_replicate, Nat.sub_self, hdrop, edgeNatList, List.map_cons,
          List.getElem_cons_zero]
      have hc_set : (List.replicate j 0 ++ edgeNatList (D.cL.drop j) ++
          List.replicate (D.ccfg.capPC - D.cL.length) 0).set j 0 =
          List.replicate (j + 1) 0 ++ edgeNatList (D.cL.drop (j + 1)) ++
            List.replicate (D.ccfg.capPC - D.cL.length) 0 := by
        rw [hdrop]; unfold edgeNatList; simp only [List.map_cons]
        have hlen1 : (List.replicate j 0 ++ (D.cL[j]'hhi).1 :: List.map Fin.val (D.cL.drop (j + 1))).length =
            D.cL.length := by simp; omega
        have hlen_r : (List.replicate j 0).length = j := List.length_replicate
        simp only [List.set_append, hlen1, hhi, hlen_r, lt_irrefl, ↓reduceIte, Nat.sub_self,
          List.set_cons_zero]
        rw [List.replicate_succ']; simp [List.append_assoc]
      have hnodup_d : ((D.cL[j]'hhi) :: D.cL.drop (j + 1)).Nodup := by
        rw [← hdrop]; exact (List.drop_sublist j D.cL).nodup h_3
      have hnot_rest : D.cL[j]'hhi ∉ D.cL.drop (j + 1) := (List.nodup_cons.mp hnodup_d).1
      have hin_clr : (inPhiCList D.cfg.m [] (D.cL.drop j)).set (D.cL[j]'hhi).1 0 =
          inPhiCList D.cfg.m [] (D.cL.drop (j + 1)) := by
        rw [hdrop]; exact inPhiCList_clear_c_cons D.cfg.m hnot_rest
      have he_lt : (D.cL[j]'hhi).1 < D.cfg.m := (D.cL[j]'hhi).2
      have he_lt_in : (D.cL[j]'hhi).1 < (inPhiCList D.cfg.m [] (D.cL.drop j)).length := by
        simp [he_lt]
      sep_step
      rw [hget] at he; subst he
      sep_run
    · -- Reset header fields `7..10` to `0` and repack `alg1CopyMem`
      have hdrop_c : D.cL.drop D.cL.length = [] := List.drop_length
      have hphi_fin : Assn.list D.ccfg.phiArr
          (List.replicate D.phiL.length 0 ++ edgeNatList ([] : List (Fin D.cfg.m)) ++
            List.replicate (D.ccfg.capPC - D.phiL.length) 0) =
          Assn.list D.ccfg.phiArr
            (edgeNatList ([] : List (Fin D.cfg.m)) ++ List.replicate (D.ccfg.capPC - 0) 0) := by
        unfold edgeNatList
        rw [List.map_nil, List.append_nil, List.nil_append, List.replicate_append_replicate,
          Nat.sub_zero]
        congr 2; omega
      have hc_fin : Assn.list D.ccfg.cArr
          (List.replicate D.cL.length 0 ++ edgeNatList (D.cL.drop D.cL.length) ++
            List.replicate (D.ccfg.capPC - D.cL.length) 0) =
          Assn.list D.ccfg.cArr
            (edgeNatList ([] : List (Fin D.cfg.m)) ++ List.replicate (D.ccfg.capPC - 0) 0) := by
        rw [hdrop_c]; unfold edgeNatList
        rw [List.map_nil, List.append_nil, List.nil_append, List.replicate_append_replicate,
          Nat.sub_zero]
        congr 2; omega
      rw [hdrop_c]
      sep_apply hphi_fin.le
      sep_apply hc_fin.le
      sep_run
      unfold alg1CopyMem alg1CopyHdr
      rw [htmp4_split]
      sep_entail

theorem alg1ClearCopyState_meetsO {w : ℕ} {p : Program} {f fGetEnds : ℕ}
    (hp : p.procs[f]? = some (alg1ClearCopyState fGetEnds))
    (hEnds : MeetsO w p fGetEnds bipBaseGetEndsPairSpec fun _ _ => 1) :
    MeetsO w p f alg1ClearCopyStateSpec fun D _ => D.phiL.length + D.cL.length + 1 := by
  obtain ⟨K, hK⟩ := hEnds
  exact MeetsO.of_meets (alg1ClearCopyState_meets (FEnds := K * 1) hp hK)
    ⟨K + 150, fun D => by dsimp only; wr_nlinarith⟩

/-! ### 6. Module bundle (`alg1CopyMod`) -/

/-- Non-recursive module bundling `alg1ZeroPrefix`, header ops, and `alg1ClearCopyState`. -/
def alg1CopyMod : Module String :=
  ⟨[("alg1ZeroPrefix", fun _ => alg1ZeroPrefix),
    ("alg1InitCopyHdr", fun _ => alg1InitCopyHdr),
    ("alg1ResetCopyHdr", fun _ => alg1ResetCopyHdr),
    ("alg1FreeCopyHdr", fun _ => alg1FreeCopyHdr),
    ("alg1ClearCopyState", fun idx => alg1ClearCopyState (idx "bipBaseGetEnds"))]⟩

theorem alg1CopyMod_noRand : alg1CopyMod.NoRand := by
  unfold alg1CopyMod; wram_no_rand

theorem alg1CopyMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 12 < 2 ^ w)
    (hpC : alg1CopyMod.Placed p idx)
    (hBEnds : MeetsO w p (idx "bipBaseGetEnds") bipBaseGetEndsPairSpec fun _ _ => 1) :
    MeetsO w p (idx "alg1ZeroPrefix") alg1ZeroPrefixSpec (fun x _ => x.1.length + 1) ∧
    MeetsO w p (idx "alg1InitCopyHdr") alg1InitCopyHdrSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "alg1ResetCopyHdr") alg1ResetCopyHdrSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "alg1FreeCopyHdr") alg1FreeCopyHdrSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "alg1ClearCopyState") alg1ClearCopyStateSpec
      (fun D _ => D.phiL.length + D.cL.length + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact alg1ZeroPrefix_meetsO (by omega)
      (hpC.get (n := "alg1ZeroPrefix") (b := fun _ => alg1ZeroPrefix) (by simp [alg1CopyMod]))
  · exact MeetsO.of_meets (alg1InitCopyHdr_meets (by omega)
      (hpC.get (n := "alg1InitCopyHdr") (b := fun _ => alg1InitCopyHdr) (by simp [alg1CopyMod])))
      ⟨140, fun _ => by dsimp only; omega⟩
  · exact MeetsO.of_meets (alg1ResetCopyHdr_meets (by omega)
      (hpC.get (n := "alg1ResetCopyHdr") (b := fun _ => alg1ResetCopyHdr) (by simp [alg1CopyMod])))
      ⟨60, fun _ => by dsimp only; omega⟩
  · exact MeetsO.of_meets (alg1FreeCopyHdr_meets hw
      (hpC.get (n := "alg1FreeCopyHdr") (b := fun _ => alg1FreeCopyHdr) (by simp [alg1CopyMod])))
      ⟨300, fun _ => by dsimp only; omega⟩
  · exact alg1ClearCopyState_meetsO
      (hpC.get (n := "alg1ClearCopyState")
        (b := fun idx => alg1ClearCopyState (idx "bipBaseGetEnds")) (by simp [alg1CopyMod]))
      hBEnds

end Sec3

end Vizing
