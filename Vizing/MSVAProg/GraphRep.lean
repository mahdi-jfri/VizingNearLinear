module

public import Vizing.MSVA.MSVA
public import Vizing.MSVA.MSVAInv
public import Vizing.Graph.IncidenceProg
public import WordRAM.Sep.Tactic

/-!
# Memory Representation Bridges for the WordRAM MSVA Programs

This file defines the shared memory-representation maps and pure bridge lemmas connecting the
mathematical MSVA models on `EdgeGraph.ofEdgeList es hloop` (`Vizing/MSVA/`) to the WordRAM arrays
used throughout `Vizing/MSVAProg/`:

* `GraphInc es head next`: forward-star incidence-list invariant (`ppChain next (2*m) (head.getD u 0)`)
  produced directly by `incBuildRun` (`Vizing/Graph/IncidenceProg.lean`), together with exact
  bijection and degree bridges to `(EdgeGraph.ofEdgeList es hloop).incident u`.
* `colList φ`: `m`-word color array encoding `φ : Fin m → Option ℕ` (`0` = `none`, `c` = `some c`),
  with exact update, `shift`, and `unshift` (`shift _ C.reverse`) list equations.
* `visVList` / `visEList`: `n`-word and `m`-word visited arrays encoding `Option ℕ` as `0` (`none`)
  or `j + 1` (`some j`), with `List.replicate _ 0` for all-`none` and update lemmas.
* `finPad cap xs`: `xs.map Fin.val` padded with zeros to length `cap`.
* `otherEnd_ofEdgeList`: endpoint formula matching `EdgeGraph.otherEnd` on `EdgeGraph.ofEdgeList`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.MSVA

namespace Vizing.MSVAProg

/-! ### Forward-star incidence lists (`GraphInc`) -/

/-- Forward-star incidence-list representation of the full edge list `es` (`m = es.length`),
matching the output of `incBuild` on `sub = List.range es.length` with `nextLen = 2 * es.length`. -/
structure GraphInc {n : ℕ} (es : List (Fin n × Fin n)) (head next : List ℕ) : Prop where
  head_len : head.length = n
  next_len : next.length = 2 * es.length
  head_le : ∀ u < n, head.getD u 0 ≤ 2 * es.length
  next_dec : ∀ j < 2 * es.length, next.getD j 0 ≤ j
  chain_eq : ∀ u < n,
    ppChain next (2 * es.length) (head.getD u 0) =
      halfBucket es (List.range es.length) (2 * es.length) u

theorem GraphInc.of_incHalfInv {n : ℕ} {es : List (Fin n × Fin n)} {st : IncState}
    (hinv : IncHalfInv es (List.range es.length) (2 * es.length) (2 * es.length) st) :
    GraphInc es st.head st.next where
  head_len := hinv.head_len
  next_len := hinv.next_len
  head_le := hinv.head_le
  next_dec := hinv.next_dec
  chain_eq := hinv.chain_eq

/-- For a strictly decreasing `next` list, `ppChain next f p` is independent of `f` once `p ≤ f`. -/
theorem ppChain_fuel_indep {next : List ℕ} {bound : ℕ}
    (hdec : ∀ j < bound, next.getD j 0 ≤ j) :
    ∀ {p f₁ f₂ : ℕ}, p ≤ bound → p ≤ f₁ → p ≤ f₂ →
      ppChain next f₁ p = ppChain next f₂ p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro f₁ f₂ hpb hf₁ hf₂
    cases p with
    | zero =>
      cases f₁ <;> cases f₂ <;> rfl
    | succ q =>
      obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
      obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
      simp only [ppChain]
      congr 1
      have hq : next.getD q 0 ≤ q := hdec q (by omega)
      exact ih (next.getD q 0) (by omega) (by omega) (by omega) (by omega)

/-- Exact tail unfolding of `ppChain`: for `1 ≤ p ≤ bound` and `next` strictly decreasing,
`ppChain next bound p = (p - 1) :: ppChain next bound (next.getD (p - 1) 0)`. -/
theorem ppChain_unfold {next : List ℕ} {bound p : ℕ}
    (hdec : ∀ j < bound, next.getD j 0 ≤ j) (hp1 : 1 ≤ p) (hpb : p ≤ bound) :
    ppChain next bound p = (p - 1) :: ppChain next bound (next.getD (p - 1) 0) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bound ≠ 0)
  simp only [ppChain]
  congr 1
  have hq : next.getD q 0 ≤ q := hdec q (by omega)
  exact ppChain_fuel_indep hdec (by omega) (by omega) (by omega)

theorem ppChain_zero (next : List ℕ) (bound : ℕ) : ppChain next bound 0 = [] := by
  cases bound <;> rfl

theorem ppChain_mem_lt {next : List ℕ} {bound : ℕ}
    (hdec : ∀ j < bound, next.getD j 0 ≤ j) :
    ∀ {p h : ℕ}, p ≤ bound → h ∈ ppChain next bound p → h < p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro h hpb hmem
    cases p with
    | zero => rw [ppChain_zero] at hmem; simp at hmem
    | succ q =>
      rw [ppChain_unfold hdec (by omega) hpb, List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · omega
      · have hq : next.getD q 0 ≤ q := hdec q (by omega)
        have hlt := ih (next.getD q 0) (by omega) (by omega) htail
        omega

/-! ### Bridges between `halfBucket` and `EdgeGraph.ofEdgeList` -/

theorem halfEnd_range_eq {n : ℕ} (es : List (Fin n × Fin n)) {h : ℕ} (hh : h < 2 * es.length) :
    halfEnd es (List.range es.length) h =
      if h % 2 = 0 then (es[h / 2]'(by omega)).1.val else (es[h / 2]'(by omega)).2.val := by
  have hk : h / 2 < (List.range es.length).length := by simp; omega
  have hsub : (List.range es.length)[h / 2]'hk = h / 2 := List.getElem_range hk
  have he : h / 2 < es.length := by omega
  simp only [halfEnd, List.getElem?_eq_getElem hk, hsub, List.getElem?_eq_getElem he]

theorem mem_halfBucket_range_iff {n : ℕ} (es : List (Fin n × Fin n)) (u h : ℕ) :
    h ∈ halfBucket es (List.range es.length) (2 * es.length) u ↔
      ∃ hh : h < 2 * es.length,
        (if h % 2 = 0 then (es[h / 2]'(by omega)).1.val else (es[h / 2]'(by omega)).2.val) = u := by
  simp only [halfBucket, List.mem_reverse, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hh, heq⟩
    exact ⟨hh, by rwa [← halfEnd_range_eq es hh]⟩
  · rintro ⟨hh, heq⟩
    exact ⟨hh, by rwa [halfEnd_range_eq es hh]⟩

theorem halfBucket_range_nodup {n : ℕ} (es : List (Fin n × Fin n)) (u : ℕ) :
    (halfBucket es (List.range es.length) (2 * es.length) u).Nodup := by
  unfold halfBucket
  exact List.nodup_reverse.mpr (List.Nodup.filter _ List.nodup_range)

theorem mem_ends_ofEdgeList_iff {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (e : Fin es.length) (u : Fin n) :
    u ∈ (EdgeGraph.ofEdgeList es hloop).ends e ↔ (es[e.val]).1 = u ∨ (es[e.val]).2 = u := by
  simp only [EdgeGraph.ofEdgeList, Sym2.mem_iff, List.get_eq_getElem]
  tauto

theorem mem_halfBucket_div2_mem_incident {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    {u : Fin n} {h : ℕ} (hh : h ∈ halfBucket es (List.range es.length) (2 * es.length) u.val) :
    ∃ he : h / 2 < es.length,
      (⟨h / 2, he⟩ : Fin es.length) ∈ (EdgeGraph.ofEdgeList es hloop).incident u := by
  obtain ⟨hlt, heq⟩ := (mem_halfBucket_range_iff es u.val h).mp hh
  refine ⟨by omega, EdgeGraph.mem_incident.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [mem_ends_ofEdgeList_iff]
  split_ifs at heq
  · left; exact Fin.ext heq
  · right; exact Fin.ext heq

theorem exists_mem_halfBucket_of_mem_incident {n : ℕ} {es : List (Fin n × Fin n)}
    (hloop : IsLoopless es) {u : Fin n} {e : Fin es.length}
    (he : e ∈ (EdgeGraph.ofEdgeList es hloop).incident u) :
    ∃ h ∈ halfBucket es (List.range es.length) (2 * es.length) u.val, h / 2 = e.val := by
  have hu := (EdgeGraph.mem_incident.mp he).2
  rw [mem_ends_ofEdgeList_iff] at hu
  rcases hu with h1 | h2
  · refine ⟨2 * e.val, (mem_halfBucket_range_iff es u.val (2 * e.val)).mpr ⟨by omega, ?_⟩, by omega⟩
    have hdiv : (2 * e.val) / 2 = e.val := by omega
    have hmod : (2 * e.val) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte, hdiv, h1]
  · refine ⟨2 * e.val + 1, (mem_halfBucket_range_iff es u.val (2 * e.val + 1)).mpr ⟨by omega, ?_⟩,
      by omega⟩
    have hdiv : (2 * e.val + 1) / 2 = e.val := by omega
    have hmod : (2 * e.val + 1) % 2 = 1 := by omega
    simp only [hmod, one_ne_zero, ↓reduceIte, hdiv, h2]

theorem halfBucket_div2_inj {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    {u : Fin n} {h₁ h₂ : ℕ}
    (hh₁ : h₁ ∈ halfBucket es (List.range es.length) (2 * es.length) u.val)
    (hh₂ : h₂ ∈ halfBucket es (List.range es.length) (2 * es.length) u.val)
    (hdiv : h₁ / 2 = h₂ / 2) : h₁ = h₂ := by
  obtain ⟨hlt₁, heq₁⟩ := (mem_halfBucket_range_iff es u.val h₁).mp hh₁
  obtain ⟨hlt₂, heq₂⟩ := (mem_halfBucket_range_iff es u.val h₂).mp hh₂
  have hne : (es[h₁ / 2]'(by omega)).1 ≠ (es[h₁ / 2]'(by omega)).2 :=
    hloop (es[h₁ / 2]'(by omega)) (List.getElem_mem _)
  by_cases hp₁ : h₁ % 2 = 0 <;> by_cases hp₂ : h₂ % 2 = 0
  · omega
  · simp only [hp₁, ↓reduceIte] at heq₁
    simp only [hp₂, ↓reduceIte] at heq₂
    have heq₂' : (es[h₁ / 2]'(by omega)).2.val = u.val := by simp only [hdiv]; exact heq₂
    exact absurd (Fin.ext (heq₁.trans heq₂'.symm)) hne
  · simp only [hp₁, ↓reduceIte] at heq₁
    simp only [hp₂, ↓reduceIte] at heq₂
    have heq₂' : (es[h₁ / 2]'(by omega)).1.val = u.val := by simp only [hdiv]; exact heq₂
    exact absurd (Fin.ext (heq₂'.trans heq₁.symm)) hne
  · omega

theorem halfBucket_range_length_eq_deg {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (u : Fin n) :
    (halfBucket es (List.range es.length) (2 * es.length) u.val).length =
      (EdgeGraph.ofEdgeList es hloop).deg u := by
  set L := halfBucket es (List.range es.length) (2 * es.length) u.val
  have hnd : L.Nodup := halfBucket_range_nodup es u.val
  rw [← List.toFinset_card_of_nodup hnd, EdgeGraph.deg]
  refine Finset.card_bij (fun h hh => ⟨h / 2, by
      have := ((mem_halfBucket_range_iff es u.val h).mp (List.mem_toFinset.mp hh)).1; omega⟩)
    (fun h hh => ?_) (fun h₁ hh₁ h₂ hh₂ heq => ?_) (fun e he => ?_)
  · obtain ⟨_, hinc⟩ := mem_halfBucket_div2_mem_incident hloop (List.mem_toFinset.mp hh)
    exact hinc
  · exact halfBucket_div2_inj hloop (List.mem_toFinset.mp hh₁) (List.mem_toFinset.mp hh₂)
      (congrArg Fin.val heq)
  · obtain ⟨h, hh, hdiv⟩ := exists_mem_halfBucket_of_mem_incident hloop he
    exact ⟨h, List.mem_toFinset.mpr hh, Fin.ext hdiv⟩

theorem GraphInc.chain_length_eq_deg {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    {head next : List ℕ} (hG : GraphInc es head next) (u : Fin n) :
    (ppChain next (2 * es.length) (head.getD u.val 0)).length =
      (EdgeGraph.ofEdgeList es hloop).deg u := by
  rw [hG.chain_eq u.val u.isLt]
  exact halfBucket_range_length_eq_deg hloop u

theorem GraphInc.mem_chain_iff {n : ℕ} {es : List (Fin n × Fin n)}
    {head next : List ℕ} (hG : GraphInc es head next) {u : Fin n} (h : ℕ) :
    h ∈ ppChain next (2 * es.length) (head.getD u.val 0) ↔
      ∃ hh : h < 2 * es.length,
        (if h % 2 = 0 then (es[h / 2]'(by omega)).1.val else (es[h / 2]'(by omega)).2.val) = u.val := by
  rw [hG.chain_eq u.val u.isLt, mem_halfBucket_range_iff]

/-! ### `otherEnd` on `EdgeGraph.ofEdgeList` -/

theorem otherEnd_ofEdgeList {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    {e : Fin es.length} {u : Fin n} (hu : u ∈ (EdgeGraph.ofEdgeList es hloop).ends e) :
    ((EdgeGraph.ofEdgeList es hloop).otherEnd hu).val =
      if (es[e.val]).1.val = u.val then (es[e.val]).2.val else (es[e.val]).1.val := by
  set G := EdgeGraph.ofEdgeList es hloop
  have hends : G.ends e = s((es[e.val]).1, (es[e.val]).2) := by
    simp [G, EdgeGraph.ofEdgeList]
  have hne : (es[e.val]).1 ≠ (es[e.val]).2 := hloop _ (List.getElem_mem _)
  by_cases h1 : (es[e.val]).1.val = u.val
  · simp only [h1, ↓reduceIte]
    have h1' : (es[e.val]).1 = u := Fin.ext h1
    have hEq := G.otherEnd_eq_of_ends_eq hu (by rw [hends, h1'])
    exact congrArg Fin.val hEq
  · simp only [h1, ↓reduceIte]
    have h2' : (es[e.val]).2 = u := by
      rw [mem_ends_ofEdgeList_iff] at hu
      rcases hu with ha | hb
      · exact absurd (congrArg Fin.val ha) h1
      · exact hb
    have hEq := G.otherEnd_eq_of_ends_eq hu (by rw [hends, h2', Sym2.eq_swap])
    exact congrArg Fin.val hEq

/-! ### Coloring array `colList` -/

/-- The `m`-word color array encoding `φ : Fin m → Option ℕ` (`0` = `none`, `c` = `some c`). -/
def colList {m : ℕ} (φ : Fin m → Option ℕ) : List ℕ :=
  List.ofFn fun e => (φ e).getD 0

@[simp, sep_len] theorem length_colList {m : ℕ} (φ : Fin m → Option ℕ) :
    (colList φ).length = m := by
  simp [colList]

theorem colList_getElem {m : ℕ} (φ : Fin m → Option ℕ) {i : ℕ} (hi : i < m)
    {h : i < (colList φ).length} :
    (colList φ)[i]'h = (φ ⟨i, hi⟩).getD 0 := by
  simp [colList]

theorem colList_getD {m : ℕ} (φ : Fin m → Option ℕ) {i : ℕ} (hi : i < m) :
    (colList φ).getD i 0 = (φ ⟨i, hi⟩).getD 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), colList_getElem φ hi]

theorem colList_getElem_eq_zero_iff {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {κ : ℕ} {φ : Fin es.length → Option ℕ}
    (hφ : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ φ) {e : Fin es.length} :
    (colList φ)[e.val]'(by simp) = 0 ↔ φ e = none := by
  rw [colList_getElem φ e.isLt]
  cases hc : φ e with
  | none => simp
  | some c =>
    have h1 : 1 ≤ c := (hφ.1 e (Finset.mem_univ _) c hc).1
    simp; omega

theorem colList_getElem_eq_pos_iff {m : ℕ} {φ : Fin m → Option ℕ} {e : Fin m}
    {c : ℕ} (hc1 : 1 ≤ c) :
    (colList φ)[e.val]'(by simp) = c ↔ φ e = some c := by
  rw [colList_getElem φ e.isLt]
  cases hv : φ e with
  | none => simp; omega
  | some c' => simp

theorem colList_le_kappa {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {κ : ℕ} {φ : Fin es.length → Option ℕ}
    (hφ : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ φ)
    {i : ℕ} (hi : i < es.length) :
    (colList φ)[i]'(by simp [hi]) ≤ κ := by
  rw [colList_getElem φ hi]
  cases hv : φ ⟨i, hi⟩ with
  | none => simp
  | some c => exact (hφ.1 ⟨i, hi⟩ (Finset.mem_univ _) c hv).2

theorem colList_set_eq_update {m : ℕ} (φ : Fin m → Option ℕ) (e : Fin m) (c : ℕ) :
    (colList φ).set e.val c =
      colList (Function.update φ e (if c = 0 then none else some c)) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have him : i < m := by simpa [length_colList] using hi₂
  rw [List.getElem_set, colList_getElem _ him, colList_getElem _ him]
  by_cases h : e.val = i
  · subst h
    simp only [↓reduceIte, Function.update_self]
    split_ifs with h0
    · exact h0
    · rfl
  · have hne : (⟨i, him⟩ : Fin m) ≠ e := fun heq => h (congrArg Fin.val heq).symm
    simp only [h, ↓reduceIte, Function.update_of_ne hne]

/-- Partial prefix of shifting `φ` along `C`: copies `C[i + 1]` onto `C[i]` for `i < k`. -/
def shiftPrefix {m : ℕ} (φ : Fin m → Option ℕ) (C : List (Fin m)) (k : ℕ) : Fin m → Option ℕ :=
  (List.range k).foldl
    (fun ψ i => match C[i]?, C[i + 1]? with
      | some e₁, some e₂ => Function.update ψ e₁ (ψ e₂)
      | _, _ => ψ)
    φ

theorem shiftPrefix_zero {m : ℕ} (φ : Fin m → Option ℕ) (C : List (Fin m)) :
    shiftPrefix φ C 0 = φ := rfl

theorem shiftPrefix_succ {m : ℕ} (φ : Fin m → Option ℕ) (C : List (Fin m)) {k : ℕ}
    (hk : k + 1 < C.length) :
    shiftPrefix φ C (k + 1) =
      Function.update (shiftPrefix φ C k) C[k] (shiftPrefix φ C k C[k + 1]) := by
  unfold shiftPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [hk, show k < C.length by omega]

/-- For a duplicate-free list `C`, `shiftPrefix φ C k` shifts entries `0 .. k - 1` and leaves
all other entries unchanged. -/
theorem shiftPrefix_apply {m : ℕ} (φ : Fin m → Option ℕ) {C : List (Fin m)} (hnd : C.Nodup) :
    ∀ {k : ℕ} (hk : k < C.length), ∀ e : Fin m,
      shiftPrefix φ C k e =
        if h : ∃ i, ∃ hi : i < k, C[i]'(by omega) = e then
          φ (C[h.choose + 1]'(by have := h.choose_spec.choose; omega))
        else φ e := by
  intro k
  induction k with
  | zero =>
    intro _ e
    simp [shiftPrefix]
  | succ k ih =>
    intro hk e
    rw [shiftPrefix_succ φ C hk]
    have hih := ih (by omega)
    have hCkp1 : shiftPrefix φ C k C[k + 1] = φ C[k + 1] := by
      rw [hih C[k + 1]]
      split_ifs with hex
      · exfalso
        obtain ⟨i, hi, heq⟩ := hex
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hfin := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k + 1, hk⟩) heq
        have := congrArg Fin.val hfin; dsimp at this; omega
      · rfl
    rw [hCkp1]
    by_cases hek : e = C[k]
    · subst hek
      rw [Function.update_self]
      have hex : ∃ i, ∃ hi : i < k + 1, C[i]'(by omega) = C[k] := ⟨k, by omega, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin := hinj (a₁ := ⟨hex.choose, by have := hex.choose_spec.choose; omega⟩)
        (a₂ := ⟨k, by omega⟩) hex.choose_spec.choose_spec
      have hch : hex.choose = k := congrArg Fin.val hfin
      simp only [hch]
    · rw [Function.update_of_ne hek, hih e]
      by_cases hex : ∃ i, ∃ hi : i < k, C[i]'(by omega) = e
      · have hex' : ∃ i, ∃ hi : i < k + 1, C[i]'(by omega) = e :=
          ⟨hex.choose, by have := hex.choose_spec.choose; omega, hex.choose_spec.choose_spec⟩
        rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hex')]
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hfin := hinj (a₁ := ⟨hex.choose, by have := hex.choose_spec.choose; omega⟩)
          (a₂ := ⟨hex'.choose, by have := hex'.choose_spec.choose; omega⟩)
          (hex.choose_spec.choose_spec.trans hex'.choose_spec.choose_spec.symm)
        have hch : hex.choose = hex'.choose := congrArg Fin.val hfin
        simp only [hch]
      · have hnot' : ¬ ∃ i, ∃ hi : i < k + 1, C[i]'(by omega) = e := by
          rintro ⟨i, hi, heq⟩
          by_cases hik : i = k
          · subst hik; exact hek heq.symm
          · exact hex ⟨i, by omega, heq⟩
        rw [dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hnot')]

/-- Finishing `shiftPrefix` at `k = C.length - 1` and setting `C[C.length - 1]` to `none` produces
the exact `Vizing.MSVA.shift φ C`. -/
theorem shiftPrefix_finish {m : ℕ} (φ : Fin m → Option ℕ) {C : List (Fin m)}
    (hne : C ≠ []) (hnd : C.Nodup) :
    Function.update (shiftPrefix φ C (C.length - 1))
      (C[C.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)) none =
      shift φ C := by
  funext e
  have hlen : 0 < C.length := List.length_pos_iff.mpr hne
  by_cases hlast : e = C[C.length - 1]'(by omega)
  · subst hlast
    rw [Function.update_self]
    have hgl : C[C.length - 1]'(by omega) = C.getLast hne := (List.getLast_eq_getElem hne).symm
    rw [hgl, shift_getLast hnd hne]
  · rw [Function.update_of_ne hlast, shiftPrefix_apply φ hnd (by omega) e]
    by_cases heC : e ∈ C
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heC
      have hlt : i + 1 < C.length := by
        by_contra hge
        have : i = C.length - 1 := by omega
        subst this; exact hlast rfl
      have hex : ∃ j, ∃ hj : j < C.length - 1, C[j]'(by omega) = C[i] := ⟨i, by omega, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex), shift_getElem_of_lt hnd hlt]
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin := hinj (a₁ := ⟨hex.choose, by have := hex.choose_spec.choose; omega⟩)
        (a₂ := ⟨i, hi⟩) hex.choose_spec.choose_spec
      have hch : hex.choose = i := congrArg Fin.val hfin
      simp only [hch]
    · have hnot : ¬ ∃ j, ∃ hj : j < C.length - 1, C[j]'(by omega) = e := by
        rintro ⟨j, hj, rfl⟩; exact heC (List.getElem_mem _)
      rw [dite_eq_right_of_eq_false (eq_false hnot), shift_of_not_mem heC]

/-- Unshift prefix: copies `C[C.length - 2 - k]` onto `C[C.length - 1 - k]` for `k < t`, matching
`shiftPrefix φ C.reverse t`. -/
theorem shiftPrefix_reverse_succ {m : ℕ} (φ : Fin m → Option ℕ) {C : List (Fin m)}
    {t : ℕ} (ht : t + 1 < C.length) :
    shiftPrefix φ C.reverse (t + 1) =
      Function.update (shiftPrefix φ C.reverse t)
        (C[C.length - 1 - t]'(by omega))
        (shiftPrefix φ C.reverse t (C[C.length - 2 - t]'(by omega))) := by
  have ht' : t + 1 < C.reverse.length := by simp; omega
  rw [shiftPrefix_succ φ C.reverse ht']
  have h1 : C.reverse[t]'(by simp; omega) = C[C.length - 1 - t]'(by omega) := by
    rw [List.getElem_reverse]
  have h2 : C.reverse[t + 1]'ht' = C[C.length - 2 - t]'(by omega) := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [h1, h2]

theorem shiftPrefix_reverse_finish {m : ℕ} (φ : Fin m → Option ℕ) {C : List (Fin m)}
    (hne : C ≠ []) (hnd : C.Nodup) :
    Function.update (shiftPrefix φ C.reverse (C.length - 1))
      (C[0]'(List.length_pos_iff.mpr hne)) none =
      shift φ C.reverse := by
  have hne' : C.reverse ≠ [] := by simp [hne]
  have hnd' : C.reverse.Nodup := List.nodup_reverse.mpr hnd
  have h := shiftPrefix_finish φ hne' hnd'
  have hlen : C.reverse.length = C.length := List.length_reverse
  have hpos : 0 < C.length := List.length_pos_iff.mpr hne
  have h0 : C.reverse[C.reverse.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne') Nat.one_pos) =
      C[0]'hpos := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [h0, hlen] at h
  exact h

/-! ### Rolling back `tailChain` one step at a time -/

/-- Unshifting `P` then `F` equals shifting by `(chainSum F P).reverse`. -/
theorem shift_chainSum_reverse {m : ℕ} {φ : Fin m → Option ℕ} {F P : List (Fin m)}
    (hFne : F ≠ []) (hPne : P ≠ []) (hFnd : F.Nodup) (hPnd : P.Nodup)
    (hlink : chainEnd F hFne = chainStart P hPne)
    (hdisj : ∀ e' ∈ F, e' ∈ P → e' = chainEnd F hFne)
    (hnone : φ (chainEnd P hPne) = none) :
    shift (shift φ P.reverse) F.reverse = shift φ (chainSum F P).reverse := by
  have hsum_ne : chainSum F P ≠ [] := chainSum_ne_nil hFne
  have hsum_nd : (chainSum F P).Nodup := by
    rw [chainSum, List.nodup_append]
    refine ⟨hFnd, hPnd.tail, fun a ha b hb hab => ?_⟩
    subst hab
    have haP : a ∈ P := List.mem_of_mem_tail hb
    have haEnd := hdisj a ha haP
    rw [hlink] at haEnd
    cases P with
    | nil => exact absurd rfl hPne
    | cons p0 pt =>
      simp only [chainStart, List.head_cons] at haEnd
      rw [List.nodup_cons] at hPnd
      exact hPnd.1 (haEnd ▸ hb)
  let ψ := shift (shift φ P.reverse) F.reverse
  have hnone_P : (shift φ P.reverse) (chainStart P hPne) = none := by
    have hgl : P.reverse.getLast (by simp [hPne]) = chainStart P hPne := by
      rw [List.getLast_reverse]; rfl
    rw [← hgl]
    exact shift_getLast (List.nodup_reverse.mpr hPnd) (by simp [hPne])
  have hnone_F : (shift φ P.reverse) (chainEnd F hFne) = none := hlink ▸ hnone_P
  have hback_F : shift ψ F = shift φ P.reverse := by
    dsimp only [ψ]
    have hFrev_ne : F.reverse ≠ [] := by simp [hFne]
    have hFrev_start : (shift φ P.reverse) (chainStart F.reverse hFrev_ne) = none := by
      have : chainStart F.reverse hFrev_ne = chainEnd F hFne := by
        simp [chainStart, chainEnd, List.head_reverse]
      rwa [this]
    have := shift_reverse_shift (φ := shift φ P.reverse) (List.nodup_reverse.mpr hFnd) hFrev_ne hFrev_start
    simpa [List.reverse_reverse] using this
  have hback_P : shift (shift ψ F) P = φ := by
    rw [hback_F]
    have hPrev_ne : P.reverse ≠ [] := by simp [hPne]
    have hPrev_start : φ (chainStart P.reverse hPrev_ne) = none := by
      have : chainStart P.reverse hPrev_ne = chainEnd P hPne := by
        simp [chainStart, chainEnd, List.head_reverse]
      rwa [this]
    have := shift_reverse_shift (φ := φ) (List.nodup_reverse.mpr hPnd) hPrev_ne hPrev_start
    simpa [List.reverse_reverse] using this
  have hback_sum : shift ψ (chainSum F P) = φ := by
    rw [← shift_chainSum hFnd hPnd hFne hPne hlink hdisj, hback_P]
  have hψ_start : ψ (chainStart (chainSum F P) hsum_ne) = none := by
    rw [chainStart_chainSum hFne]
    dsimp only [ψ]
    have hgl : F.reverse.getLast (by simp [hFne]) = chainStart F hFne := by
      rw [List.getLast_reverse]; rfl
    rw [← hgl]
    exact shift_getLast (List.nodup_reverse.mpr hFnd) (by simp [hFne])
  have hinv := shift_reverse_shift (φ := ψ) hsum_nd hsum_ne hψ_start
  rw [hback_sum] at hinv
  exact hinv.symm

/-! ### Visited arrays `visVList` and `visEList` -/

/-- `n`-word array encoding `visV : Fin n → Option ℕ` (`none ↦ 0`, `some j ↦ j + 1`). -/
def visVList {n : ℕ} (visV : Fin n → Option ℕ) : List ℕ :=
  List.ofFn fun v => match visV v with | none => 0 | some j => j + 1

/-- `m`-word array encoding `visE : Fin m → Option ℕ` (`none ↦ 0`, `some j ↦ j + 1`). -/
def visEList {m : ℕ} (visE : Fin m → Option ℕ) : List ℕ :=
  List.ofFn fun e => match visE e with | none => 0 | some j => j + 1

@[simp, sep_len] theorem length_visVList {n : ℕ} (visV : Fin n → Option ℕ) :
    (visVList visV).length = n := by
  simp [visVList]

@[simp, sep_len] theorem length_visEList {m : ℕ} (visE : Fin m → Option ℕ) :
    (visEList visE).length = m := by
  simp [visEList]

theorem visVList_getElem {n : ℕ} (visV : Fin n → Option ℕ) {i : ℕ} (hi : i < n) :
    (visVList visV)[i]'(by simp [hi]) = match visV ⟨i, hi⟩ with | none => 0 | some j => j + 1 := by
  simp [visVList]

theorem visEList_getElem {m : ℕ} (visE : Fin m → Option ℕ) {i : ℕ} (hi : i < m) :
    (visEList visE)[i]'(by simp [hi]) = match visE ⟨i, hi⟩ with | none => 0 | some j => j + 1 := by
  simp [visEList]

theorem visVList_none (n : ℕ) :
    visVList (fun _ : Fin n => (none : Option ℕ)) = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp [visVList]

theorem visEList_none (m : ℕ) :
    visEList (fun _ : Fin m => (none : Option ℕ)) = List.replicate m 0 := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp [visEList]

theorem visVList_set_eq_update {n : ℕ} (visV : Fin n → Option ℕ) (v : Fin n) (val : ℕ) :
    (visVList visV).set v.val val =
      visVList (Function.update visV v (if val = 0 then none else some (val - 1))) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hin : i < n := by simpa [length_visVList] using hi₂
  rw [List.getElem_set, visVList_getElem _ hin, visVList_getElem _ hin]
  by_cases h : v.val = i
  · subst h
    simp only [↓reduceIte, Function.update_self]
    split_ifs with h0
    · exact h0
    · exact (Nat.sub_add_cancel (by omega : 1 ≤ val)).symm
  · have hne : (⟨i, hin⟩ : Fin n) ≠ v := fun heq => h (congrArg Fin.val heq).symm
    simp only [h, ↓reduceIte, Function.update_of_ne hne]

theorem visEList_set_eq_update {m : ℕ} (visE : Fin m → Option ℕ) (e : Fin m) (val : ℕ) :
    (visEList visE).set e.val val =
      visEList (Function.update visE e (if val = 0 then none else some (val - 1))) :=
  visVList_set_eq_update visE e val

/-! ### Padded `Fin m` edge buffer `finPad` -/

/-- Edge list `xs : List (Fin m)` encoded as natural numbers and padded with zeros to `cap`. -/
def finPad {m : ℕ} (cap : ℕ) (xs : List (Fin m)) : List ℕ :=
  padZeros (xs.map Fin.val) cap

@[simp, sep_len] theorem length_finPad {m : ℕ} {cap : ℕ} {xs : List (Fin m)}
    (h : xs.length ≤ cap) : (finPad cap xs).length = cap := by
  unfold finPad
  exact length_padZeros (by simp [h])

theorem finPad_nil {m : ℕ} (cap : ℕ) : finPad (m := m) cap [] = List.replicate cap 0 := by
  simp [finPad, padZeros]

theorem finPad_getElem {m : ℕ} {cap : ℕ} {xs : List (Fin m)} {i : ℕ}
    (hi : i < xs.length) (h : i < (finPad cap xs).length) :
    (finPad cap xs)[i] = (xs[i]).val := by
  unfold finPad
  rw [padZeros_getElem (by simp [hi]) h]
  simp

theorem finPad_set_append {m : ℕ} {cap : ℕ} {xs : List (Fin m)} {e : Fin m}
    (h : xs.length < cap) :
    (finPad cap xs).set xs.length e.val = finPad cap (xs ++ [e]) := by
  unfold finPad
  have h1 := padZeros_set_append (xs := xs.map Fin.val) (cap := cap) (u := e.val) (by simp [h])
  simpa only [List.length_map, List.map_append, List.map_singleton] using h1

end Vizing.MSVAProg
