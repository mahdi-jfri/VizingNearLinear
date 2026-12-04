module

public import Vizing.ConstructUFans.UpdatePath

/-!
# Alternating-path truncation and `vizingAt` lemmas (Section 7.2)

This file proves the graph-coloring and alternating-path lemmas used in the invariant proofs
of `Update-Path` (Algorithm 5) and `Reduce-U-Edges` (Section 7.2):

* Lookup specifications for `findFanOfEdge` and `findFanOfVertex`.
* Alternating-path prefix uniqueness (`eq_take_of_isMaxAltPathFrom`), prefix truncation upon
  uncoloring an edge (`isMaxAltPathFrom_take_update_none`), and internal-vertex exclusion for
  vertices missing `α` (`not_mem_walkVertices_internal_of_miss`).
* Exact edge-change and uncolored-edge-count lemmas for `G.vizing`, and full specifications of
  `vizingAt` in both the first-edge-truncated (`m = 0`, `build-ufans.tex:156–158`; see
  `corrections/paper.md`, "`Update-Path`, Case 1") and normal (`m > 0`) regimes.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-! ### Lookup helpers -/

theorem findFanOfEdge_eq_some_iff [DecidableEq E] {ℱ : Finset (VizingFan V E)}
    {pref : VizingFan V E → List E}
    (hdisj : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → Disjoint (pref F₁).toFinset (pref F₂).toFinset)
    {e : E} {F' : VizingFan V E} :
    findFanOfEdge ℱ pref e = some F' ↔ F' ∈ ℱ ∧ e ∈ pref F' := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ F ∈ ℱ, e ∈ pref F
    · simp only [findFanOfEdge, hex, ↓reduceDIte, Option.some.injEq] at h
      subst h; exact hex.choose_spec
    · simp only [findFanOfEdge, hex, ↓reduceDIte] at h
      simp at h
  · rintro ⟨hF', he⟩
    have hex : ∃ F ∈ ℱ, e ∈ pref F := ⟨F', hF', he⟩
    simp only [findFanOfEdge, hex, ↓reduceDIte, Option.some.injEq]
    obtain ⟨hcF, hce⟩ := hex.choose_spec
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ hcF _ hF' hne)
      (List.mem_toFinset.mpr hce) (List.mem_toFinset.mpr he)

theorem findFanOfEdge_eq_none_iff [DecidableEq E] {ℱ : Finset (VizingFan V E)}
    {pref : VizingFan V E → List E} {e : E} :
    findFanOfEdge ℱ pref e = none ↔ ∀ F' ∈ ℱ, e ∉ pref F' := by
  classical
  by_cases hex : ∃ F ∈ ℱ, e ∈ pref F
  · simp only [findFanOfEdge, hex, ↓reduceDIte, reduceCtorEq, false_iff]
    push Not; exact hex
  · simp only [findFanOfEdge, hex, ↓reduceDIte, true_iff]
    push Not at hex; exact hex

theorem findFanOfVertex_eq_some_iff [DecidableEq V] {ℱ : Finset (VizingFan V E)}
    (hdisj : FansVertexDisjoint ℱ) {y : V} {F' : VizingFan V E} :
    findFanOfVertex ℱ y = some F' ↔ F' ∈ ℱ ∧ y ∈ F'.vertexSet := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ F ∈ ℱ, y ∈ F.vertexSet
    · simp only [findFanOfVertex, hex, ↓reduceDIte, Option.some.injEq] at h
      subst h; exact hex.choose_spec
    · simp only [findFanOfVertex, hex, ↓reduceDIte] at h
      simp at h
  · rintro ⟨hF', hy⟩
    have hex : ∃ F ∈ ℱ, y ∈ F.vertexSet := ⟨F', hF', hy⟩
    simp only [findFanOfVertex, hex, ↓reduceDIte, Option.some.injEq]
    obtain ⟨hcF, hcy⟩ := hex.choose_spec
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj.disjoint_vertexSet hcF hF' hne) hcy hy

theorem findFanOfVertex_eq_none_iff [DecidableEq V] {ℱ : Finset (VizingFan V E)} {y : V} :
    findFanOfVertex ℱ y = none ↔ ∀ F' ∈ ℱ, y ∉ F'.vertexSet := by
  classical
  by_cases hex : ∃ F ∈ ℱ, y ∈ F.vertexSet
  · simp only [findFanOfVertex, hex, ↓reduceDIte, reduceCtorEq, false_iff]
    push Not; exact hex
  · simp only [findFanOfVertex, hex, ↓reduceDIte, true_iff]
    push Not at hex; exact hex

/-! ### `walkVerticesFrom` and `AltColors` helpers -/

theorem walkVerticesFrom_take [DecidableEq V] {G : EdgeGraph V E} {P : List E} {vs : List V}
    {u : V} (hw : G.WalkVertices P vs) (hhead : vs.head? = some u) {k : ℕ} (hk : k ≤ P.length) :
    walkVerticesFrom G u (P.take k) = vs.take (k + 1) := by
  have hwt := hw.take k hk
  have hht : (vs.take (k + 1)).head? = some u := by
    cases vs with
    | nil => exact absurd hw.1 (by simp)
    | cons a t => simpa using hhead
  exact walkVerticesFrom_eq_of_walkVertices hwt hht

theorem pathEnd_take [DecidableEq V] {G : EdgeGraph V E} {P : List E} {vs : List V}
    {u : V} (hw : G.WalkVertices P vs) (hhead : vs.head? = some u) {k : ℕ} (hk : k ≤ P.length) :
    pathEnd G u (P.take k) = vs[k]'(by rw [hw.1]; omega) := by
  have hwt := hw.take k hk
  have hht : (vs.take (k + 1)).head? = some u := by
    cases vs with
    | nil => exact absurd hw.1 (by simp)
    | cons a t => simpa using hhead
  have hne : vs.take (k + 1) ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    have hl := hw.1
    simp only [List.length_take, List.length_nil] at this
    omega
  have hlast : (vs.take (k + 1)).getLast? = some (vs[k]'(by rw [hw.1]; omega)) := by
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    congr 1
    have hl := hw.1
    simp only [List.getElem_take, List.length_take]
    congr 1; omega
  exact pathEnd_eq_of_walkVertices hwt hht hlast

theorem altColors_take {χ : E → Option ℕ} {c₁ c₂ : ℕ} {P : List E}
    (h : EdgeGraph.AltColors χ c₁ c₂ P) (k : ℕ) :
    EdgeGraph.AltColors χ c₁ c₂ (P.take k) := by
  intro i hi
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact h i (by omega)

theorem altColors_congr {χ₁ χ₂ : E → Option ℕ} {c₁ c₂ : ℕ} {P : List E}
    (h : EdgeGraph.AltColors χ₁ c₁ c₂ P) (heq : ∀ e ∈ P, χ₂ e = χ₁ e) :
    EdgeGraph.AltColors χ₂ c₁ c₂ P := by
  intro i hi
  rw [heq P[i] (List.getElem_mem hi)]
  exact h i hi

/-- **Prefix uniqueness for maximal alternating paths**: if `P'` is a maximal `{α, c}`-alternating
path starting at `u` with `α ∈ miss_χ(u)` and `PF` is a path starting at `u` whose edges alternate
`c, α, c, …` (with `c ≠ α`), then `PF` is a prefix of `P'` (`PF = P'.take PF.length`). -/
theorem eq_take_of_isMaxAltPathFrom [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α c : ℕ} {u y' z : V} {P' PF : List E}
    (hP' : G.IsMaxAltPathFrom κ χ α c u y' P')
    (hαu : α ∈ G.miss κ χ u)
    (hPF : G.IsPathFrom u z PF)
    (hAlt : EdgeGraph.AltColors χ c α PF) :
    PF.length ≤ P'.length ∧ PF = P'.take PF.length := by
  obtain ⟨vs', hw', hh', hl', _⟩ := hP'.1.1
  obtain ⟨vs, hw, hh, _, _⟩ := hPF
  have hvl' := hw'.1
  have hvl := hw.1
  have hAlt' : EdgeGraph.AltColors χ c α P' := by
    by_cases hnil : P' = []
    · subst hnil; exact EdgeGraph.AltColors.nil _ _ _
    · exact (hP'.first_altColors_of_miss hαu hnil).1
  have hind : ∀ k (hk : k ≤ PF.length),
      ∃ hk' : k ≤ P'.length, PF.take k = P'.take k ∧
        vs[k]'(by omega) = vs'[k]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Nat.zero_le _, rfl, ?_⟩
      cases vs with
      | nil => simp at hvl
      | cons a t =>
        cases vs' with
        | nil => simp at hvl'
        | cons a' t' =>
          simp only [List.head?_cons, Option.some.injEq] at hh hh'
          exact hh.trans hh'.symm
    | succ k ih =>
      intro hk1
      obtain ⟨hk', htake, hv_eq⟩ := ih (by omega)
      have hkPF : k < PF.length := by omega
      have hek := hw.2 k hkPF
      have hcol_k : χ PF[k] = some (if k % 2 = 0 then c else α) := hAlt k hkPF
      have hvk_mem : vs[k]'(by omega) ∈ G.ends PF[k] := by
        rw [hek.2]; exact Sym2.mem_mk_left _ _
      have hk_lt : k < P'.length := by
        by_contra hnot
        have hkeq : k = P'.length := by omega
        have hvs'_ne : vs' ≠ [] := by intro hnil; simp [hnil] at hvl'
        have hy' : vs'[k]'(by omega) = y' := by
          have hgl := List.getLast?_eq_some_getLast hvs'_ne
          rw [hl'] at hgl
          have h1 := Option.some.inj hgl.symm
          rw [List.getLast_eq_getElem] at h1
          convert h1 using 2; omega
        have hv_y' : vs[k]'(by omega) = y' := hv_eq.trans hy'
        by_cases hnil' : P' = []
        · have hk0 : k = 0 := by simp [hnil'] at hkeq; exact hkeq
          subst hk0
          simp only [Nat.zero_mod, ↓reduceIte] at hcol_k
          have hc_miss : c ∈ G.miss κ χ u := (hP'.2.1 hnil').2
          have hu_eq : vs[0]'(by omega) = u := by
            cases vs with
            | nil => simp at hvl
            | cons a t => simpa using hh
          exact (EdgeGraph.mem_miss.mp hc_miss).2 PF[0] hek.1 (hu_eq ▸ hvk_mem) hcol_k
        · have hkpos : 0 < k := by
            have := List.length_pos_iff.mpr hnil'; omega
          have hk1' : k - 1 < P'.length := by omega
          have hprev_step := hw'.2 (k - 1) hk1'
          have hprev_col := hAlt' (k - 1) hk1'
          have hy'_prev : y' ∈ G.ends (P'[k - 1]'hk1') := by
            rw [hprev_step.2, ← hy']
            have hidx : k - 1 + 1 = k := by omega
            simp only [hidx]; exact Sym2.mem_mk_right _ _
          rcases (hP'.2.2 hnil').2 with hαy | hcy
          · by_cases hpar : k % 2 = 0
            · have hodd : (k - 1) % 2 ≠ 0 := by omega
              simp only [hodd, ↓reduceIte] at hprev_col
              exact (EdgeGraph.mem_miss.mp hαy).2 _ hprev_step.1 hy'_prev hprev_col
            · simp only [hpar, ↓reduceIte] at hcol_k
              exact (EdgeGraph.mem_miss.mp hαy).2 _ hek.1 (hv_y' ▸ hvk_mem) hcol_k
          · by_cases hpar : k % 2 = 0
            · simp only [hpar, ↓reduceIte] at hcol_k
              exact (EdgeGraph.mem_miss.mp hcy).2 _ hek.1 (hv_y' ▸ hvk_mem) hcol_k
            · have heven : (k - 1) % 2 = 0 := by omega
              simp only [heven, ↓reduceIte] at hprev_col
              exact (EdgeGraph.mem_miss.mp hcy).2 _ hprev_step.1 hy'_prev hprev_col
      have hek' := hw'.2 k hk_lt
      have hcol_k' : χ P'[k] = some (if k % 2 = 0 then c else α) := hAlt' k hk_lt
      have hvk'_mem : vs'[k]'(by omega) ∈ G.ends P'[k] := by
        rw [hek'.2]; exact Sym2.mem_mk_left _ _
      have he_eq : PF[k] = P'[k] :=
        hχ.eq_of_mem_ends_color hek.1 hek'.1 (hv_eq ▸ hvk_mem) hvk'_mem hcol_k hcol_k'
      have hv_next : vs[k + 1]'(by omega) = vs'[k + 1]'(by omega) := by
        have h1 := hek.2
        have h2 := hek'.2
        rw [he_eq, hv_eq] at h1
        exact Sym2.congr_right.mp (h1.symm.trans h2)
      refine ⟨by omega, ?_, hv_next⟩
      rw [List.take_succ_eq_append_getElem hkPF, List.take_succ_eq_append_getElem hk_lt,
        htake, he_eq]
  obtain ⟨hlen, htake, _⟩ := hind PF.length le_rfl
  rw [List.take_length] at htake
  exact ⟨hlen, htake⟩

/-- Uncoloring `P[m]` (`m < P.length`) turns the prefix `P.take m` of a maximal `{α, c}`-path
starting at `u` (with `α ∈ miss_χ(u)`) into a maximal `{α, c}`-path from `u` to `vs[m]`. -/
theorem isMaxAltPathFrom_take_update_none [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α c : ℕ} {u y : V} {P : List E} {vs : List V}
    (hP : G.IsMaxAltPathFrom κ χ α c u y P)
    (hw : G.WalkVertices P vs) (hh : vs.head? = some u) (hnodup : vs.Nodup)
    (hαu : α ∈ G.miss κ χ u) {m : ℕ} (hm : m < P.length) :
    G.IsMaxAltPathFrom κ (Function.update χ P[m] none) α c u (vs[m]'(by rw [hw.1]; omega))
      (P.take m) := by
  have hvl := hw.1
  have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hAlt : EdgeGraph.AltColors χ c α P := (hP.first_altColors_of_miss hαu hP_ne).1
  have hpath : G.IsPathFrom u (vs[m]'(by omega)) (P.take m) := by
    refine ⟨vs.take (m + 1), hw.take m (by omega), ?_, ?_,
      hnodup.sublist (List.take_sublist _ _)⟩
    · cases vs with
      | nil => simp at hvl
      | cons a t => simpa using hh
    · have hne : vs.take (m + 1) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this
        omega
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      congr 1; simp only [List.getElem_take, List.length_take]; congr 1; omega
  have hPm_not_mem : P[m] ∉ P.take m := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    simp only [List.length_take, List.getElem_take] at hi heq
    have hinj := List.nodup_iff_injective_getElem.mp hP.1.1.nodup
    have hfin := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨m, hm⟩) heq
    have hval : i = m := by simpa using congrArg Fin.val hfin
    omega
  have hAlt_upd : EdgeGraph.AltColors (Function.update χ P[m] none) c α (P.take m) :=
    altColors_congr (altColors_take hAlt m) fun e he =>
      Function.update_of_ne (fun h : e = P[m] => hPm_not_mem (h ▸ he)) none χ
  have hαu' : α ∈ G.miss κ (Function.update χ P[m] none) u := by
    rw [EdgeGraph.mem_miss] at hαu ⊢
    refine ⟨hαu.1, fun e he hu hc => ?_⟩
    by_cases heq : e = P[m]
    · subst heq; simp at hc
    · rw [Function.update_of_ne heq] at hc
      exact hαu.2 e he hu hc
  have hcol_m : χ P[m] = some (if m % 2 = 0 then c else α) := hAlt m hm
  have hmiss_vm : (if m % 2 = 0 then c else α) ∈
      G.miss κ (Function.update χ P[m] none) (vs[m]'(by omega)) := by
    have hstep := hw.2 m hm
    have hvm_mem : vs[m]'(by omega) ∈ G.ends P[m] := by
      rw [hstep.2]; exact Sym2.mem_mk_left _ _
    rw [EdgeGraph.mem_miss]
    refine ⟨hχ.color_bounds hstep.1 hcol_m, fun e he hv hc => ?_⟩
    by_cases heq : e = P[m]
    · subst heq; simp at hc
    · rw [Function.update_of_ne heq] at hc
      exact heq (hχ.eq_of_mem_ends_color he hstep.1 hv hvm_mem hc hcol_m)
  refine ⟨⟨hpath, Or.inr hAlt_upd⟩, ?_, ?_⟩
  · intro hnil
    have hm0 : m = 0 := by
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at this
      omega
    subst hm0
    have hvs0 : vs[0]'(by omega) = u := by
      cases vs with
      | nil => simp at hvl
      | cons a t => simpa using hh
    simp only [Nat.zero_mod, ↓reduceIte, hvs0] at hmiss_vm
    exact ⟨hαu', hmiss_vm⟩
  · intro _
    refine ⟨Or.inl hαu', ?_⟩
    split_ifs at hmiss_vm
    · exact Or.inr hmiss_vm
    · exact Or.inl hmiss_vm

/-- A vertex `w` with `α ∈ miss_χ(w)` cannot appear as an internal vertex `vs[i]` (`0 < i < P.length`)
of any `{α, c}`-alternating path `P`. -/
theorem not_mem_walkVertices_internal_of_miss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {α c : ℕ} {P : List E} {vs : List V}
    (hw : G.WalkVertices P vs) (hAlt : EdgeGraph.AltColors χ c α P)
    {w : V} (hαw : α ∈ G.miss κ χ w) {i : ℕ} (hi0 : 0 < i) (hi : i < P.length) :
    vs[i]'(by rw [hw.1]; omega) ≠ w := by
  intro heq
  have hvl := hw.1
  by_cases hpar : i % 2 = 0
  · have hstep := hw.2 (i - 1) (by omega)
    have hcol := hAlt (i - 1) (by omega)
    have hodd : (i - 1) % 2 ≠ 0 := by omega
    simp only [hodd, ↓reduceIte] at hcol
    have hw_mem : w ∈ G.ends P[i - 1] := by
      rw [hstep.2, ← heq]
      have hidx : i - 1 + 1 = i := by omega
      simp only [hidx]; exact Sym2.mem_mk_right _ _
    exact (EdgeGraph.mem_miss.mp hαw).2 _ hstep.1 hw_mem hcol
  · have hstep := hw.2 i hi
    have hcol := hAlt i hi
    simp only [hpar, ↓reduceIte] at hcol
    have hw_mem : w ∈ G.ends P[i] := by
      rw [hstep.2, ← heq]; exact Sym2.mem_mk_left _ _
    exact (EdgeGraph.mem_miss.mp hαw).2 _ hstep.1 hw_mem hcol

/-- Any prefix `PF` of a path whose vertex sequence avoids `w` contains no edge incident to `w`. -/
theorem edge_not_incident_of_not_mem_walkVertices [DecidableEq V] {G : EdgeGraph V E}
    {P : List E} {vs : List V} (hw : G.WalkVertices P vs)
    {w : V} (hw_not : w ∉ vs) {e : E} (heP : e ∈ P) : w ∉ G.ends e := by
  intro hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heP
  rw [(hw.2 i hi).2, Sym2.mem_iff] at hmem
  rcases hmem with rfl | rfl
  · exact hw_not (List.getElem_mem _)
  · exact hw_not (List.getElem_mem _)

/-! ### Exact edge-change, uncolored-count, and `vizingAt` specs -/

/-- `G.vizing κ χ F` only modifies edges in `F.leafEdges ∪ G.vizingPath κ χ F`. -/
theorem vizing_eq_of_not_mem [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) {e : E}
    (heF : e ∉ F.leafEdges) (heP : e ∉ G.vizingPath κ χ F) :
    (G.vizing κ χ F).1 e = χ e := by
  by_cases htriv : F.IsTrivial G κ χ
  · have hv : (G.vizing κ χ F).1 = EdgeGraph.extendTrivialFan χ F := by
      simp only [EdgeGraph.vizing, htriv, ↓reduceIte]
    rw [hv]
    have hnone : F.leafEdges.idxOf? e = none := List.idxOf?_eq_none_iff.mpr heF
    simp [EdgeGraph.extendTrivialFan, hnone]
  · obtain ⟨hj1, _⟩ := EdgeGraph.repeatIndex_spec hχ hF htriv
    have hj_lt : EdgeGraph.repeatIndex F < F.leaves.length := by omega
    simp only [EdgeGraph.vizing, htriv, ↓reduceIte, hj_lt, ↓reduceDIte]
    split_ifs
    · have heF' : e ∉ (⟨F.center, F.lastColor, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩ :
          VizingFan V E).leafEdges := by
        intro hmem
        rw [VizingFan.leafEdges, List.mem_map] at hmem
        obtain ⟨l, hl, rfl⟩ := hmem
        exact heF (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨l, List.mem_of_mem_take hl, rfl⟩)
      have hnone := List.idxOf?_eq_none_iff.mpr heF'
      simp only [EdgeGraph.extendTrivialFan, hnone]
      exact flipPath_of_not_mem _ _ _ heP
    · have heF' : e ∉ (⟨F.center, F.lastColor, F.leaves.set (EdgeGraph.repeatIndex F)
          ⟨F.leaves[EdgeGraph.repeatIndex F].vertex, F.leaves[EdgeGraph.repeatIndex F].edge, F.prime⟩⟩ :
          VizingFan V E).leafEdges := by
        intro hmem
        rw [VizingFan.leafEdges, List.mem_map] at hmem
        obtain ⟨l, hl, rfl⟩ := hmem
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
        simp only [List.length_set] at hr
        by_cases hrj : r = EdgeGraph.repeatIndex F
        · subst hrj; simp only [List.getElem_set_self] at heF ⊢
          exact heF (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj_lt, rfl⟩)
        · simp only [List.getElem_set_ne (Ne.symm hrj)] at heF
          exact heF (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩)
      have hnone := List.idxOf?_eq_none_iff.mpr heF'
      simp only [EdgeGraph.extendTrivialFan, hnone]
      exact flipPath_of_not_mem _ _ _ heP

/-- `G.vizing κ χ F` reduces `G.uncolored` by erasing `F.firstEdge hF.nonempty`. -/
theorem uncolored_vizing [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) :
    G.uncolored (G.vizing κ χ F).1 = (G.uncolored χ).erase (F.firstEdge hF.nonempty) := by
  have hv := EdgeGraph.vizing_spec hχ hF
  ext e
  simp only [EdgeGraph.mem_uncolored, Finset.mem_erase]
  constructor
  · rintro ⟨he, hnone⟩
    have hne : e ≠ F.firstEdge hF.nonempty := fun h =>
      hv.1.2.1 e (h ▸ Finset.mem_singleton_self _) hnone
    have hnone0 : χ e = none := by
      by_contra hsome
      exact hv.1.2.2 e he hsome hnone
    exact ⟨hne, he, hnone0⟩
  · rintro ⟨hne, he, hnone0⟩
    refine ⟨he, ?_⟩
    by_contra hsome
    exact hne (hv.2.2.1 e hnone0 hsome)

theorem card_uncolored_vizing [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) :
    (G.uncolored (G.vizing κ χ F).1).card + 1 = (G.uncolored χ).card := by
  rw [uncolored_vizing hχ hF]
  have hmem : F.firstEdge hF.nonempty ∈ G.uncolored χ := by
    rw [EdgeGraph.mem_uncolored, F.firstEdge_eq_getElem hF.nonempty]
    have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    exact ⟨(hF.leaf_edges_mem _ (List.getElem_mem hpos)).1, hF.first_uncolored⟩
  exact Finset.card_erase_add_one hmem

/-- Specification of `vizingAt` when `F.leaves[repeatIndex F + 1].edge` has been uncolored
(the `m = 0` corner case of Case 1, `build-ufans.tex:156–158`): `vizingAt` activates the trivial
prefix fan `Fpref = ⟨F.center, F.prime, F.leaves.take (repeatIndex F + 1)⟩`. See
`corrections/paper.md`, "`Update-Path`, Case 1". -/
theorem vizingAt_spec_truncZero [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ χ₁ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hχ₁ : G.IsPartialColoring κ χ₁)
    {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    (he0 : χ₁ (F.leaves[EdgeGraph.repeatIndex F + 1]'(EdgeGraph.repeatIndex_spec hχ hF hnt).1).edge = none)
    (hagree : ∀ r (hr : r ≤ EdgeGraph.repeatIndex F),
      χ₁ (F.leaves[r]'(by have := (EdgeGraph.repeatIndex_spec hχ hF hnt).1; omega)).edge =
      χ (F.leaves[r]'(by have := (EdgeGraph.repeatIndex_spec hχ hF hnt).1; omega)).edge)
    (hmiss_sub : ∀ l ∈ F.leaves, l.color ∈ G.miss κ χ₁ l.vertex)
    (hmiss_u : F.prime ∈ G.miss κ χ₁ F.center)
    (hck_miss : F.lastColor ∈ G.miss κ χ₁ F.center) :
    let j := EdgeGraph.repeatIndex F
    let Fpref : VizingFan V E := ⟨F.center, F.prime, F.leaves.take (j + 1)⟩
    let res := vizingAt G κ χ₁ F
    G.IsVizingFan κ χ₁ Fpref ∧
    Fpref.IsTrivial G κ χ₁ ∧
    res = G.vizing κ χ₁ Fpref ∧
    G.ExtendsToEdge κ χ₁ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ G.deg F.center + 1 ∧
    (G.uncolored res.1).card + 1 = (G.uncolored χ₁).card ∧
    (∀ e, e ∉ F.leafEdges → res.1 e = χ₁ e) ∧
    res.1 (F.leaves[j + 1]'(EdgeGraph.repeatIndex_spec hχ hF hnt).1).edge = none ∧
    F.prime ∈ G.miss κ res.1 F.center ∧
    (∀ z c, c ∈ G.miss κ χ₁ z → c ∉ G.miss κ res.1 z →
      (z = F.center ∧ c = F.lastColor) ∨ ∃ l ∈ F.leaves, z = l.vertex ∧ c = l.color) := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF hnt
  set j := EdgeGraph.repeatIndex F
  let Fpref : VizingFan V E := ⟨F.center, F.prime, F.leaves.take (j + 1)⟩
  have hpref_len : Fpref.leaves.length = j + 1 := by
    simp [Fpref, Nat.min_eq_left (by omega : j + 1 ≤ F.leaves.length)]
  have hpref_ne : Fpref.leaves ≠ [] := by
    intro hnil; have := congrArg List.length hnil; rw [hpref_len] at this; simp at this
  have hpref_last : Fpref.lastColor = F.lastColor := by
    rw [Fpref.lastColor_eq_getElem hpref_ne]
    simp only [Fpref, hpref_len, Nat.add_sub_cancel, List.getElem_take]; exact hcj
  have hFpref : G.IsVizingFan κ χ₁ Fpref := by
    refine ⟨hpref_ne,
      fun h => hF.center_not_mem (List.Sublist.subset (List.Sublist.map _ (List.take_sublist _ _)) h),
      hF.leaves_nodup.sublist (List.Sublist.map _ (List.take_sublist _ _)),
      hmiss_u, fun l hl => hmiss_sub l (List.mem_of_mem_take hl),
      fun l hl => hF.leaf_edges_mem l (List.mem_of_mem_take hl), ?_, ?_,
      Or.inl (hpref_last ▸ hck_miss)⟩
    · simp only [Fpref, List.getElem_take]
      rw [hagree 0 (Nat.zero_le _)]; exact hF.first_uncolored
    · intro r hr; rw [hpref_len] at hr; simp only [Fpref, List.getElem_take]
      rw [hagree (r + 1) (by omega)]; exact hF.chain_color r (by omega)
  have htriv : Fpref.IsTrivial G κ χ₁ := by
    rw [VizingFan.IsTrivial, hpref_last]; exact hck_miss
  have hres_eq : vizingAt G κ χ₁ F = G.vizing κ χ₁ Fpref := by
    simp only [vizingAt, hj1, ↓reduceDIte, he0, ↓reduceIte, Fpref, j]
  have hfirst_eq : Fpref.firstEdge hFpref.nonempty = F.firstEdge hF.nonempty := by
    rw [Fpref.firstEdge_eq_getElem hFpref.nonempty, F.firstEdge_eq_getElem hF.nonempty]
    simp [Fpref]
  have hvspec := EdgeGraph.vizing_spec hχ₁ hFpref
  have hP_nil : G.vizingPath κ χ₁ Fpref = [] := by
    simp only [EdgeGraph.vizingPath, htriv, ↓reduceIte]
  have hne_cα : F.lastColor ≠ F.prime := by
    rw [← hcj]; exact hF.init_color_ne_prime hj1
  have hej1_not_pref : F.leaves[j + 1].edge ∉ Fpref.leafEdges := by
    intro hmem
    rw [VizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, heq⟩ := hmem
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    rw [hpref_len] at hr
    simp only [Fpref, List.getElem_take] at heq
    have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
    have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafEdges] using (by omega : r < F.leaves.length)⟩)
      (a₂ := ⟨j + 1, by simpa [VizingFan.leafEdges] using hj1⟩)
      (by simpa [VizingFan.leafEdges] using heq)
    have hval : r = j + 1 := by simpa using congrArg Fin.val hfin
    omega
  have hpref_sub_edges : ∀ e, e ∉ F.leafEdges → e ∉ Fpref.leafEdges := by
    intro e he hmem
    rw [VizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, rfl⟩ := hmem
    exact he (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨l, List.mem_of_mem_take hl, rfl⟩)
  dsimp only
  refine ⟨hFpref, htriv, hres_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres_eq, ← hfirst_eq]; exact hvspec.1
  · rw [hres_eq]; have h2 := hvspec.2.1; rw [hP_nil] at h2; simpa [Fpref] using h2
  · rw [hres_eq]; exact card_uncolored_vizing hχ₁ hFpref
  · intro e he
    rw [hres_eq]
    exact vizing_eq_of_not_mem hχ₁ hFpref (hpref_sub_edges e he) (by rw [hP_nil]; simp)
  · rw [hres_eq, vizing_eq_of_not_mem hχ₁ hFpref hej1_not_pref (by rw [hP_nil]; simp), he0]
  · rw [hres_eq]
    by_contra hnot
    rcases hvspec.2.2.2 F.center F.prime hmiss_u hnot with
      ⟨l, hl, hvc, _⟩ | ⟨_, _, hce⟩ | ⟨hnt', _⟩ | ⟨hnt', _⟩
    · exact hFpref.center_not_mem (hvc ▸ List.mem_map.mpr ⟨l, hl, rfl⟩)
    · rw [hpref_last] at hce; exact hne_cα hce.symm
    · exact hnt' htriv
    · exact hnt' htriv
  · intro z c hc hc'
    rw [hres_eq] at hc'
    rcases hvspec.2.2.2 z c hc hc' with
      ⟨l, hl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨hnt', _⟩ | ⟨hnt', _⟩
    · exact Or.inr ⟨l, List.mem_of_mem_take hl, rfl, rfl⟩
    · rw [hpref_last]; exact Or.inl ⟨rfl, rfl⟩
    · exact absurd htriv hnt'
    · exact absurd htriv hnt'

/-- Specification of `vizingAt` in the normal regime (`m > 0`, where `F.leaves[repeatIndex F + 1].edge`
remains colored under `χ₁`): `vizingAt G κ χ₁ F = G.vizing κ χ₁ F`, and if `P_F` was truncated at
`P[m]` (`m > 0`), no color in `miss_χ(w)` at the truncated endpoint `w = vs[m]` is lost. -/
theorem vizingAt_spec_truncPos [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ χ₁ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hχ₁ : G.IsPartialColoring κ χ₁)
    {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    (hF₁ : G.IsVizingFan κ χ₁ F) (hnt₁ : ¬ F.IsTrivial G κ χ₁)
    {P : List E} {vs : List V} {y : V}
    (hP : G.IsMaxAltPathFrom κ χ F.prime F.lastColor F.center y P)
    (hw : G.WalkVertices P vs)
    {m : ℕ} (hm0 : 0 < m) (hm : m < P.length)
    (hQ_eq : G.vizingPath κ χ₁ F = P.take m)
    (hy₁ : G.vizingPathEnd κ χ₁ F = vs[m]'(by rw [hw.1]; omega)) :
    let res := vizingAt G κ χ₁ F
    res = G.vizing κ χ₁ F ∧
    G.ExtendsToEdge κ χ₁ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ G.deg F.center + m + 1 ∧
    (G.uncolored res.1).card + 1 = (G.uncolored χ₁).card ∧
    (∀ e, e ∉ F.leafEdges → e ∉ P.take m → res.1 e = χ₁ e) ∧
    (∀ z c, c ∈ G.miss κ χ z → c ∈ G.miss κ χ₁ z → c ∉ G.miss κ res.1 z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ c = l.color) ∨
      (z = F.center ∧ c = F.prime)) := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF hnt
  have hcol_j1 : χ₁ (F.leaves[EdgeGraph.repeatIndex F + 1]'hj1).edge ≠ none := by
    rw [hF₁.chain_color (EdgeGraph.repeatIndex F) hj1]; exact Option.some_ne_none _
  have hres_eq : vizingAt G κ χ₁ F = G.vizing κ χ₁ F := by
    simp only [vizingAt, hj1, ↓reduceDIte, hcol_j1, ↓reduceIte]
  have hvspec := EdgeGraph.vizing_spec hχ₁ hF₁
  have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hAlt := (hP.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hvl := hw.1
  have hboth_not_miss : F.prime ∉ G.miss κ χ (vs[m]'(by omega)) ∧
      F.lastColor ∉ G.miss κ χ (vs[m]'(by omega)) := by
    have hstep_prev := hw.2 (m - 1) (by omega)
    have hstep_curr := hw.2 m hm
    have hcol_prev := hAlt (m - 1) (by omega)
    have hcol_curr := hAlt m hm
    have hv_prev : vs[m]'(by omega) ∈ G.ends P[m - 1] := by
      rw [hstep_prev.2]
      have hidx : m - 1 + 1 = m := by omega
      simp only [hidx]; exact Sym2.mem_mk_right _ _
    have hv_curr : vs[m]'(by omega) ∈ G.ends P[m] := by
      rw [hstep_curr.2]; exact Sym2.mem_mk_left _ _
    by_cases hpar : m % 2 = 0
    · have hodd : (m - 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte] at hcol_prev
      simp only [hpar, ↓reduceIte] at hcol_curr
      exact ⟨EdgeGraph.not_mem_miss_of_color hstep_prev.1 hv_prev hcol_prev,
        EdgeGraph.not_mem_miss_of_color hstep_curr.1 hv_curr hcol_curr⟩
    · have heven : (m - 1) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte] at hcol_prev
      simp only [hpar, ↓reduceIte] at hcol_curr
      exact ⟨EdgeGraph.not_mem_miss_of_color hstep_curr.1 hv_curr hcol_curr,
        EdgeGraph.not_mem_miss_of_color hstep_prev.1 hv_prev hcol_prev⟩
  have hQ_len : (G.vizingPath κ χ₁ F).length = m := by
    rw [hQ_eq, List.length_take]; omega
  dsimp only
  refine ⟨hres_eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres_eq]; exact hvspec.1
  · rw [hres_eq, ← hQ_len]; exact hvspec.2.1
  · rw [hres_eq]; exact card_uncolored_vizing hχ₁ hF₁
  · intro e heF heQ
    rw [hres_eq]
    exact vizing_eq_of_not_mem hχ₁ hF₁ heF (hQ_eq ▸ heQ)
  · intro z c hc hc₁ hc'
    rw [hres_eq] at hc'
    rcases hvspec.2.2.2 z c hc₁ hc' with
      ⟨l, hl, rfl, rfl⟩ | ⟨htriv₁, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, hnot_flip⟩
    · exact Or.inl ⟨l, hl, rfl, rfl⟩
    · exact absurd htriv₁ hnt₁
    · exact Or.inr ⟨rfl, rfl⟩
    · obtain ⟨hQ_spec, _, _⟩ := EdgeGraph.vizingPath_spec hχ₁ hF₁ hnt₁
      have hα_Icc : F.prime ∈ Finset.Icc 1 κ :=
        Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hF₁.prime_miss).1
      have hck_Icc : F.lastColor ∈ Finset.Icc 1 κ := by
        rw [← hcj]
        exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp (hF₁.leaf_color_miss _ (List.getElem_mem (by omega)))).1
      obtain ⟨_, _, hc_ab⟩ := hQ_spec.mem_sdiff_miss_flipPath hχ₁ hα_Icc hck_Icc hc₁ hnot_flip
      rw [hy₁] at hc
      rcases hc_ab with rfl | rfl
      · exact absurd hc hboth_not_miss.1
      · exact absurd hc hboth_not_miss.2

end Vizing
