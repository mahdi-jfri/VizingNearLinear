module

public import Vizing.Coloring.VizingChain
public import Vizing.DS9.ColoringDef
public import Vizing.DS9.AltPathProg

/-!
# Pure lemmas for Vizing-fan and Vizing-chain WordRAM programs

Collects the mathematical bridges between the Section 4 models (`Vizing/Coloring/VizingFan.lean`,
`Vizing/Coloring/VizingChain.lean`) and the Section 9 `ColoringDS` representation
(`Vizing/DS9/ColoringDef.lean`, `Vizing/DS9/AltPathProg.lean`):

* `wordFact_coloringDS_ends` and `vizingPath_length_le_min`: extracting endpoint bounds `< cfg.n`
  from `coloringDS` and bounding `|Vizing-Path(F)| ≤ min cfg.m cfg.n`.
* Buffer manipulation lemmas (`set_append_replicate`, `set_zero_prefix_replicate`, `free_two`).
* `FanBuildInv` and `vizingFan_eq_of_fanBuildInv`: loop invariant for Algorithm 2 (`vizingFanProg`)
  and exact agreement with the model `EdgeGraph.vizingFan` for a valid missing-color map `clr`.
* `extendTrivialSuffix` and its reverse-rotation step lemmas (`extendTrivialSuffix_step_miss`,
  `extendTrivialSuffix_step_update`): shows that rotating a trivial Vizing fan from leaf `k - 1`
  down to `0` keeps the coloring proper before and after every `colSet` call.
* `isVizingFan_case1_trivial` and `isVizingFan_case2_trivial`: after flipping `Vizing-Path(F)` for
  a non-trivial Vizing fan `F`, both Case 1 (`Fpref`) and Case 2 (`Fmod`) are trivial Vizing fans
  under the flipped coloring, matching `EdgeGraph.vizing`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### `ColoringDS` endpoint bounds and `vizingPath` length bound -/

/-- Extract the endpoint bound `∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n` from `coloringDS` without
unfolding it in a separation-logic goal. -/
theorem coloringDS_le_ends (w cH : ℕ) (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (ds : DictState) :
    coloringDS w cH cfg G χ ds ≤
      ⌜∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n⌝ * coloringDS w cH cfg G χ ds := by
  unfold coloringDS
  refine iSup_le fun uL => iSup_le fun vL => iSup_le fun degL =>
    iSup_le fun activeL => iSup_le fun phiL => iSup_le fun actLen => ?_
  intro h c hbody
  have h1 : ∀ {A B : Assn} {φ : Prop} {h' c'}, (⌜φ⌝ * A * B) h' c' → φ := by
    intro A B φ h' c' H
    rcases H with ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, hφ, _⟩, _⟩; exact hφ.1
  have h2 : ∀ {A B : Assn} {h' c'}, (A * B) h' c' → ∃ h₁ c₁, A h₁ c₁ := by
    intro A B h' c' H; rcases H with ⟨h₁, _, c₁, _, _, _, _, hA, _⟩; exact ⟨h₁, c₁, hA⟩
  have hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n := by
    obtain ⟨_, _, hL1⟩ := h2 hbody
    obtain ⟨_, _, hL2⟩ := h2 hL1
    obtain ⟨_, _, hL3⟩ := h2 hL2
    obtain ⟨_, _, hL4⟩ := h2 hL3
    obtain ⟨_, _, hL5⟩ := h2 hL4
    obtain ⟨_, _, hL6⟩ := h2 hL5
    obtain ⟨_, _, hL7⟩ := h2 hL6
    have hP : ColoringGraphInv cfg G uL vL degL activeL actLen := (h1 hL7).1
    intro e he x hx
    have he_lt : e < cfg.m := Finset.mem_range.mp (hP.edges_eq ▸ he)
    obtain ⟨hu, hv, hends_e⟩ := hP.ends_eq e he_lt
    rw [hends_e, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [Assn.pure_of_holds hends, one_mul]
  have hle : _ ≤ coloringDS w cH cfg G χ ds :=
    Assn.le_iSup_of uL (Assn.le_iSup_of vL (Assn.le_iSup_of degL
      (Assn.le_iSup_of activeL (Assn.le_iSup_of phiL (Assn.le_iSup_of actLen le_rfl)))))
  exact hle h c hbody

/-- Every edge in `G.edges` under `coloringDS` has all endpoints `< cfg.n`. -/
theorem wordFact_coloringDS_ends {w cH : ℕ} {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} :
    WordFact w (coloringDS w cH cfg G χ ds)
      (∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n) := by
  refine WordFact.iSup fun uL => WordFact.iSup fun vL => WordFact.iSup fun degL =>
    WordFact.iSup fun activeL => WordFact.iSup fun phiL => WordFact.iSup fun actLen => ?_
  have hwf :=
    ((((((((WordFact.pure (w := w)
        (ColoringGraphInv cfg G uL vL degL activeL actLen ∧
         ColoringStateInv cfg G χ phiL ds ∧
         ColoringWordOk w cfg)).mul
      (WordFact.list cH (cfg.header actLen))).mul
      (WordFact.list cfg.uArr uL)).mul
      (WordFact.list cfg.vArr vL)).mul
      (WordFact.list cfg.degArr degL)).mul
      (WordFact.list cfg.activeArr activeL)).mul
      (WordFact.list cfg.phiArr phiL)).mul
      (WordFact.dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ))).mul
      (WordFact.colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ))
  refine (hwf.mul (WordFact.vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ))).mono ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hG, _, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ e he x hx
  have he_lt : e < cfg.m := Finset.mem_range.mp (hG.edges_eq ▸ he)
  obtain ⟨hu, hv, hends⟩ := hG.ends_eq e he_lt
  rw [hends, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact hu
  · exact hv

/-- For a simple path `P` in `G` whose edge endpoints are `< n`, `P.length ≤ n`. -/
theorem isPathFrom_length_le_n {G : EdgeGraph ℕ ℕ} {n x y : ℕ} {P : List ℕ}
    (hends : ∀ e ∈ G.edges, ∀ z ∈ G.ends e, z < n)
    (hP : G.IsPathFrom x y P) : P.length ≤ n := by
  by_cases hnil : P = []
  · subst hnil; simp
  · obtain ⟨vs, hw, _, _, hnd⟩ := hP
    have hpos : 0 < P.length := List.length_pos_iff.mpr hnil
    have hsub : vs.toFinset ⊆ Finset.range n := by
      intro z hz
      rw [List.mem_toFinset] at hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      rw [hw.length_eq] at hi
      by_cases hi' : i < P.length
      · have hs := hw.step i hi'
        exact Finset.mem_range.mpr (hends _ hs.1 _ (hs.2 ▸ Sym2.mem_mk_left _ _))
      · have hi_eq : i = P.length := by omega
        have hs := hw.step (P.length - 1) (by omega)
        have hvs_eq : vs[P.length - 1 + 1]'(by rw [hw.length_eq]; omega) = vs[i]'(by rw [hw.length_eq]; omega) := by
          congr 1; omega
        have hmem_z : vs[i]'(by rw [hw.length_eq]; omega) ∈ G.ends P[P.length - 1] := by
          rw [hs.2, hvs_eq]; exact Sym2.mem_mk_right _ _
        exact Finset.mem_range.mpr (hends _ hs.1 _ hmem_z)
    have hcard : vs.length ≤ n := by
      calc vs.length = vs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.range n).card := Finset.card_le_card hsub
        _ = n := Finset.card_range n
    have hlen := hw.length_eq
    omega

/-- The length of `Vizing-Path(F)` is at most `min cfg.m cfg.n`. -/
theorem vizingPath_length_le_min {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {F : VizingFan ℕ ℕ}
    (hE : G.edges = Finset.range cfg.m)
    (hends : ∀ e ∈ G.edges, ∀ z ∈ G.ends e, z < cfg.n)
    (hχ : G.IsPartialColoring cfg.κ χ) (hF : G.IsVizingFan cfg.κ χ F) :
    (G.vizingPath cfg.κ χ F).length ≤ min cfg.m cfg.n := by
  by_cases htriv : F.IsTrivial G cfg.κ χ
  · simp [EdgeGraph.vizingPath, htriv]
  · obtain ⟨hP_spec, _, _⟩ := G.vizingPath_spec hχ hF htriv
    exact le_min (isPathFrom_length_le hE hP_spec.1.1)
      (isPathFrom_length_le_n hends hP_spec.1.1)

/-! ### Buffer and memory helper lemmas -/

theorem free_two (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  rw [Assn.free_succ, Assn.free_succ, Assn.free, List.replicate_zero, Assn.list_nil, mul_one]

theorem set_append_replicate {xs : List ℕ} {cap v : ℕ} (hlt : xs.length < cap) :
    (xs ++ List.replicate (cap - xs.length) 0).set xs.length v =
      (xs ++ [v]) ++ List.replicate (cap - (xs.length + 1)) 0 := by
  have hpos : cap - xs.length = (cap - (xs.length + 1)) + 1 := by omega
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self, hpos, List.replicate_succ,
    List.set_cons_zero, List.append_assoc, List.singleton_append]

theorem set_zero_prefix_replicate {xs : List ℕ} {cap i : ℕ}
    (hi : i < xs.length) :
    (List.replicate i 0 ++ xs.drop i ++ List.replicate (cap - xs.length) 0).set i 0 =
      List.replicate (i + 1) 0 ++ xs.drop (i + 1) ++ List.replicate (cap - xs.length) 0 := by
  have h1 : (List.replicate i 0).length = i := List.length_replicate
  rw [List.append_assoc, List.set_append_right _ _ (by omega), h1, Nat.sub_self]
  rw [List.drop_eq_getElem_cons hi, List.cons_append, List.set_cons_zero]
  rw [List.replicate_succ', List.append_assoc, List.append_assoc, List.singleton_append]

theorem set_replicate_zero_eq_self {n i : ℕ} :
    (List.replicate n 0).set i 0 = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  by_cases hji : j = i
  · subst hji; simp
  · simp

/-! ### Algorithm 2 (`vizingFanProg`) loop invariant and model agreement -/

/-- Invariant of the `while` loop in `vizingFanProg` constructing `leaves` of an `α`-primed Vizing
fan with center `u`, starting edge `e = (u, v)`. -/
structure FanBuildInv (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ)
    (u v e : ℕ) (leaves : List (FanLeaf ℕ ℕ)) (seenL : List ℕ) (done : ℕ) : Prop where
  nonempty : leaves ≠ []
  head_v : (leaves.head nonempty).vertex = v
  head_e : (leaves.head nonempty).edge = e
  center_not_mem : u ∉ leaves.map (·.vertex)
  leaves_nodup : (leaves.map (·.vertex)).Nodup
  color_miss : ∀ l ∈ leaves,
    l.color ∈ G.miss cfg.κ χ l.vertex ∩ Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg l.vertex))
  leaf_edges_mem : ∀ l ∈ leaves, l.edge ∈ G.edges ∧ G.ends l.edge = s(u, l.vertex)
  chain_color : ∀ (i : ℕ) (hi : i + 1 < leaves.length),
    χ leaves[i + 1].edge = some (leaves[i]'(by omega)).color
  init_colors_nodup : (leaves.dropLast.map (·.color)).Nodup
  seenL_len : seenL.length = cfg.κ + 1
  seenL_pos_iff : ∀ c ≤ cfg.κ, 0 < seenL.getD c 0 ↔ c ∈ leaves.dropLast.map (·.color)
  done_le : done ≤ 1
  done_term : done = 1 →
    (leaves.getLast nonempty).color ∈ leaves.dropLast.map (·.color) ∨
    (leaves.getLast nonempty).color ∈ G.miss cfg.κ χ u

theorem FanBuildInv.leafEdges_nodup {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {u v e : ℕ} {leaves : List (FanLeaf ℕ ℕ)} {seenL : List ℕ} {done : ℕ}
    (hinv : FanBuildInv cfg G χ u v e leaves seenL done) :
    (leaves.map (·.edge)).Nodup := by
  rw [List.nodup_map_iff_inj_on]
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1 := (hinv.leaf_edges_mem l₁ hl₁).2
    have h2 := (hinv.leaf_edges_mem l₂ hl₂).2
    rw [heq] at h1
    have hv : l₁.vertex = l₂.vertex := Sym2.congr_right.mp (h1.symm.trans h2)
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hl₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hl₂
    have hinj := List.nodup_iff_injective_getElem.mp hinv.leaves_nodup
    have hfin := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
      (by simpa using hv)
    have hii : i₁ = i₂ := by simpa using congrArg Fin.val hfin
    subst hii; rfl
  · exact List.Nodup.of_map _ hinv.leaves_nodup

theorem FanBuildInv.length_le_deg {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {u v e : ℕ} {leaves : List (FanLeaf ℕ ℕ)} {seenL : List ℕ} {done : ℕ}
    (hinv : FanBuildInv cfg G χ u v e leaves seenL done) :
    leaves.length ≤ G.deg u := by
  have hsub : (leaves.map (·.edge)).toFinset ⊆ G.incident u := by
    intro e' he'
    rw [List.mem_toFinset, List.mem_map] at he'
    obtain ⟨l, hl, rfl⟩ := he'
    have hm := hinv.leaf_edges_mem l hl
    exact EdgeGraph.mem_incident.mpr ⟨hm.1, by rw [hm.2]; exact Sym2.mem_mk_left _ _⟩
  calc leaves.length = (leaves.map (·.edge)).length := by simp
    _ = (leaves.map (·.edge)).toFinset.card := (List.toFinset_card_of_nodup hinv.leafEdges_nodup).symm
    _ ≤ (G.incident u).card := Finset.card_le_card hsub

/-- Extending `leaves` by one step `(vNext, eNext, cNext)` preserves `FanBuildInv`. -/
theorem FanBuildInv.step {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} (hsimp : G.IsSimple)
    {χ : ℕ → Option ℕ} {u v e : ℕ} (hnone : χ e = none)
    {leaves : List (FanLeaf ℕ ℕ)} {seenL : List ℕ}
    (hinv : FanBuildInv cfg G χ u v e leaves seenL 0)
    {c eNext vNext cNext : ℕ}
    (hc_eq : c = (leaves.getLast hinv.nonempty).color)
    (hc_not_seen : c ∉ leaves.dropLast.map (·.color))
    (heNext_mem : eNext ∈ G.edges) (heNext_ends : G.ends eNext = s(u, vNext))
    (heNext_col : χ eNext = some c)
    (hcNext_miss : cNext ∈ G.miss cfg.κ χ vNext ∩ Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg vNext))) :
    FanBuildInv cfg G χ u v e (leaves ++ [⟨vNext, eNext, cNext⟩]) (seenL.set c leaves.length) 0 := by
  have hne := hinv.nonempty
  have hpos : 0 < leaves.length := List.length_pos_iff.mpr hne
  have hc_bounds : 1 ≤ c ∧ c ≤ cfg.κ := by
    rw [hc_eq]
    exact (EdgeGraph.mem_miss.mp (Finset.mem_inter.mp (hinv.color_miss _ (List.getLast_mem hne))).1).1
  have hvNext_ne_u : vNext ≠ u := (G.ne_of_ends_eq heNext_mem heNext_ends).symm
  have hvNext_not_mem : vNext ∉ leaves.map (·.vertex) := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨l, hl, hlv⟩ := hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hmi := hinv.leaf_edges_mem leaves[i] (List.getElem_mem hi)
    have heq_e : eNext = leaves[i].edge :=
      hsimp _ heNext_mem _ hmi.1 (by rw [heNext_ends, hmi.2, hlv])
    cases i with
    | zero =>
      have h0 : χ eNext = none := by
        rw [heq_e, ← List.head_eq_getElem_zero hne, hinv.head_e, hnone]
      rw [heNext_col] at h0; cases h0
    | succ j =>
      have hcj := hinv.chain_color j hi
      rw [← heq_e, heNext_col] at hcj
      have hceq : (leaves[j]'(by omega)).color = c := (Option.some.inj hcj).symm
      have hj_dl : j < leaves.dropLast.length := by simp; omega
      have hmem_c : c ∈ leaves.dropLast.map (·.color) := by
        rw [List.mem_map]
        refine ⟨leaves[j]'(by omega), ?_, hceq⟩
        rw [← List.getElem_dropLast hj_dl]
        exact List.getElem_mem hj_dl
      exact hc_not_seen hmem_c
  have hdl_eq : (leaves ++ [FanLeaf.mk vNext eNext cNext]).dropLast = leaves := by
    rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
  have hdl_map : leaves.map (·.color) = leaves.dropLast.map (·.color) ++ [c] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [List.map_append, List.map_singleton, hc_eq]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [hinv.seenL_len], ?_, Nat.zero_le 1,
    fun h => by cases h⟩
  · rw [List.head_append_of_ne_nil hne]; exact hinv.head_v
  · rw [List.head_append_of_ne_nil hne]; exact hinv.head_e
  · simp [hinv.center_not_mem, hvNext_ne_u.symm]
  · rw [List.map_append, List.map_singleton]
    exact List.nodup_append.mpr ⟨hinv.leaves_nodup, List.nodup_singleton vNext,
      fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hvNext_not_mem ha⟩
  · intro l hl
    rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.color_miss l hl
    · exact hcNext_miss
  · intro l hl
    rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.leaf_edges_mem l hl
    · exact ⟨heNext_mem, heNext_ends⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < leaves.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
      exact hinv.chain_color i hlt
    · have hi1 : i + 1 = leaves.length := by omega
      have hget1 : (leaves ++ [⟨vNext, eNext, cNext⟩])[i + 1]'(by simp; omega) =
          ⟨vNext, eNext, cNext⟩ := by simp [hi1]
      have hget0 : (leaves ++ [⟨vNext, eNext, cNext⟩])[i]'(by simp; omega) =
          leaves.getLast hne := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem hne]
        congr 1; omega
      rw [hget1, hget0, ← hc_eq]
      exact heNext_col
  · rw [hdl_eq, hdl_map]
    exact List.nodup_append.mpr ⟨hinv.init_colors_nodup, List.nodup_singleton c,
      fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hc_not_seen ha⟩
  · intro col hcol
    rw [hdl_eq, hdl_map, List.mem_append, List.mem_singleton]
    have hlt_len : col < seenL.length := by rw [hinv.seenL_len]; omega
    have hc_lt_len : c < seenL.length := by rw [hinv.seenL_len]; omega
    rw [List.getD_eq_getElem _ _ (by simp; exact hlt_len)]
    by_cases hcc : col = c
    · subst hcc
      rw [List.getElem_set_self (by simp; exact hc_lt_len)]
      simp [hpos]
    · rw [List.getElem_set_ne (Ne.symm hcc), ← List.getD_eq_getElem seenL 0 hlt_len]
      rw [hinv.seenL_pos_iff col hcol]
      simp [hcc]

/-- Exact agreement between `vizingFanProg` and the model `EdgeGraph.vizingFan`: given a completed
`FanBuildInv` (`done = 1`), there exists a valid missing-color function `clr : ℕ → ℕ` such that
`⟨u, α, leaves⟩ = (G.vizingFan cfg.κ χ clr u v e α).1`. -/
theorem vizingFan_eq_of_fanBuildInv {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cfg.κ χ)
    (hends : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < cfg.n)
    (hκ_pos : 1 ≤ cfg.κ)
    (hdeg : ∀ x ∈ activeVerts G cfg.n, G.deg x + 1 ≤ cfg.κ)
    {u v e α : ℕ} {leaves : List (FanLeaf ℕ ℕ)} {seenL : List ℕ}
    (hinv : FanBuildInv cfg G χ u v e leaves seenL 1) :
    ∃ clr : ℕ → ℕ, (∀ x, clr x ∈ G.miss cfg.κ χ x) ∧
      (⟨u, α, leaves⟩ : VizingFan ℕ ℕ) = (G.vizingFan cfg.κ χ clr u v e α).1 := by
  classical
  have hmiss_ne : ∀ x : ℕ, (G.miss cfg.κ χ x).Nonempty := by
    intro x
    by_cases hx : x ∈ activeVerts G cfg.n
    · have hc := EdgeGraph.card_uncoloredIncident_lt_card_miss hχ (hdeg x hx)
      exact Finset.card_pos.mp (by omega)
    · refine ⟨1, EdgeGraph.mem_miss.mpr ⟨⟨le_rfl, hκ_pos⟩, fun e' he' hxe' _ => ?_⟩⟩
      exact hx (mem_activeVerts_of_edge he' hxe' (hends e' he' x hxe'))
  let clr : ℕ → ℕ := fun x =>
    match leaves.find? (fun l => l.vertex == x) with
    | some l => l.color
    | none => (hmiss_ne x).choose
  have hclr_miss : ∀ x, clr x ∈ G.miss cfg.κ χ x := by
    intro x
    dsimp only [clr]
    cases hfind : leaves.find? (fun l => l.vertex == x) with
    | none => exact (hmiss_ne x).choose_spec
    | some l =>
      have hl_mem : l ∈ leaves := List.mem_of_find?_eq_some hfind
      have hl_v : l.vertex = x := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      rw [← hl_v]
      exact (Finset.mem_inter.mp (hinv.color_miss l hl_mem)).1
  have hclr_leaf : ∀ l ∈ leaves, clr l.vertex = l.color := by
    intro l hl
    dsimp only [clr]
    cases hfind : leaves.find? (fun l' => l'.vertex == l.vertex) with
    | none =>
      exfalso
      have := (List.find?_eq_none.mp hfind) l hl
      simp at this
    | some l' =>
      have hl'_mem : l' ∈ leaves := List.mem_of_find?_eq_some hfind
      have hv_eq : l'.vertex = l.vertex := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hl'_mem
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hl
      have hinj := List.nodup_iff_injective_getElem.mp hinv.leaves_nodup
      have hfin := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
        (by simpa using hv_eq)
      have hii : i₁ = i₂ := by simpa using congrArg Fin.val hfin
      subst hii; rfl
  -- Prove `vizingFanLoop` starting from `leaves.take i` returns `leaves` by induction on `leaves.length - i`.
  have hloop : ∀ (d i fuel steps : ℕ),
      1 ≤ i → i ≤ leaves.length → leaves.length - i = d →
      G.deg u - i < fuel →
      (G.vizingFanLoop cfg.κ χ clr u fuel (leaves.take i) steps).1 = leaves := by
    intro d
    induction d with
    | zero =>
      intro i fuel steps hi1 hile hd hfuel
      have hieq : i = leaves.length := by omega
      subst hieq
      have hlen_le := hinv.length_le_deg
      obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      rw [List.take_length, EdgeGraph.vizingFanLoop, List.getLast?_eq_some_getLast hinv.nonempty]
      have hterm := hinv.done_term rfl
      simp only [hterm, ↓reduceIte]
    | succ d ih =>
      intro i fuel steps hi1 hile hd hfuel
      have hilt : i < leaves.length := by omega
      have hlen_le := hinv.length_le_deg
      obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      have htake_ne : leaves.take i ≠ [] := by
        intro h0; have := congrArg List.length h0; simp [Nat.min_eq_left hile] at this; omega
      have htake_last : (leaves.take i).getLast? = some (leaves[i - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast htake_ne, List.getLast_eq_getElem]
        simp [Nat.min_eq_left hile]
      set c := (leaves[i - 1]'(by omega)).color
      have hc_not_prev : c ∉ (leaves.take i).dropLast.map (·.color) := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨l, hl, hlc⟩ := hmem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
        have hj_lt : j < i - 1 := by
          simp only [List.length_dropLast, List.length_take, Nat.min_eq_left hile] at hj; omega
        have hget : ((leaves.take i).dropLast)[j] = leaves[j]'(by omega) := by
          rw [List.getElem_dropLast, List.getElem_take]
        rw [hget] at hlc
        have hinj := List.nodup_iff_injective_getElem.mp hinv.init_colors_nodup
        have hj_dl : j < (leaves.dropLast.map (·.color)).length := by simp; omega
        have hi_dl : i - 1 < (leaves.dropLast.map (·.color)).length := by simp; omega
        have hfin := hinj (a₁ := ⟨j, hj_dl⟩) (a₂ := ⟨i - 1, hi_dl⟩) (by
          simp only [List.getElem_map, List.getElem_dropLast]; exact hlc)
        have : j = i - 1 := by simpa using congrArg Fin.val hfin
        omega
      have he_next_mem := hinv.leaf_edges_mem leaves[i] (List.getElem_mem hilt)
      have hu_in_next : u ∈ G.ends leaves[i].edge := by
        rw [he_next_mem.2]; exact Sym2.mem_mk_left _ _
      have hcol_next : χ leaves[i].edge = some c := by
        have := hinv.chain_color (i - 1) (by omega)
        simpa only [show i - 1 + 1 = i by omega] using this
      have hc_not_miss : c ∉ G.miss cfg.κ χ u :=
        EdgeGraph.not_mem_miss_of_color he_next_mem.1 hu_in_next hcol_next
      have hedge_eq : G.edgeOfColor χ u c = some leaves[i].edge := by
        have hex : ∃ e' ∈ G.edges, u ∈ G.ends e' ∧ χ e' = some c :=
          ⟨leaves[i].edge, he_next_mem.1, hu_in_next, hcol_next⟩
        simp only [EdgeGraph.edgeOfColor, hex, ↓reduceDIte, Option.some.injEq]
        obtain ⟨h1, h2, h3⟩ := hex.choose_spec
        exact hχ.eq_of_mem_ends_color h1 he_next_mem.1 h2 hu_in_next h3 hcol_next
      have hother : G.otherEnd hu_in_next = leaves[i].vertex := by
        have h1 := (G.otherEnd_spec hu_in_next).symm
        rw [he_next_mem.2] at h1
        exact (Sym2.congr_right.mp h1).symm
      have hclr_next : clr leaves[i].vertex = leaves[i].color :=
        hclr_leaf leaves[i] (List.getElem_mem hilt)
      have hcond : ¬ (c ∈ (leaves.take i).dropLast.map (·.color) ∨ c ∈ G.miss cfg.κ χ u) :=
        not_or.mpr ⟨hc_not_prev, hc_not_miss⟩
      rw [EdgeGraph.vizingFanLoop, htake_last]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h hcond, hedge_eq]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hu_in_next)]
      rw [hother, hclr_next]
      have happ : leaves.take i ++ [leaves[i]] = leaves.take (i + 1) := by
        rw [List.take_succ_eq_append_getElem hilt]
      have hleaf_eq : FanLeaf.mk leaves[i].vertex leaves[i].edge leaves[i].color = leaves[i] := rfl
      rw [hleaf_eq, happ]
      exact ih (i + 1) fuel' (steps + 3) (by omega) (by omega) (by omega) (by omega)
  refine ⟨clr, hclr_miss, ?_⟩
  dsimp only [EdgeGraph.vizingFan]
  congr 1
  have h1 : leaves.take 1 = [⟨v, e, clr v⟩] := by
    rw [List.take_one, List.head?_eq_some_head hinv.nonempty]
    simp only [Option.toList_some, List.cons.injEq, and_true]
    have hhead := hinv.head_v
    have hhead_e := hinv.head_e
    have hhead_c : (leaves.head hinv.nonempty).color = clr v := by
      have hcl := hclr_leaf _ (List.head_mem hinv.nonempty)
      rw [hhead] at hcl
      exact hcl.symm
    cases h0 : leaves.head hinv.nonempty
    simp only [h0] at hhead hhead_e hhead_c
    rw [hhead, hhead_e, hhead_c]
  have hdeg_pos : 1 ≤ G.deg u := by
    have := hinv.length_le_deg; have := List.length_pos_iff.mpr hinv.nonempty; omega
  rw [← h1]
  exact (hloop (leaves.length - 1) 1 (G.deg u) 1 le_rfl (List.length_pos_iff.mpr hinv.nonempty) rfl
    (by omega)).symm

/-! ### Reverse-order rotation of a trivial Vizing fan (`extendTrivialSuffix`) -/

/-- Intermediate coloring obtained after rotating leaves `idx, idx + 1, …, k - 1` of a trivial
Vizing fan `F` in reverse order: leaves `r ≥ idx` have color `some F.leaves[r].color`, while leaves
`r < idx` and all non-fan edges keep their original color under `χ`. -/
def extendTrivialSuffix (χ : ℕ → Option ℕ) (F : VizingFan ℕ ℕ) (idx : ℕ) (e : ℕ) : Option ℕ :=
  match F.leafEdges.idxOf? e with
  | some r =>
    if hr : idx ≤ r ∧ r < F.leaves.length then some F.leaves[r].color else χ e
  | none => χ e

theorem extendTrivialSuffix_length (χ : ℕ → Option ℕ) (F : VizingFan ℕ ℕ) :
    extendTrivialSuffix χ F F.leaves.length = χ := by
  funext e
  unfold extendTrivialSuffix
  cases F.leafEdges.idxOf? e with
  | none => rfl
  | some r =>
    have h : ¬ (F.leaves.length ≤ r ∧ r < F.leaves.length) := by omega
    simp [h]

theorem extendTrivialSuffix_zero (χ : ℕ → Option ℕ) (F : VizingFan ℕ ℕ) :
    extendTrivialSuffix χ F 0 = EdgeGraph.extendTrivialFan χ F := by
  funext e
  unfold extendTrivialSuffix EdgeGraph.extendTrivialFan
  cases F.leafEdges.idxOf? e with
  | none => rfl
  | some r => simp

private theorem leafEdges_idxOf?_eq {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F) {r : ℕ} (hr : r < F.leaves.length) :
    F.leafEdges.idxOf? F.leaves[r].edge = some r := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨by simpa [VizingFan.leafEdges] using hr, by simp [VizingFan.leafEdges], fun j hj => ?_⟩
  simp only [VizingFan.leafEdges, List.getElem_map]
  intro heq
  have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
  have hfin := hinj (a₁ := ⟨j, by simpa [VizingFan.leafEdges] using (by omega : j < F.leaves.length)⟩)
    (a₂ := ⟨r, by simpa [VizingFan.leafEdges] using hr⟩)
    (by simpa [VizingFan.leafEdges] using heq)
  have hval : j = r := by simpa using congrArg Fin.val hfin
  omega

/-- Updating `F.leaves[i].edge` to `some F.leaves[i].color` advances `extendTrivialSuffix` from
`i + 1` down to `i`. -/
theorem extendTrivialSuffix_step_update {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F) {i : ℕ} (hi : i < F.leaves.length) :
    Function.update (extendTrivialSuffix χ F (i + 1)) F.leaves[i].edge (some F.leaves[i].color) =
      extendTrivialSuffix χ F i := by
  funext e
  by_cases hee : e = F.leaves[i].edge
  · subst hee
    rw [Function.update_self]
    unfold extendTrivialSuffix
    rw [leafEdges_idxOf?_eq hF hi]
    simp [hi]
  · rw [Function.update_of_ne hee]
    unfold extendTrivialSuffix
    cases hidx : F.leafEdges.idxOf? e with
    | none => rfl
    | some r =>
      have hne_r : r ≠ i := by
        intro hri; subst hri
        have hmem := (List.idxOf?_eq_some_iff.mp hidx)
        have heq := hmem.2.1
        simp only [VizingFan.leafEdges, List.getElem_map] at heq
        exact hee heq.symm
      by_cases hr : r < F.leaves.length
      · by_cases hlt : i + 1 ≤ r
        · have hle : i ≤ r := by omega
          simp [hlt, hle, hr]
        · have hnot : ¬ (i ≤ r) := by omega
          simp [hlt, hnot]
      · simp [hr]

/-- Before step `i` of reverse rotation of a trivial Vizing fan `F`, `F.leaves[i].color` is missing
at both endpoints `F.center` and `F.leaves[i].vertex` under `extendTrivialSuffix χ F (i + 1)`. -/
theorem extendTrivialSuffix_step_miss {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F)
    (htriv : F.IsTrivial G κ χ) {i : ℕ} (hi : i < F.leaves.length) :
    ∀ x ∈ G.ends F.leaves[i].edge,
      F.leaves[i].color ∈ G.miss κ (extendTrivialSuffix χ F (i + 1)) x := by
  have hm_i := hF.leaf_edges_mem F.leaves[i] (List.getElem_mem hi)
  have hc_miss_v := hF.leaf_color_miss F.leaves[i] (List.getElem_mem hi)
  have hc_bounds := (EdgeGraph.mem_miss.mp hc_miss_v).1
  intro x hx
  rw [hm_i.2, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · -- At `F.center`:
    refine EdgeGraph.mem_miss.mpr ⟨hc_bounds, fun e he hu hce => ?_⟩
    unfold extendTrivialSuffix at hce
    cases hidx : F.leafEdges.idxOf? e with
    | none =>
      simp only [hidx] at hce
      by_cases hlast : i + 1 < F.leaves.length
      · have hm_i1 := hF.leaf_edges_mem F.leaves[i + 1] (List.getElem_mem hlast)
        have hu_i1 : F.center ∈ G.ends F.leaves[i + 1].edge := by
          rw [hm_i1.2]; exact Sym2.mem_mk_left _ _
        have heq := hχ.eq_of_mem_ends_color he hm_i1.1 hu hu_i1 hce (hF.chain_color i hlast)
        have hmem_fe : e ∈ F.leafEdges := by
          rw [heq, VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hlast, rfl⟩
        exact absurd hmem_fe (List.idxOf?_eq_none_iff.mp hidx)
      · have hi_last : i = F.leaves.length - 1 := by omega
        have hlc : F.leaves[i].color = F.lastColor := by
          rw [F.lastColor_eq_getElem hF.nonempty]; simp only [hi_last]
        rw [hlc] at hce
        exact (EdgeGraph.mem_miss.mp htriv).2 e he hu hce
    | some r =>
      have hr_lt : r < F.leaves.length := by
        have := (List.idxOf?_eq_some_iff.mp hidx).1
        simpa [VizingFan.leafEdges] using this
      have he_eq : e = F.leaves[r].edge := by
        have := (List.idxOf?_eq_some_iff.mp hidx).2.1
        simpa [VizingFan.leafEdges] using this.symm
      simp only [hidx] at hce
      split_ifs at hce with hcond
      · -- `i + 1 ≤ r < F.leaves.length` and `F.leaves[r].color = F.leaves[i].color`
        have hceq : F.leaves[r].color = F.leaves[i].color := Option.some.inj hce
        have hi1 : i + 1 < F.leaves.length := by omega
        by_cases hr1 : r + 1 < F.leaves.length
        · have := hF.init_color_inj hχ hr1 hi1 hceq; omega
        · have hr_last : r = F.leaves.length - 1 := by omega
          have hlc : F.leaves[r].color = F.lastColor := by
            rw [F.lastColor_eq_getElem hF.nonempty]; simp only [hr_last]
          rw [hlc] at hceq
          exact hF.init_color_not_mem_miss hi1 (hceq ▸ htriv)
      · -- `r ≤ i`, so `χ e = some F.leaves[i].color`
        have hr_le : r ≤ i := by omega
        by_cases hlast : i + 1 < F.leaves.length
        · have hm_i1 := hF.leaf_edges_mem F.leaves[i + 1] (List.getElem_mem hlast)
          have hu_i1 : F.center ∈ G.ends F.leaves[i + 1].edge := by
            rw [hm_i1.2]; exact Sym2.mem_mk_left _ _
          have heq := hχ.eq_of_mem_ends_color he hm_i1.1 hu hu_i1 hce (hF.chain_color i hlast)
          rw [he_eq] at heq
          have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
          have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafEdges] using hr_lt⟩)
            (a₂ := ⟨i + 1, by simpa [VizingFan.leafEdges] using hlast⟩)
            (by simpa [VizingFan.leafEdges] using heq)
          have : r = i + 1 := by simpa using congrArg Fin.val hfin
          omega
        · have hi_last : i = F.leaves.length - 1 := by omega
          have hlc : F.leaves[i].color = F.lastColor := by
            rw [F.lastColor_eq_getElem hF.nonempty]; simp only [hi_last]
          rw [hlc] at hce
          exact (EdgeGraph.mem_miss.mp htriv).2 e he hu hce
  · -- At `F.leaves[i].vertex`: no edge `F.leaves[r].edge` with `r ≥ i + 1` is incident to `v_i`.
    refine EdgeGraph.mem_miss.mpr ⟨hc_bounds, fun e he hv hce => ?_⟩
    unfold extendTrivialSuffix at hce
    cases hidx : F.leafEdges.idxOf? e with
    | none =>
      simp only [hidx] at hce
      exact (EdgeGraph.mem_miss.mp hc_miss_v).2 e he hv hce
    | some r =>
      have hr_lt : r < F.leaves.length := by
        have := (List.idxOf?_eq_some_iff.mp hidx).1
        simpa [VizingFan.leafEdges] using this
      have he_eq : e = F.leaves[r].edge := by
        have := (List.idxOf?_eq_some_iff.mp hidx).2.1
        simpa [VizingFan.leafEdges] using this.symm
      simp only [hidx] at hce
      split_ifs at hce with hcond
      · have hm_r := hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hr_lt)
        rw [he_eq, hm_r.2, Sym2.mem_iff] at hv
        rcases hv with hvc | hvr
        · exact hF.center_not_mem (hvc ▸ List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
        · have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
          have hfin := hinj (a₁ := ⟨i, by simpa [VizingFan.leafVertices] using hi⟩)
            (a₂ := ⟨r, by simpa [VizingFan.leafVertices] using hr_lt⟩)
            (by simpa [VizingFan.leafVertices] using hvr)
          have : i = r := by simpa using congrArg Fin.val hfin
          omega
      · exact (EdgeGraph.mem_miss.mp hc_miss_v).2 e he hv hce

/-! ### Case 1 and Case 2 trivial-fan reductions after flipping `Vizing-Path(F)` -/

/-- Helper: for a non-trivial Vizing fan `F`, none of `F.leaves[0].edge` or `F.leaves[r+1].edge`
(`r ≠ repeatIndex F`) lies in `P = G.vizingPath κ χ F`. -/
private theorem fan_edges_not_in_vizingPath {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F)
    (htriv : ¬ F.IsTrivial G κ χ) :
    let P := G.vizingPath κ χ F
    let j := EdgeGraph.repeatIndex F
    (F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty)).edge ∉ P ∧
    (∀ (r : ℕ) (hr : r + 1 < F.leaves.length), r ≠ j → F.leaves[r + 1].edge ∉ P) := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF htriv
  obtain ⟨hP_spec, _, _⟩ := G.vizingPath_spec hχ hF htriv
  constructor
  · intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have h0 := hF.first_uncolored
    rcases hP_spec.1.2 with ha | hb
    · have hcP := ha i hi; rw [heq, h0] at hcP; simp at hcP
    · have hcP := hb i hi; rw [heq, h0] at hcP; simp at hcP
  · intro r hr hrne hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hcr := hF.chain_color r hr
    have hcr_ne_α := hF.init_color_ne_prime hr
    have hcr_ne_ck : (F.leaves[r]'(by omega)).color ≠ F.lastColor := fun h =>
      hrne (hF.init_color_inj hχ hr hj1 (h.trans hcj.symm))
    rcases hP_spec.1.2 with ha | hb
    · have hcP := ha i hi; rw [heq, hcr] at hcP
      have h := Option.some.inj hcP; split_ifs at h
      · exact hcr_ne_α h
      · exact hcr_ne_ck h
    · have hcP := hb i hi; rw [heq, hcr] at hcP
      have h := Option.some.inj hcP; split_ifs at h
      · exact hcr_ne_ck h
      · exact hcr_ne_α h

/-- Case 1 reduction for `vizingProg`: when `F` is non-trivial and `y ≠ v_j`, the prefix fan
`Fpref = ⟨u, c_k, F.leaves.take (j + 1)⟩` is a trivial Vizing fan under `χ₁ = flipPath χ α c_k P`,
and `G.vizing κ χ F = (extendTrivialFan χ₁ Fpref, P.length + (j + 1) + 1)`. -/
theorem isVizingFan_case1_trivial {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F)
    (htriv : ¬ F.IsTrivial G κ χ)
    (hy : G.vizingPathEnd κ χ F ≠ (F.leaves[EdgeGraph.repeatIndex F]'(by
      have := (EdgeGraph.repeatIndex_spec hχ hF htriv).1; omega)).vertex) :
    let P := G.vizingPath κ χ F
    let χ₁ := flipPath χ F.prime F.lastColor P
    let j := EdgeGraph.repeatIndex F
    let Fpref : VizingFan ℕ ℕ := ⟨F.center, F.lastColor, F.leaves.take (j + 1)⟩
    G.IsVizingFan κ χ₁ Fpref ∧ Fpref.IsTrivial G κ χ₁ ∧
    G.vizing κ χ F = (EdgeGraph.extendTrivialFan χ₁ Fpref, P.length + (j + 1) + 1) := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF htriv
  have hj_lt : EdgeGraph.repeatIndex F < F.leaves.length := by omega
  obtain ⟨hP_spec, hP_ne, _⟩ := G.vizingPath_spec hχ hF htriv
  obtain ⟨hfirst_not, hfan_not⟩ := fan_edges_not_in_vizingPath hχ hF htriv
  set j := EdgeGraph.repeatIndex F
  set P := G.vizingPath κ χ F
  set χ₁ := flipPath χ F.prime F.lastColor P
  have hα_Icc : F.prime ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hF.prime_miss).1
  have hck_Icc : F.lastColor ∈ Finset.Icc 1 κ := by
    rw [← hcj]
    exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem hj_lt))).1
  have hck_miss_u1 : F.lastColor ∈ G.miss κ χ₁ F.center := by
    rw [hP_spec.miss_flipPath_start_of_miss_left hχ hck_Icc hP_ne hF.prime_miss]
    exact Finset.mem_insert_self _ _
  let Fpref : VizingFan ℕ ℕ := ⟨F.center, F.lastColor, F.leaves.take (j + 1)⟩
  have hpref_len : Fpref.leaves.length = j + 1 := by
    simp [Fpref, Nat.min_eq_left (by omega : j + 1 ≤ F.leaves.length)]
  have hpref_ne : Fpref.leaves ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [hpref_len] at this; simp at this
  have hpref_last : Fpref.lastColor = F.lastColor := by
    rw [Fpref.lastColor_eq_getElem hpref_ne]
    simp only [Fpref, hpref_len, Nat.add_sub_cancel, List.getElem_take]
    exact hcj
  have hFpref : G.IsVizingFan κ χ₁ Fpref := by
    refine ⟨hpref_ne, ?_, ?_, hck_miss_u1, ?_, ?_, ?_, ?_, Or.inl (hpref_last ▸ hck_miss_u1)⟩
    · intro hmem
      exact hF.center_not_mem (List.Sublist.subset (List.Sublist.map _ (List.take_sublist _ _)) hmem)
    · exact hF.leaves_nodup.sublist (List.Sublist.map _ (List.take_sublist _ _))
    · intro l hl
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      have hr' : r ≤ j := by rw [hpref_len] at hr; omega
      simp only [Fpref, List.getElem_take]
      have horig := hF.leaf_color_miss F.leaves[r] (List.getElem_mem (by omega))
      by_contra hnot
      obtain ⟨_, hv_end, hc_ab⟩ := hP_spec.mem_sdiff_miss_flipPath hχ hα_Icc hck_Icc horig hnot
      rcases hv_end with hvc | hvy
      · exact hF.center_not_mem (hvc ▸ List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
      · by_cases hrj : r = j
        · subst hrj; exact hy hvy.symm
        · rcases hc_ab with hcα | hcck
          · exact hF.init_color_ne_prime (by omega : r + 1 < F.leaves.length) hcα
          · exact hrj (hF.init_color_inj hχ (by omega) hj1 (hcck.trans hcj.symm))
    · intro l hl; exact hF.leaf_edges_mem l (List.mem_of_mem_take hl)
    · simp only [Fpref, List.getElem_take]
      dsimp only [χ₁]
      rw [flipPath_of_not_mem _ _ _ hfirst_not]; exact hF.first_uncolored
    · intro r hr
      rw [hpref_len] at hr
      simp only [Fpref, List.getElem_take]
      dsimp only [χ₁]
      rw [flipPath_of_not_mem _ _ _ (hfan_not r (by omega) (by omega))]
      exact hF.chain_color r (by omega)
  have htriv_pref : Fpref.IsTrivial G κ χ₁ := by
    rw [VizingFan.IsTrivial, hpref_last]; exact hck_miss_u1
  have hv : G.vizing κ χ F = (EdgeGraph.extendTrivialFan χ₁ Fpref, P.length + (j + 1) + 1) := by
    have hj_lt' : EdgeGraph.repeatIndex F < F.leaves.length := hj_lt
    simp only [EdgeGraph.vizing, htriv, ↓reduceIte]
    rw [dite_eq_left_of_eq_true (eq_true hj_lt')]
    exact ite_eq_left_iff.mpr fun h => absurd hy h
  exact ⟨hFpref, htriv_pref, hv⟩

/-- Case 2 reduction for `vizingProg`: when `F` is non-trivial and `y = v_j`, the modified fan
`Fmod = ⟨u, c_k, F.leaves.set j ⟨v_j, e_j, α⟩⟩` is a trivial Vizing fan under
`χ₁ = flipPath χ α c_k P`, and `G.vizing κ χ F = (extendTrivialFan χ₁ Fmod, P.length + k + 1)`. -/
theorem isVizingFan_case2_trivial {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F)
    (htriv : ¬ F.IsTrivial G κ χ)
    (hy : G.vizingPathEnd κ χ F = (F.leaves[EdgeGraph.repeatIndex F]'(by
      have := (EdgeGraph.repeatIndex_spec hχ hF htriv).1; omega)).vertex) :
    let P := G.vizingPath κ χ F
    let χ₁ := flipPath χ F.prime F.lastColor P
    let j := EdgeGraph.repeatIndex F
    let lj := F.leaves[j]'(by have := (EdgeGraph.repeatIndex_spec hχ hF htriv).1; omega)
    let Fmod : VizingFan ℕ ℕ := ⟨F.center, F.lastColor, F.leaves.set j ⟨lj.vertex, lj.edge, F.prime⟩⟩
    G.IsVizingFan κ χ₁ Fmod ∧ Fmod.IsTrivial G κ χ₁ ∧
    G.vizing κ χ F = (EdgeGraph.extendTrivialFan χ₁ Fmod, P.length + F.leaves.length + 1) := by
  obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF htriv
  have hj_lt : EdgeGraph.repeatIndex F < F.leaves.length := by omega
  obtain ⟨hP_spec, hP_ne, hP0⟩ := G.vizingPath_spec hχ hF htriv
  obtain ⟨hfirst_not, hfan_not⟩ := fan_edges_not_in_vizingPath hχ hF htriv
  set j := EdgeGraph.repeatIndex F
  set P := G.vizingPath κ χ F
  set χ₁ := flipPath χ F.prime F.lastColor P
  set lj := F.leaves[j]'hj_lt
  have hα_Icc : F.prime ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hF.prime_miss).1
  have hck_Icc : F.lastColor ∈ Finset.Icc 1 κ := by
    rw [← hcj]
    exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem hj_lt))).1
  have hck_miss_u1 : F.lastColor ∈ G.miss κ χ₁ F.center := by
    rw [hP_spec.miss_flipPath_start_of_miss_left hχ hck_Icc hP_ne hF.prime_miss]
    exact Finset.mem_insert_self _ _
  have hej1_color1 : χ₁ F.leaves[j + 1].edge = some F.prime := by
    have hpos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    have hmem : F.leaves[j + 1].edge ∈ P := hP0 ▸ List.getElem_mem hpos
    dsimp only [χ₁]
    rw [flipPath_of_mem _ _ _ hmem, hF.chain_color j hj1, hcj, swapColor_some_right]
  let Fmod : VizingFan ℕ ℕ := ⟨F.center, F.lastColor, F.leaves.set j ⟨lj.vertex, lj.edge, F.prime⟩⟩
  have hmod_len : Fmod.leaves.length = F.leaves.length := by simp [Fmod]
  have hmod_ne : Fmod.leaves ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [hmod_len, List.length_nil] at this
    exact hF.nonempty (List.eq_nil_of_length_eq_zero this)
  have hmod_verts : Fmod.leafVertices = F.leafVertices := by
    refine List.ext_getElem (by simp [VizingFan.leafVertices, Fmod]) fun r hr1 hr2 => ?_
    simp only [VizingFan.leafVertices, List.getElem_map, Fmod]
    by_cases hrj : r = j
    · subst hrj; simp [lj]
    · simp [List.getElem_set_ne (Ne.symm hrj)]
  have hmod_edges : ∀ (s : ℕ) (hs : s < F.leaves.length),
      (Fmod.leaves[s]'(by rw [hmod_len]; exact hs)).edge = F.leaves[s].edge := by
    intro s hs
    simp only [Fmod]
    by_cases hsj : s = j
    · subst hsj; simp [lj]
    · rw [List.getElem_set_ne (Ne.symm hsj)]
  have hmod_last : Fmod.lastColor = F.lastColor := by
    rw [Fmod.lastColor_eq_getElem hmod_ne, F.lastColor_eq_getElem hF.nonempty]
    simp only [Fmod, hmod_len]
    rw [List.getElem_set_ne (by omega : j ≠ F.leaves.length - 1)]
  have hα_miss_vj1 : F.prime ∈ G.miss κ χ₁ lj.vertex := by
    have hck_vj : F.lastColor ∈ G.miss κ χ lj.vertex :=
      hcj ▸ hF.leaf_color_miss F.leaves[j] (List.getElem_mem hj_lt)
    rw [← hy] at hck_vj ⊢
    dsimp only [χ₁]; rw [← flipPath_reverse]
    exact hP_spec.reverse.miss_flipPath_start_mem_left hχ hα_Icc hck_vj
  have hFmod : G.IsVizingFan κ χ₁ Fmod := by
    refine ⟨hmod_ne, hmod_verts ▸ hF.center_not_mem, hmod_verts ▸ hF.leaves_nodup,
      hck_miss_u1, ?_, ?_, ?_, ?_, Or.inl (hmod_last ▸ hck_miss_u1)⟩
    · intro l hl
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      rw [hmod_len] at hr
      simp only [Fmod]
      by_cases hrj : r = j
      · subst hrj; simp [hα_miss_vj1]
      · rw [List.getElem_set_ne (Ne.symm hrj)]
        have hv_ne_u : F.leaves[r].vertex ≠ F.center := fun h =>
          hF.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩)
        have hv_ne_y : F.leaves[r].vertex ≠ G.vizingPathEnd κ χ F := by
          rw [hy]; intro h
          have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
          have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafVertices] using hr⟩)
            (a₂ := ⟨j, by simpa [VizingFan.leafVertices] using hj_lt⟩)
            (by simpa [VizingFan.leafVertices] using h)
          exact hrj (by simpa using congrArg Fin.val hfin)
        rw [hP_spec.miss_flipPath_of_ne hv_ne_u hv_ne_y]
        exact hF.leaf_color_miss F.leaves[r] (List.getElem_mem hr)
    · intro l hl
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      have hrF : r < F.leaves.length := by rw [← hmod_len]; exact hr
      simp only [Fmod]
      by_cases hrj : r = j
      · subst hrj; simp [lj]; exact hF.leaf_edges_mem F.leaves[j] (List.getElem_mem hrF)
      · rw [List.getElem_set_ne (Ne.symm hrj)]
        exact hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hrF)
    · rw [hmod_edges 0 (List.length_pos_iff.mpr hF.nonempty)]
      dsimp only [χ₁]
      rw [flipPath_of_not_mem _ _ _ hfirst_not]
      exact hF.first_uncolored
    · intro r hr
      rw [hmod_len] at hr
      rw [hmod_edges (r + 1) hr]
      by_cases hrj : r = j
      · subst hrj; simp only [Fmod, List.getElem_set_self]; exact hej1_color1
      · simp only [Fmod, List.getElem_set_ne (Ne.symm hrj)]
        dsimp only [χ₁]
        rw [flipPath_of_not_mem _ _ _ (hfan_not r hr hrj)]
        exact hF.chain_color r hr
  have htriv_mod : Fmod.IsTrivial G κ χ₁ := by
    rw [VizingFan.IsTrivial, hmod_last]; exact hck_miss_u1
  have hv : G.vizing κ χ F = (EdgeGraph.extendTrivialFan χ₁ Fmod, P.length + F.leaves.length + 1) := by
    have hj_lt' : EdgeGraph.repeatIndex F < F.leaves.length := hj_lt
    have hny : ¬ (G.vizingPathEnd κ χ F ≠ F.leaves[j].vertex) := not_not.mpr hy
    simp only [EdgeGraph.vizing, htriv, ↓reduceIte]
    rw [dite_eq_left_of_eq_true (eq_true hj_lt')]
    exact ite_eq_right_iff.mpr fun h => absurd h hny
  exact ⟨hFmod, htriv_mod, hv⟩

end Vizing.FanProg
