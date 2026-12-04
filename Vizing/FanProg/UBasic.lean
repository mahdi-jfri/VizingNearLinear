module

public import Vizing.FanProg.Basic
public import Vizing.Coloring.UAvoid
public import Vizing.DS9.UCompOps

/-!
# Pure helper lemmas for `UCompDS`-aware Vizing fan programs (Section 5.3)

Pure graph, fan, and parity lemmas supporting the Word-RAM implementations of Lemma 5.8
(`Vizing/FanProg/UAvoidFanProg.lean`) and Lemma 5.9 (`Vizing/FanProg/RotateTrivialU.lean`,
`Vizing/FanProg/VizingUProg.lean`):

* `cbarVSetState_nonempty_of_active`: `\overline{C}_U(x)` is nonempty for every active vertex `x`
  with `deg(x) + 1 ≤ κ`, in both `.simple` and `.multi` palette modes.
* `UFanBuildInv` and `uAvoidingVizingFan_eq_of_uFanBuildInv`: loop invariant and exact agreement
  with the model `EdgeGraph.uAvoidingVizingFan`.
* `vizingDamagedQuery_eq_parity` and `vizingPathEnd_lt_n`: parity characterization of
  `EdgeGraph.vizingDamagedQuery` for non-trivial fans using `|P| % 2`, so the Word-RAM program
  reads `|P|` from `altPathFlipU` and issues a single `uFindComponent` query.
* `rotateFan_zero` and `rotateFan_eq_extendTrivial_prefix`: reduction of `rotateFan χ F idx`
  (`0 < idx < |F|`) to uncoloring `F.leaves[idx].edge` followed by `extendTrivialFan` on the
  length-`idx` prefix of `F`.
-/

@[expose] public section

namespace Vizing.FanProg

open Vizing.DS9

/-! ### Non-emptiness of `\overline{C}_U(x)` for active vertices -/

/-- For any palette mode (`.simple` or `.multi`), `\overline{C}_U(x)` is nonempty for every
active vertex `x` with `deg(x) + 1 ≤ κ` whenever `U` is separable. -/
theorem cbarVSetState_nonempty_of_active {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {x : ℕ}
    (hχ : G.IsPartialColoring cCfg.κ χ) (hU : G.IsSeparable cCfg.κ χ U)
    (hxA : x ∈ activeVerts G cCfg.n) (hdeg : G.deg x + 1 ≤ cCfg.κ) :
    ((cbarVSetState cCfg G χ U).S x).Nonempty := by
  have hx_pos : 0 < G.deg x := (mem_activeVerts.mp hxA).2
  have hcap : G.deg x + 1 ≤ cCfg.mode.cap cCfg.κ (G.deg x) := by
    cases hmode : cCfg.mode with
    | simple => simp [PaletteMode.cap]
    | multi => simp only [PaletteMode.cap]; omega
  obtain ⟨c, hc⟩ := EdgeGraph.claim_5_5_inter_deg_succ hχ hU hdeg
  rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Icc] at hc
  refine ⟨c, ?_⟩
  simp only [cbarVSetState, hxA, ↓reduceIte, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_Icc]
  exact ⟨⟨hc.1.1, hc.1.2.1, le_trans hc.1.2.2 hcap⟩, hc.2⟩

/-! ### `U`-avoiding fan-construction loop invariant and model agreement -/

/-- Loop invariant for `uAvoidingVizingFanProg`: `FanBuildInv` strengthened with the condition that
every chosen leaf color satisfies `EdgeGraph.IsMissingColorResult G cCfg.κ χ U l.vertex l.color`. -/
structure UFanBuildInv (cCfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ)
    (U : Finset (UComponent ℕ ℕ)) (u v e : ℕ) (leaves : List (FanLeaf ℕ ℕ))
    (seenL : List ℕ) (done : ℕ) : Prop where
  fan : FanBuildInv cCfg G χ u v e leaves seenL done
  avoid : ∀ l ∈ leaves, EdgeGraph.IsMissingColorResult G cCfg.κ χ U l.vertex l.color

/-- Extending `leaves` by one `U`-avoiding leaf preserves `UFanBuildInv`. -/
theorem UFanBuildInv.step {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} (hsimp : G.IsSimple)
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {u v e : ℕ} (hnone : χ e = none)
    {leaves : List (FanLeaf ℕ ℕ)} {seenL : List ℕ}
    (hinv : UFanBuildInv cCfg G χ U u v e leaves seenL 0)
    {c eNext vNext cNext : ℕ}
    (hc_eq : c = (leaves.getLast hinv.fan.nonempty).color)
    (hc_not_seen : c ∉ leaves.dropLast.map (·.color))
    (heNext_mem : eNext ∈ G.edges) (heNext_ends : G.ends eNext = s(u, vNext))
    (heNext_col : χ eNext = some c)
    (hcNext_miss : cNext ∈ G.miss cCfg.κ χ vNext ∩ Finset.Icc 1 (cCfg.mode.cap cCfg.κ (G.deg vNext)))
    (hcNext_avoid : EdgeGraph.IsMissingColorResult G cCfg.κ χ U vNext cNext) :
    UFanBuildInv cCfg G χ U u v e (leaves ++ [⟨vNext, eNext, cNext⟩])
      (seenL.set c leaves.length) 0 where
  fan := hinv.fan.step hsimp hnone hc_eq hc_not_seen heNext_mem heNext_ends heNext_col hcNext_miss
  avoid := by
    intro l hl
    rw [List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.avoid l hl
    · exact hcNext_avoid

/-- No component in a valid separable collection `U` can assign a color to an inactive vertex
(a vertex outside `activeVerts G n`). -/
private theorem not_mem_assignedColors_of_not_active {G : EdgeGraph ℕ ℕ} {κ n : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    (hU : G.IsSeparable κ χ U)
    (hends : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < n)
    {x : ℕ} (hx : x ∉ activeVerts G n) (c : ℕ) :
    c ∉ assignedColors U x := by
  intro hmem
  obtain ⟨g, hgU, hgc⟩ := mem_assignedColors.mp hmem
  have hval := hU.1 g hgU
  cases g with
  | edge e₀ =>
    simp only [UComponent.colorAt, UEdge.colorAt] at hgc
    split_ifs at hgc with hxc
    subst hxc
    have hmem_e : e₀.center ∈ G.ends e₀.edge := by rw [hval.2.1]; exact Sym2.mem_mk_left _ _
    exact hx (mem_activeVerts_of_edge hval.1 hmem_e (hends _ hval.1 _ hmem_e))
  | fan f =>
    simp only [UComponent.colorAt, UFan.colorAt] at hgc
    split_ifs at hgc with h1 h2
    · subst h1
      have hmem_e : f.center ∈ G.ends f.edge₁ := by
        rw [hval.2.2.2.2.2.1]; exact Sym2.mem_mk_left _ _
      exact hx (mem_activeVerts_of_edge hval.2.2.2.2.1 hmem_e (hends _ hval.2.2.2.2.1 _ hmem_e))
    · rcases h2 with rfl | rfl
      · have hmem_e : f.leaf₁ ∈ G.ends f.edge₁ := by
          rw [hval.2.2.2.2.2.1]; exact Sym2.mem_mk_right _ _
        exact hx (mem_activeVerts_of_edge hval.2.2.2.2.1 hmem_e (hends _ hval.2.2.2.2.1 _ hmem_e))
      · have hmem_e : f.leaf₂ ∈ G.ends f.edge₂ := by
          rw [hval.2.2.2.2.2.2.2.2.1]; exact Sym2.mem_mk_right _ _
        exact hx (mem_activeVerts_of_edge hval.2.2.2.2.2.2.2.1 hmem_e
          (hends _ hval.2.2.2.2.2.2.2.1 _ hmem_e))

/-- Agreement of a completed `FanBuildInv` with `EdgeGraph.vizingFan` for any `clr : ℕ → ℕ`
agreeing with `leaves`. -/
private theorem vizingFan_eq_of_fanBuildInv_with_clr {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e α : ℕ} {leaves : List (FanLeaf ℕ ℕ)} {seenL : List ℕ}
    (hinv : FanBuildInv cCfg G χ u v e leaves seenL 1)
    {clr : ℕ → ℕ} (hclr_leaf : ∀ l ∈ leaves, clr l.vertex = l.color) :
    (⟨u, α, leaves⟩ : VizingFan ℕ ℕ) = (G.vizingFan cCfg.κ χ clr u v e α).1 := by
  have hloop : ∀ (d i fuel steps : ℕ),
      1 ≤ i → i ≤ leaves.length → leaves.length - i = d →
      G.deg u - i < fuel →
      (G.vizingFanLoop cCfg.κ χ clr u fuel (leaves.take i) steps).1 = leaves := by
    intro d
    induction d with
    | zero =>
      intro i fuel steps hi1 hile hd hfuel
      have hieq : i = leaves.length := by omega
      subst hieq
      obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      rw [List.take_length, EdgeGraph.vizingFanLoop, List.getLast?_eq_some_getLast hinv.nonempty]
      have hterm := hinv.done_term rfl
      simp only [hterm, ↓reduceIte]
    | succ d ih =>
      intro i fuel steps hi1 hile hd hfuel
      have hilt : i < leaves.length := by omega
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
      have hc_not_miss : c ∉ G.miss cCfg.κ χ u :=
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
      have hclr_i : clr leaves[i].vertex = leaves[i].color :=
        hclr_leaf leaves[i] (List.getElem_mem hilt)
      have hcond_false : ¬ (c ∈ (leaves.take i).dropLast.map (·.color) ∨ c ∈ G.miss cCfg.κ χ u) :=
        fun h => h.elim hc_not_prev hc_not_miss
      have htake_succ : leaves.take i ++ [leaves[i]'hilt] = leaves.take (i + 1) :=
        (List.take_succ_eq_append_getElem hilt).symm
      rw [EdgeGraph.vizingFanLoop, htake_last]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h => absurd h hcond_false, hedge_eq]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hu_in_next), hother, hclr_i]
      have hleaf_eq : FanLeaf.mk leaves[i].vertex leaves[i].edge leaves[i].color = leaves[i] := rfl
      rw [hleaf_eq, htake_succ]
      have hlen_le := hinv.length_le_deg
      exact ih (i + 1) fuel' (steps + 3) (by omega) (by omega) (by omega) (by omega)
  have hpos : 0 < leaves.length := List.length_pos_iff.mpr hinv.nonempty
  have htake1 : leaves.take 1 = [⟨v, e, clr v⟩] := by
    have h0 := List.head_eq_getElem_zero hinv.nonempty
    have hv0 : leaves[0].vertex = v := by rw [← h0]; exact hinv.head_v
    have he0 : leaves[0].edge = e := by rw [← h0]; exact hinv.head_e
    have hc0 : clr v = leaves[0].color := by
      rw [← hv0]; exact hclr_leaf leaves[0] (List.getElem_mem hpos)
    rw [List.take_one, List.head?_eq_some_head hinv.nonempty, Option.toList_some, h0]
    cases hl0 : leaves[0] with
    | mk lv le lc =>
      rw [hl0] at hv0 he0 hc0
      dsimp at hv0 he0 hc0
      rw [hv0, he0, hc0]
  have hlen_le := hinv.length_le_deg
  have hres := hloop (leaves.length - 1) 1 (G.deg u) 1 le_rfl hpos rfl (by omega)
  rw [htake1] at hres
  dsimp only [EdgeGraph.vizingFan]
  congr 1
  exact hres.symm

/-- Exact agreement between `uAvoidingVizingFanProg` and `EdgeGraph.uAvoidingVizingFan`:
given a completed `UFanBuildInv` (`done = 1`), there exists a valid `Missing-Color_U` function
`clr : ℕ → ℕ` such that `⟨uEdge.center, uEdge.color, leaves⟩ = (G.uAvoidingVizingFan ...).1`. -/
theorem uAvoidingVizingFan_eq_of_uFanBuildInv {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    (hends : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < cCfg.n)
    (hκ_pos : 1 ≤ cCfg.κ)
    (hdeg : ∀ x ∈ activeVerts G cCfg.n, G.deg x + 1 ≤ cCfg.κ)
    {U : Finset (UComponent ℕ ℕ)} (hU : G.IsSeparable cCfg.κ χ U)
    {uEdge : UEdge ℕ ℕ} {leaves : List (FanLeaf ℕ ℕ)} {seenL : List ℕ}
    (hinv : UFanBuildInv cCfg G χ U uEdge.center uEdge.leaf uEdge.edge leaves seenL 1) :
    ∃ clr : ℕ → ℕ, (∀ x, G.IsMissingColorResult cCfg.κ χ U x (clr x)) ∧
      (⟨uEdge.center, uEdge.color, leaves⟩ : VizingFan ℕ ℕ) =
        (G.uAvoidingVizingFan cCfg.κ χ clr uEdge).1 := by
  classical
  have hmiss_ne : ∀ x : ℕ, (G.miss cCfg.κ χ x \ assignedColors U x).Nonempty := by
    intro x
    by_cases hx : x ∈ activeVerts G cCfg.n
    · exact EdgeGraph.claim_5_5 hχ hU (hdeg x hx)
    · refine ⟨1, Finset.mem_sdiff.mpr ⟨EdgeGraph.mem_miss.mpr ⟨⟨le_rfl, hκ_pos⟩,
        fun e' he' hxe' _ => hx (mem_activeVerts_of_edge he' hxe' (hends e' he' x hxe'))⟩,
        not_mem_assignedColors_of_not_active hU hends hx 1⟩⟩
  let clr : ℕ → ℕ := fun x =>
    match leaves.find? (fun l => l.vertex == x) with
    | some l => l.color
    | none => (hmiss_ne x).choose
  have hclr_valid : ∀ x, G.IsMissingColorResult cCfg.κ χ U x (clr x) := by
    intro x
    dsimp only [clr]
    cases hfind : leaves.find? (fun l => l.vertex == x) with
    | none => exact (hmiss_ne x).choose_spec
    | some l =>
      have hl_mem : l ∈ leaves := List.mem_of_find?_eq_some hfind
      have hl_v : l.vertex = x := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      rw [← hl_v]
      exact hinv.avoid l hl_mem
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
      have hinj := List.nodup_iff_injective_getElem.mp hinv.fan.leaves_nodup
      have hfin := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
        (by simpa using hv_eq)
      have hii : i₁ = i₂ := by simpa using congrArg Fin.val hfin
      subst hii; rfl
  refine ⟨clr, hclr_valid, ?_⟩
  exact vizingFan_eq_of_fanBuildInv_with_clr hχ hinv.fan hclr_leaf

/-! ### Parity characterization of `vizingDamagedQuery` (Lemma 5.9, part 2) -/

/-- For a non-trivial Vizing fan `F`, `G.vizingDamagedQuery κ χ F` depends only on the endpoint
`y = G.vizingPathEnd κ χ F` and the parity of `|G.vizingPath κ χ F|`: odd length queries
`(y, F.prime)` and even length queries `(y, F.lastColor)`. -/
theorem vizingDamagedQuery_eq_parity {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F)
    (htriv : ¬ F.IsTrivial G κ χ) :
    G.vizingDamagedQuery κ χ F =
      (G.vizingPathEnd κ χ F,
        if (G.vizingPath κ χ F).length % 2 = 1 then F.prime else F.lastColor) := by
  obtain ⟨hP_spec, hP_ne, _⟩ := G.vizingPath_spec hχ hF htriv
  have hpos : 0 < (G.vizingPath κ χ F).length := List.length_pos_iff.mpr hP_ne
  have hα_ne_ck : F.prime ≠ F.lastColor := fun h =>
    htriv (by rw [VizingFan.IsTrivial, ← h]; exact hF.prime_miss)
  obtain ⟨vs, hwalk, hhead, hlast, _⟩ := hP_spec.1.1
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = F.center := by
    cases vs with
    | nil => simp at hhead
    | cons v t => simp at hhead; exact hhead
  have halt : EdgeGraph.AltColors χ F.lastColor F.prime (G.vizingPath κ χ F) := by
    rcases hP_spec.1.2 with ha | hb
    · exfalso
      have h0 := ha 0 hpos
      simp only [Nat.zero_mod, ↓reduceIte] at h0
      have hs := hwalk.step 0 hpos
      have hu_mem : F.center ∈ G.ends (G.vizingPath κ χ F)[0] := by
        rw [hs.2, hvs0]; exact Sym2.mem_mk_left _ _
      exact (EdgeGraph.mem_miss.mp hF.prime_miss).2 _ hs.1 hu_mem h0
    · exact hb
  have hend_miss := altPath_end_missing hP_spec hP_ne hα_ne_ck (Or.inr ⟨rfl, rfl⟩)
    hwalk hlast halt
  simp only [EdgeGraph.vizingDamagedQuery, htriv, ↓reduceIte]
  congr 1
  by_cases hodd : (G.vizingPath κ χ F).length % 2 = 1
  · have hne0 : (G.vizingPath κ χ F).length % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at hend_miss
    simp only [hodd, hend_miss, ↓reduceIte]
  · have hev : (G.vizingPath κ χ F).length % 2 = 0 := by omega
    have hα_not_miss : F.prime ∉ G.miss κ χ (G.vizingPathEnd κ χ F) := by
      have hy_eq : vs[(G.vizingPath κ χ F).length]'(by rw [hwalk.length_eq]; omega) =
          G.vizingPathEnd κ χ F := walkVertices_last hwalk hlast
      have hstep := hwalk.step ((G.vizingPath κ χ F).length - 1) (by omega)
      have hy_inc : G.vizingPathEnd κ χ F ∈ G.ends (G.vizingPath κ χ F)[(G.vizingPath κ χ F).length - 1] := by
        have h2 := hstep.2
        have hidx : (G.vizingPath κ χ F).length - 1 + 1 = (G.vizingPath κ χ F).length := by omega
        simp only [hidx, hy_eq] at h2
        exact h2 ▸ Sym2.mem_mk_right _ _
      have hclast := halt ((G.vizingPath κ χ F).length - 1) (by omega)
      have hp' : ((G.vizingPath κ χ F).length - 1) % 2 = 1 := by omega
      simp only [hp', one_ne_zero, ↓reduceIte] at hclast
      exact fun hm => (EdgeGraph.mem_miss.mp hm).2 _ hstep.1 hy_inc hclast
    simp only [hodd, hα_not_miss, ↓reduceIte]

/-- For a non-trivial Vizing fan `F`, the endpoint `G.vizingPathEnd κ χ F` is an endpoint of the
last edge of `P` and hence `< n`. -/
theorem vizingPathEnd_lt_n {G : EdgeGraph ℕ ℕ} {κ n : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < n)
    {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F) (htriv : ¬ F.IsTrivial G κ χ) :
    G.vizingPathEnd κ χ F < n := by
  obtain ⟨hP_spec, hP_ne, _⟩ := G.vizingPath_spec hχ hF htriv
  have hpos : 0 < (G.vizingPath κ χ F).length := List.length_pos_iff.mpr hP_ne
  obtain ⟨vs, hwalk, _, hlast, _⟩ := hP_spec.1.1
  have hy_eq : vs[(G.vizingPath κ χ F).length]'(by rw [hwalk.length_eq]; omega) =
      G.vizingPathEnd κ χ F := walkVertices_last hwalk hlast
  have hstep := hwalk.step ((G.vizingPath κ χ F).length - 1) (by omega)
  have hy_inc : G.vizingPathEnd κ χ F ∈ G.ends (G.vizingPath κ χ F)[(G.vizingPath κ χ F).length - 1] := by
    have h2 := hstep.2
    have hidx : (G.vizingPath κ χ F).length - 1 + 1 = (G.vizingPath κ χ F).length := by omega
    simp only [hidx, hy_eq] at h2
    exact h2 ▸ Sym2.mem_mk_right _ _
  exact hends _ hstep.1 _ hy_inc

/-! ### Prefix-rotation reduction for `rotateFanUProg` (Lemma 5.9, part 1) -/

/-- Rotating a Vizing fan to index `0` leaves the coloring unchanged. -/
theorem rotateFan_zero {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F) :
    EdgeGraph.rotateFan χ F 0 = χ := by
  funext e
  simp only [EdgeGraph.rotateFan]
  cases hidx : F.leafEdges.idxOf? e with
  | none => rfl
  | some r =>
    have hr_lt : r < F.leaves.length := by
      simpa [VizingFan.leafEdges] using (List.idxOf?_eq_some_iff.mp hidx).1
    have he_eq : e = F.leaves[r].edge := by
      simpa [VizingFan.leafEdges] using (List.idxOf?_eq_some_iff.mp hidx).2.1.symm
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.not_lt_zero, false_and, ↓reduceDIte, ↓reduceIte]
      rw [he_eq]
      exact hF.first_uncolored.symm
    · simp only [Nat.not_lt_zero, false_and, ↓reduceDIte, hr0, ↓reduceIte]

/-- Uncoloring a single edge only enlarges `G.miss κ χ x`. -/
private theorem miss_subset_update_none {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (e x : ℕ) : G.miss κ χ x ⊆ G.miss κ (Function.update χ e none) x := by
  intro c hc
  rw [EdgeGraph.mem_miss] at hc ⊢
  refine ⟨hc.1, fun e' he' hxe' hc' => ?_⟩
  by_cases h : e' = e
  · subst h; simp at hc'
  · rw [Function.update_of_ne h] at hc'
    exact hc.2 e' he' hxe' hc'

/-- Rotating a Vizing fan `F` to index `idx` (`0 < idx < F.leaves.length`) is identical to first
uncoloring `F.leaves[idx].edge` (obtaining `χ₀`), which makes the length-`idx` prefix fan
`Fpref = ⟨F.center, F.prime, F.leaves.take idx⟩` a trivial Vizing fan under `χ₀`, and then
applying `extendTrivialFan χ₀ Fpref`. -/
theorem rotateFan_eq_extendTrivial_prefix {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F)
    {idx : ℕ} (hidx_pos : 0 < idx) (hidx_lt : idx < F.leaves.length) :
    let χ₀ := Function.update χ F.leaves[idx].edge none
    let Fpref : VizingFan ℕ ℕ := ⟨F.center, F.prime, F.leaves.take idx⟩
    G.IsVizingFan κ χ₀ Fpref ∧ Fpref.IsTrivial G κ χ₀ ∧
    EdgeGraph.extendTrivialFan χ₀ Fpref = EdgeGraph.rotateFan χ F idx := by
  set χ₀ := Function.update χ F.leaves[idx].edge none
  let Fpref : VizingFan ℕ ℕ := ⟨F.center, F.prime, F.leaves.take idx⟩
  have hpref_len : Fpref.leaves.length = idx := by
    simp [Fpref, Nat.min_eq_left (Nat.le_of_lt hidx_lt)]
  have hpref_ne : Fpref.leaves ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [hpref_len, List.length_nil] at this; omega
  have hpref_last : Fpref.lastColor = (F.leaves[idx - 1]'(by omega)).color := by
    rw [Fpref.lastColor_eq_getElem hpref_ne]
    simp only [Fpref, hpref_len, List.getElem_take]
  have hchain_idx : χ F.leaves[idx].edge = some (F.leaves[idx - 1]'(by omega)).color := by
    have := hF.chain_color (idx - 1) (by omega)
    simpa only [show idx - 1 + 1 = idx by omega] using this
  have hm_idx := hF.leaf_edges_mem F.leaves[idx] (List.getElem_mem hidx_lt)
  have hu_idx : F.center ∈ G.ends F.leaves[idx].edge := by
    rw [hm_idx.2]; exact Sym2.mem_mk_left _ _
  have hlast_miss : (F.leaves[idx - 1]'(by omega)).color ∈ G.miss κ χ₀ F.center := by
    rw [EdgeGraph.mem_miss]
    refine ⟨(EdgeGraph.mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem (by omega)))).1,
      fun e' he' hu' hc' => ?_⟩
    by_cases heq : e' = F.leaves[idx].edge
    · subst heq; simp [χ₀] at hc'
    · dsimp only [χ₀] at hc'
      rw [Function.update_of_ne heq] at hc'
      exact heq (hχ.eq_of_mem_ends_color he' hm_idx.1 hu' hu_idx hc' hchain_idx)
  have hedge_ne : ∀ (r : ℕ) (hr : r < idx), F.leaves[r].edge ≠ F.leaves[idx].edge := by
    intro r hr heq
    have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
    have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafEdges] using Nat.lt_trans hr hidx_lt⟩)
      (a₂ := ⟨idx, by simpa [VizingFan.leafEdges] using hidx_lt⟩)
      (by simpa [VizingFan.leafEdges] using heq)
    have : r = idx := by simpa using congrArg Fin.val hfin
    omega
  have hFpref : G.IsVizingFan κ χ₀ Fpref := by
    refine ⟨hpref_ne, ?_, ?_, miss_subset_update_none _ _ hF.prime_miss, ?_, ?_, ?_, ?_,
      Or.inl (hpref_last ▸ hlast_miss)⟩
    · intro hmem
      exact hF.center_not_mem (List.Sublist.subset (List.Sublist.map _ (List.take_sublist _ _)) hmem)
    · exact hF.leaves_nodup.sublist (List.Sublist.map _ (List.take_sublist _ _))
    · intro l hl
      exact miss_subset_update_none _ _ (hF.leaf_color_miss l (List.mem_of_mem_take hl))
    · intro l hl
      exact hF.leaf_edges_mem l (List.mem_of_mem_take hl)
    · simp only [Fpref, List.getElem_take]
      dsimp only [χ₀]
      rw [Function.update_of_ne (hedge_ne 0 hidx_pos)]
      exact hF.first_uncolored
    · intro r hr
      rw [hpref_len] at hr
      simp only [Fpref, List.getElem_take]
      dsimp only [χ₀]
      rw [Function.update_of_ne (hedge_ne (r + 1) hr)]
      exact hF.chain_color r (Nat.lt_trans hr hidx_lt)
  have htriv_pref : Fpref.IsTrivial G κ χ₀ := by
    rw [VizingFan.IsTrivial, hpref_last]; exact hlast_miss
  have hext_eq : EdgeGraph.extendTrivialFan χ₀ Fpref = EdgeGraph.rotateFan χ F idx := by
    funext e
    by_cases hmem : e ∈ F.leafEdges
    · obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hmem
      have hrF : r < F.leaves.length := by simpa [VizingFan.leafEdges] using hr
      have he_eq : e = F.leaves[r].edge := by simpa [VizingFan.leafEdges] using heq.symm
      subst he_eq
      by_cases hri : r < idx
      · rw [EdgeGraph.rotateFan_leafEdge_lt hF hri hrF]
        have hr_pref : r < Fpref.leaves.length := by rw [hpref_len]; exact hri
        have hidx_p : Fpref.leafEdges.idxOf? F.leaves[r].edge = some r := by
          rw [List.idxOf?_eq_some_iff]
          refine ⟨by simpa [VizingFan.leafEdges] using hr_pref, by simp [VizingFan.leafEdges, Fpref],
            fun j hj hej => ?_⟩
          have hj_lt : j < idx := Nat.lt_trans hj hri
          simp only [VizingFan.leafEdges, List.getElem_map, Fpref, List.getElem_take] at hej
          have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
          have hfin := hinj (a₁ := ⟨j, by simpa [VizingFan.leafEdges] using Nat.lt_trans hj_lt hidx_lt⟩)
            (a₂ := ⟨r, by simpa [VizingFan.leafEdges] using hrF⟩)
            (by simpa [VizingFan.leafEdges] using hej)
          have : j = r := by simpa using congrArg Fin.val hfin
          omega
        simp [EdgeGraph.extendTrivialFan, hidx_p, hri, hrF, Fpref]
      · have hnot_pref : F.leaves[r].edge ∉ Fpref.leafEdges := by
          intro hmp
          obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmp
          have hj_lt : j < idx := by simpa [VizingFan.leafEdges, hpref_len] using hj
          simp only [VizingFan.leafEdges, List.getElem_map, Fpref, List.getElem_take] at hje
          have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
          have hfin := hinj (a₁ := ⟨j, by simpa [VizingFan.leafEdges] using Nat.lt_trans hj_lt hidx_lt⟩)
            (a₂ := ⟨r, by simpa [VizingFan.leafEdges] using hrF⟩)
            (by simpa [VizingFan.leafEdges] using hje)
          have : j = r := by simpa using congrArg Fin.val hfin
          omega
        have hidx_none : Fpref.leafEdges.idxOf? F.leaves[r].edge = none :=
          List.idxOf?_eq_none_iff.mpr hnot_pref
        simp only [EdgeGraph.extendTrivialFan, hidx_none]
        by_cases hreq : r = idx
        · subst hreq
          rw [EdgeGraph.rotateFan_leafEdge_eq hF hidx_lt]
          simp [χ₀]
        · have hir : idx < r := by omega
          rw [EdgeGraph.rotateFan_leafEdge_gt hF hir hrF]
          have hne_e : F.leaves[r].edge ≠ F.leaves[idx].edge := by
            intro heq
            have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
            have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafEdges] using hrF⟩)
              (a₂ := ⟨idx, by simpa [VizingFan.leafEdges] using hidx_lt⟩)
              (by simpa [VizingFan.leafEdges] using heq)
            have : r = idx := by simpa using congrArg Fin.val hfin
            omega
          exact Function.update_of_ne hne_e none χ
    · have hnot_pref : e ∉ Fpref.leafEdges := fun h =>
        hmem (List.Sublist.subset (List.Sublist.map _ (List.take_sublist _ _)) h)
      have hne_idx : e ≠ F.leaves[idx].edge := fun h =>
        hmem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hidx_lt, rfl⟩)
      rw [EdgeGraph.rotateFan_of_not_mem χ F idx hmem]
      simp only [EdgeGraph.extendTrivialFan, List.idxOf?_eq_none_iff.mpr hnot_pref, χ₀]
      exact Function.update_of_ne hne_idx none χ
  exact ⟨hFpref, htriv_pref, hext_eq⟩

end Vizing.FanProg
