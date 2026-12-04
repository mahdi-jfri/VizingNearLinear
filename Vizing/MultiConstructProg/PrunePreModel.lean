module

public import Vizing.MultiConstructProg.PruneModel
public import Vizing.MultiConstructProg.InitUEdges

/-!
# Pure invariants for Step 0 of Multigraph `Prune-Vizing-Fans` (`Vizing/MultiConstructProg/PrunePreModel.lean`)

Provides the pure loop invariants and step lemmas for Step 0 of multigraph `Prune-Vizing-Fans`
(`vizing-for-multi.tex:137–138`):
* `parOfAlive`: surviving unmatched list encoded by `aliveL[0 .. t - 1]`.
* `ParIdxInv`: `tag = 2` (`keyPar`) dictionary invariant during the parallel-pair elimination scan.
* `MultiPreScanInv`, `multiPreScanInv_init`, `multiPreScanInv_step_insert`,
  `multiPreScanInv_step_pair`.
* `MultiPreCompactInv` and `parOfAlive_props`.
-/

@[expose] public section

open Vizing.DS9 Vizing.EdgeGraph

namespace Vizing.MultiConstructProg

/-! ### Surviving list `parOfAlive` and `ParIdxInv` -/

/-- The surviving unmatched list `par` encoded by `aliveL[0 .. t - 1]`. -/
def parOfAlive (es : List (UEdge ℕ ℕ)) (aliveL : List ℕ) (t : ℕ) : List (UEdge ℕ ℕ) :=
  ((List.range t).filter fun j => decide (aliveL.getD j 0 = 1)).map
    fun j => es.getD j ⟨0, 0, 0, 0⟩

theorem parOfAlive_zero (es : List (UEdge ℕ ℕ)) (alive0 : List ℕ) :
    parOfAlive es alive0 0 = [] := rfl

theorem parOfAlive_succ_one {es : List (UEdge ℕ ℕ)} {alive0 : List ℕ} {t : ℕ}
    (ht : t < es.length) (hal : alive0.getD t 0 = 1) :
    parOfAlive es alive0 (t + 1) = parOfAlive es alive0 t ++ [es[t]'ht] := by
  simp only [parOfAlive, List.range_succ, List.filter_append, List.filter_cons, hal,
    decide_true, ↓reduceIte, List.filter_nil, List.map_append, List.map_cons, List.map_nil,
    List.getD_eq_getElem es _ ht]

theorem parOfAlive_succ_zero {es : List (UEdge ℕ ℕ)} {alive0 : List ℕ} {t : ℕ}
    (hal : alive0.getD t 0 ≠ 1) :
    parOfAlive es alive0 (t + 1) = parOfAlive es alive0 t := by
  simp only [parOfAlive, List.range_succ, List.filter_append, List.filter_cons,
    decide_eq_false hal, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]

theorem parOfAlive_length_le (es : List (UEdge ℕ ℕ)) (alive0 : List ℕ) (t : ℕ) :
    (parOfAlive es alive0 t).length ≤ t := by
  unfold parOfAlive
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- Dictionary `tag = 2` (`keyPar`) invariant during `multiPrunePreScanProg`: maps `keyPar u v` to
the unique index `j < t` with `aliveL[j] = 1` and `G.ends es[j].edge = s(u, v)`. -/
def ParIdxInv (G : EdgeGraph ℕ ℕ) (es : List (UEdge ℕ ℕ)) (aliveL : List ℕ)
    (t : ℕ) (ds : DictState) : Prop :=
  ∀ u v : ℕ,
    (∀ j, ds (keyPar u v) = some j →
      j < t ∧ aliveL.getD j 0 = 1 ∧ G.ends (es.getD j ⟨0, 0, 0, 0⟩).edge = s(u, v)) ∧
    (ds (keyPar u v) = none →
      ∀ j < t, aliveL.getD j 0 = 1 → G.ends (es.getD j ⟨0, 0, 0, 0⟩).edge ≠ s(u, v))

theorem parIdxInv_zero (G : EdgeGraph ℕ ℕ) (es : List (UEdge ℕ ℕ)) (aliveL : List ℕ)
    (ds : DictState) (h : ParDictClean ds) :
    ParIdxInv G es aliveL 0 ds := by
  intro u v
  exact ⟨fun j hj => by rw [h.keyPar_none u v] at hj; exact absurd hj (by simp), fun _ j hj => by omega⟩

theorem ParIdxInv.of_preservesNonPhi {G : EdgeGraph ℕ ℕ} {es : List (UEdge ℕ ℕ)}
    {aliveL : List ℕ} {t : ℕ} {ds ds' : DictState}
    (h : DictPreservesNonPhi ds ds') (hp : ParIdxInv G es aliveL t ds) :
    ParIdxInv G es aliveL t ds' := fun u v => by
  rw [h (keyPar u v) (by rw [keyPar_mod_four]; omega)]; exact hp u v

theorem ParIdxInv.of_preservesNonPsi {G : EdgeGraph ℕ ℕ} {es : List (UEdge ℕ ℕ)}
    {aliveL : List ℕ} {t : ℕ} {ds ds' : DictState}
    (h : DictPreservesNonPsi ds ds') (hp : ParIdxInv G es aliveL t ds) :
    ParIdxInv G es aliveL t ds' := fun u v => by
  rw [← h (keyPar u v) (by rw [keyPar_mod_four]; omega)]; exact hp u v

/-! ### Scan invariant `MultiPreScanInv` -/

/-- Full scan invariant for `multiPrunePreScanProg` after processing `es.take t`. -/
structure MultiPreScanInv (G : EdgeGraph ℕ ℕ) (κ α m : ℕ)
    (χ₀ : ℕ → Option ℕ) (U₀ : Finset (UComponent ℕ ℕ)) (es : List (UEdge ℕ ℕ))
    (t : ℕ) (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (aliveL : List ℕ) (ds : DictState) : Prop where
  t_le : t ≤ es.length
  alive_len : aliveL.length = m
  alive_tail : ∀ j, t ≤ j → j < m → aliveL.getD j 0 = 0
  alive_bin : ∀ j < m, aliveL.getD j 0 = 0 ∨ aliveL.getD j 0 = 1
  par_dict : ParIdxInv G es aliveL t ds
  only_kp : ParDictOnlyKeyPar ds
  isPartial : G.IsPartialColoring κ χ
  sep : G.IsSeparable κ χ U
  rem_mem : ∀ e ∈ es.drop t, UComponent.edge e ∈ U
  uEdges_sub : uEdges U ⊆ uEdges U₀
  uFans_eq : uFans U = uFans U₀
  alive_valid : ∀ (j : ℕ) (hj : j < t), aliveL.getD j 0 = 1 →
    es[j]'(by omega) ∈ uEdgesOfColor U α
  alive_not_par : ∀ (j₁ j₂ : ℕ) (h1 : j₁ < t) (h2 : j₂ < t),
    aliveL.getD j₁ 0 = 1 → aliveL.getD j₂ 0 = 1 → j₁ ≠ j₂ →
    G.ends (es[j₁]'(by omega)).edge ≠ G.ends (es[j₂]'(by omega)).edge
  alive_cover : ∀ (j : ℕ) (hj : j < t),
    es[j]'(by omega) ∈ uEdgesOfColor U α → aliveL.getD j 0 = 1
  uncol_le : (G.uncolored χ).card ≤ (G.uncolored χ₀).card
  colorCount_le : ∀ γ, G.colorCount χ γ ≤
    G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ).card)
  pot_le : 3 * (uFans U₀).card + (uEdges U₀).card ≤
    3 * ((uFans U).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ).card)) +
      (uEdges U).card

theorem multiPreScanInv_init {G : EdgeGraph ℕ ℕ} {κ α m : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)} {es : List (UEdge ℕ ℕ)}
    {ds : DictState}
    (hχ₀ : G.IsPartialColoring κ χ₀) (hU₀ : G.IsSeparable κ χ₀ U₀)
    (hes : ∀ e ∈ es, e ∈ uEdgesOfColor U₀ α) (hclean : ParDictClean ds) :
    MultiPreScanInv G κ α m χ₀ U₀ es 0 χ₀ U₀ (List.replicate m 0) ds :=
  { t_le := Nat.zero_le _
    alive_len := by simp
    alive_tail := fun j _ hj => by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    alive_bin := fun j hj => Or.inl (by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate])
    par_dict := parIdxInv_zero G es _ ds hclean
    only_kp := hclean.onlyKeyPar
    isPartial := hχ₀
    sep := hU₀
    rem_mem := fun e he => (mem_uEdgesOfColor.mp (hes e (by simpa using he))).1
    uEdges_sub := Finset.Subset.rfl
    uFans_eq := rfl
    alive_valid := fun _ hj => by omega
    alive_not_par := fun _ _ h1 => by omega
    alive_cover := fun _ hj => by omega
    uncol_le := le_rfl
    colorCount_le := fun _ => by simp
    pot_le := by simp }

/-- Pure transition for the unmatched (`parLookup = 0`) step of `multiPrunePreScanProg`. -/
theorem multiPreScanInv_step_insert {G : EdgeGraph ℕ ℕ} {κ α m : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)} {es : List (UEdge ℕ ℕ)}
    {t : ℕ} {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {aliveL : List ℕ} {ds : DictState}
    (hinv : MultiPreScanInv G κ α m χ₀ U₀ es t χ U aliveL ds)
    (ht : t < es.length) (htm : es.length ≤ m)
    (hcol_t : (es[t]'ht).color = α)
    (hnone : ds (keyPar (es[t]'ht).center (es[t]'ht).leaf) = none) :
    MultiPreScanInv G κ α m χ₀ U₀ es (t + 1) χ U (aliveL.set t 1)
      (Function.update ds (keyPar (es[t]'ht).center (es[t]'ht).leaf) (some t)) := by
  have he_t_U : UComponent.edge (es[t]'ht) ∈ U :=
    hinv.rem_mem _ (by rw [List.drop_eq_getElem_cons ht]; exact List.mem_cons_self ..)
  have he_t_val : G.IsUEdge κ χ (es[t]'ht) := hinv.sep.1 (.edge (es[t]'ht)) he_t_U
  have hal_len : aliveL.length = m := hinv.alive_len
  have hget_set : ∀ j < m, (aliveL.set t 1).getD j 0 = if j = t then 1 else aliveL.getD j 0 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simp [hal_len]; omega),
      List.getD_eq_getElem aliveL 0 (by omega)]
    by_cases h : j = t
    · subst h; simp [List.getElem_set_self]
    · simp [h, List.getElem_set_ne (Ne.symm h)]
  have hnot_par_t : ∀ (j : ℕ) (_ : j < t), aliveL.getD j 0 = 1 →
      G.ends (es[j]'(by omega)).edge ≠ G.ends (es[t]'ht).edge := by
    intro j hj hal
    have h1 := (hinv.par_dict (es[t]'ht).center (es[t]'ht).leaf).2 hnone j hj hal
    rw [List.getD_eq_getElem es _ (by omega)] at h1
    rwa [he_t_val.2.1]
  refine
    { t_le := by omega
      alive_len := by simp [hal_len]
      alive_tail := fun j hj1 hj2 => by
        rw [hget_set j hj2, ite_eq_right (fun h => by omega)]
        exact hinv.alive_tail j (by omega) hj2
      alive_bin := fun j hj => by
        rw [hget_set j hj]
        split_ifs
        · exact Or.inr rfl
        · exact hinv.alive_bin j hj
      par_dict := fun a b => by
        by_cases hk : keyPar a b = keyPar (es[t]'ht).center (es[t]'ht).leaf
        · rw [hk, Function.update_self]
          have hs : s(a, b) = s((es[t]'ht).center, (es[t]'ht).leaf) := (keyPar_eq_iff ..).mp hk
          refine ⟨fun j hj => ?_, fun h => absurd h (by simp)⟩
          injection hj with hEq; subst hEq
          refine ⟨by omega, by rw [hget_set t (by omega)]; simp, ?_⟩
          rw [List.getD_eq_getElem es _ ht, he_t_val.2.1, hs]
        · rw [Function.update_of_ne hk]
          have hns : s(a, b) ≠ s((es[t]'ht).center, (es[t]'ht).leaf) :=
            fun h => hk ((keyPar_eq_iff ..).mpr h)
          refine ⟨fun j hj => ?_, fun h0 j hj hal => ?_⟩
          · obtain ⟨hjt, halj, hendj⟩ := (hinv.par_dict a b).1 j hj
            exact ⟨by omega, by rw [hget_set j (by omega), ite_eq_right (by omega)]; exact halj, hendj⟩
          · rw [hget_set j (by omega)] at hal
            by_cases hjt : j = t
            · subst hjt; rw [List.getD_eq_getElem es _ ht, he_t_val.2.1]; exact hns.symm
            · rw [ite_eq_right hjt] at hal
              exact (hinv.par_dict a b).2 h0 j (by omega) hal
      only_kp := hinv.only_kp.update_keyPar (es[t]'ht).center (es[t]'ht).leaf (some t)
      isPartial := hinv.isPartial
      sep := hinv.sep
      rem_mem := fun e he =>
        hinv.rem_mem e (by rw [List.drop_eq_getElem_cons ht]; exact List.mem_cons_of_mem _ he)
      uEdges_sub := hinv.uEdges_sub
      uFans_eq := hinv.uFans_eq
      alive_valid := fun j hj hal => by
        rw [hget_set j (by omega)] at hal
        by_cases hjt : j = t
        · subst hjt; exact mem_uEdgesOfColor.mpr ⟨he_t_U, hcol_t⟩
        · rw [ite_eq_right hjt] at hal; exact hinv.alive_valid j (by omega) hal
      alive_not_par := fun j₁ j₂ h1 h2 hal1 hal2 hne => by
        rw [hget_set j₁ (by omega)] at hal1; rw [hget_set j₂ (by omega)] at hal2
        by_cases h1t : j₁ = t <;> by_cases h2t : j₂ = t
        · omega
        · subst h1t; rw [ite_eq_right h2t] at hal2; exact (hnot_par_t j₂ (by omega) hal2).symm
        · subst h2t; rw [ite_eq_right h1t] at hal1; exact hnot_par_t j₁ (by omega) hal1
        · rw [ite_eq_right h1t] at hal1; rw [ite_eq_right h2t] at hal2
          exact hinv.alive_not_par j₁ j₂ (by omega) (by omega) hal1 hal2 hne
      alive_cover := fun j hj hmem => by
        rw [hget_set j (by omega)]
        by_cases hjt : j = t
        · simp [hjt]
        · rw [ite_eq_right hjt]; exact hinv.alive_cover j (by omega) hmem
      uncol_le := hinv.uncol_le
      colorCount_le := hinv.colorCount_le
      pot_le := hinv.pot_le }

/-- Pure transition for the paired (`parLookup = j + 1`) step of `multiPrunePreScanProg`. -/
theorem multiPreScanInv_step_pair {G : EdgeGraph ℕ ℕ} {κ α m : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)} {es : List (UEdge ℕ ℕ)}
    {t j : ℕ} {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {aliveL : List ℕ} {ds ds' : DictState}
    (hinv : MultiPreScanInv G κ α m χ₀ U₀ es t χ U aliveL ds)
    (hes_nd : es.Nodup) (ht : t < es.length) (htm : es.length ≤ m)
    (hcol_t : (es[t]'ht).color = α)
    (hsome : ds (keyPar (es[t]'ht).center (es[t]'ht).leaf) = some j)
    (hds_tag2 : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k =
      Function.update ds (keyPar (es[t]'ht).center (es[t]'ht).leaf) none k) :
    let e_i := es[t]'ht
    let hj_lt : j < es.length := by
      have := ((hinv.par_dict e_i.center e_i.leaf).1 j hsome).1; omega
    let e_j := es[j]'hj_lt
    let χ₁ := Function.update χ e_i.edge (some α)
    let U₁ := (U.erase (.edge e_i)).erase (.edge e_j)
    j < t ∧ UComponent.edge e_i ∈ U ∧ UComponent.edge e_j ∈ U ∧ e_i ≠ e_j ∧
    e_i.edge ∈ G.edges ∧ e_j.edge ∈ G.edges ∧
    1 ≤ α ∧ α ≤ κ ∧
    (∀ x ∈ G.ends e_i.edge, α ∈ G.miss κ χ x) ∧
    MultiPreScanInv G κ α m χ₀ U₀ es (t + 1) χ₁ U₁ (aliveL.set j 0) ds' := by
  set e_i := es[t]'ht
  obtain ⟨hjt, halj, hendj⟩ := (hinv.par_dict e_i.center e_i.leaf).1 j hsome
  have hj_lt : j < es.length := by omega
  set e_j := es[j]'hj_lt
  rw [List.getD_eq_getElem es _ hj_lt] at hendj
  have he_i_U : UComponent.edge e_i ∈ U :=
    hinv.rem_mem _ (by rw [List.drop_eq_getElem_cons ht]; exact List.mem_cons_self ..)
  have he_j_col : e_j ∈ uEdgesOfColor U α := hinv.alive_valid j hjt halj
  have he_j_U : UComponent.edge e_j ∈ U := (mem_uEdgesOfColor.mp he_j_col).1
  have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
  have he_ne : e_i ≠ e_j := by
    intro h
    have hinj := List.nodup_iff_injective_getElem.mp hes_nd
    have hfin := hinj (a₁ := ⟨t, ht⟩) (a₂ := ⟨j, hj_lt⟩) h
    have : t = j := by simpa using congrArg Fin.val hfin
    omega
  have hei_val : G.IsUEdge κ χ e_i := hinv.sep.1 (.edge e_i) he_i_U
  have hej_val : G.IsUEdge κ χ e_j := hinv.sep.1 (.edge e_j) he_j_U
  have hcent_ne : e_i.center ≠ e_j.center :=
    hinv.sep.uEdge_centers_ne he_i_U he_j_U (hcol_t.trans hcol_j.symm) he_ne
  have hsym : s(e_j.center, e_j.leaf) = s(e_i.center, e_i.leaf) :=
    hej_val.2.1.symm.trans hendj
  have hjc_eq_il : e_j.center = e_i.leaf := by
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨hc, _⟩ | ⟨hc, _⟩
    · exact absurd hc.symm hcent_ne
    · exact hc
  have hα_ic : α ∈ G.miss κ χ e_i.center := hcol_t ▸ hei_val.2.2.2
  have hα_il : α ∈ G.miss κ χ e_i.leaf := by
    rw [← hjc_eq_il, ← hcol_j]; exact hej_val.2.2.2
  have hα_ends : ∀ x ∈ G.ends e_i.edge, α ∈ G.miss κ χ x := by
    intro x hx; rw [hei_val.2.1, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hα_ic
    · exact hα_il
  have hα_bounds : 1 ≤ α ∧ α ≤ κ := (mem_miss.mp hα_ic).1
  set χ₁ := Function.update χ e_i.edge (some α)
  set U₁ := (U.erase (.edge e_i)).erase (.edge e_j)
  have hχ₁_part : G.IsPartialColoring κ χ₁ :=
    hinv.isPartial.update_some hei_val.1 hei_val.2.1 hα_ic hα_il
  have hU₁_sub : U₁ ⊆ U := Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hU₁_sub_ej : U₁ ⊆ U.erase (.edge e_j) := fun g hg =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).2⟩
  have hU₁_sep : G.IsSeparable κ χ₁ U₁ := by
    apply isSeparable_update_some (hinv.sep.subset hU₁_sub) hei_val.2.1
    · intro g hg hmem
      have hg_ne : g ≠ .edge e_i := (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).1
      exact Finset.disjoint_left.mp (hinv.sep.2.1 g (hU₁_sub hg) (.edge e_i) he_i_U hg_ne) hmem
        (by simp [UComponent.edges, UEdge.edges])
    · intro hc; obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
      rw [hcol_t] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)
    · intro hc; obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
      rw [hcol_j, hjc_eq_il] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, hU₁_sub_ej hg, hgc⟩)
  have hcard_u : (uEdges U₁).card + 2 = (uEdges U).card :=
    (card_erase_two_uEdges_multi he_i_U he_j_U hcol_t hcol_j he_ne).1
  have huncol₁ : (G.uncolored χ₁).card + 1 = (G.uncolored χ).card :=
    update_some_card_uncolored hei_val.1 hei_val.2.2.1 α
  have hcc₁ : ∀ γ, G.colorCount χ₁ γ = G.colorCount χ γ + if γ = α then 1 else 0 :=
    update_some_colorCount hei_val.1 hei_val.2.2.1 α
  have hal_len : aliveL.length = m := hinv.alive_len
  have hget_set : ∀ k < m, (aliveL.set j 0).getD k 0 = if k = j then 0 else aliveL.getD k 0 := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by simp [hal_len]; omega),
      List.getD_eq_getElem aliveL 0 (by omega)]
    by_cases h : k = j
    · subst h; simp [List.getElem_set_self]
    · simp [h, List.getElem_set_ne (Ne.symm h)]
  have hU₁_edges : uEdges U₁ = ((uEdges U).erase e_i).erase e_j := by
    simp only [U₁, uEdges_erase_edge]
  have hU₁_sub_edges : uEdges U₁ ⊆ uEdges U := by
    rw [hU₁_edges]
    exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  refine ⟨hjt, he_i_U, he_j_U, he_ne, hei_val.1, hej_val.1, hα_bounds.1, hα_bounds.2, hα_ends, ?_⟩
  refine
    { t_le := by omega
      alive_len := by simp [hal_len]
      alive_tail := fun k hk1 hk2 => by
        rw [hget_set k hk2, ite_eq_right (by omega)]
        exact hinv.alive_tail k (by omega) hk2
      alive_bin := fun k hk => by
        rw [hget_set k hk]
        split_ifs
        · exact Or.inl rfl
        · exact hinv.alive_bin k hk
      par_dict := fun a b => by
        rw [hds_tag2 (keyPar a b) (keyPar_mod_four a b)]
        by_cases hk : keyPar a b = keyPar e_i.center e_i.leaf
        · rw [hk, Function.update_self]
          have hs : s(a, b) = s(e_i.center, e_i.leaf) := (keyPar_eq_iff ..).mp hk
          refine ⟨fun _ h => absurd h (by simp), fun _ k hk' hal heq => ?_⟩
          rw [hget_set k (by omega)] at hal
          by_cases hkj : k = j
          · simp [hkj] at hal
          · rw [ite_eq_right hkj] at hal
            by_cases hkt : k = t
            · rw [hkt] at hal; have := hinv.alive_tail t le_rfl (by omega); omega
            · have hk_lt : k < t := by omega
              rw [List.getD_eq_getElem es _ (by omega)] at heq
              exact hinv.alive_not_par k j hk_lt hjt hal halj hkj (heq.trans (hs.trans hendj.symm))
        · rw [Function.update_of_ne hk]
          have hns : s(a, b) ≠ s(e_i.center, e_i.leaf) := fun h => hk ((keyPar_eq_iff ..).mpr h)
          refine ⟨fun k hks => ?_, fun h0 k hk' hal => ?_⟩
          · obtain ⟨hkt, halk, hendk⟩ := (hinv.par_dict a b).1 k hks
            have hne_kj : k ≠ j := fun h => hns (hendk.symm.trans (h ▸ by
              rw [List.getD_eq_getElem es _ hj_lt]; exact hendj))
            exact ⟨by omega, by rw [hget_set k (by omega), ite_eq_right hne_kj]; exact halk, hendk⟩
          · rw [hget_set k (by omega)] at hal
            by_cases hkj : k = j
            · simp [hkj] at hal
            · rw [ite_eq_right hkj] at hal
              by_cases hkt : k = t
              · rw [hkt] at hal; have := hinv.alive_tail t le_rfl (by omega); omega
              · exact (hinv.par_dict a b).2 h0 k (by omega) hal
      only_kp := fun k hk hne => by
        rw [hds_tag2 k hk, Function.update_of_ne (hne _ _)]
        exact hinv.only_kp k hk hne
      isPartial := hχ₁_part
      sep := hU₁_sep
      rem_mem := fun e he => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
        rw [List.getElem_drop]
        have hk_lt : t + 1 + k < es.length := by
          have := List.length_drop (i := t + 1) (l := es); omega
        have hne_i : es[t + 1 + k]'hk_lt ≠ e_i := fun h => by
          have hinj := List.nodup_iff_injective_getElem.mp hes_nd
          have hfin := hinj (a₁ := ⟨t + 1 + k, hk_lt⟩) (a₂ := ⟨t, ht⟩) h
          have : t + 1 + k = t := by simpa using congrArg Fin.val hfin
          omega
        have hne_j : es[t + 1 + k]'hk_lt ≠ e_j := fun h => by
          have hinj := List.nodup_iff_injective_getElem.mp hes_nd
          have hfin := hinj (a₁ := ⟨t + 1 + k, hk_lt⟩) (a₂ := ⟨j, hj_lt⟩) h
          have : t + 1 + k = j := by simpa using congrArg Fin.val hfin
          omega
        have hmem_drop : es[t + 1 + k]'hk_lt ∈ es.drop t := by
          rw [List.drop_eq_getElem_cons ht]
          exact List.mem_cons_of_mem _ (by
            have : (es.drop (t + 1))[k]'hk = es[t + 1 + k]'hk_lt := List.getElem_drop
            rw [← this]; exact List.getElem_mem hk)
        exact Finset.mem_erase.mpr ⟨fun h => hne_j (UComponent.edge.inj h),
          Finset.mem_erase.mpr ⟨fun h => hne_i (UComponent.edge.inj h), hinv.rem_mem _ hmem_drop⟩⟩
      uEdges_sub := Finset.Subset.trans hU₁_sub_edges hinv.uEdges_sub
      uFans_eq := by simp [hinv.uFans_eq]
      alive_valid := fun k hk hal => by
        rw [hget_set k (by omega)] at hal
        by_cases hkj : k = j
        · simp [hkj] at hal
        · rw [ite_eq_right hkj] at hal
          by_cases hkt : k = t
          · rw [hkt] at hal; have := hinv.alive_tail t le_rfl (by omega); omega
          · have hk_lt : k < t := by omega
            have hv := hinv.alive_valid k hk_lt hal
            have hne_i : es[k]'(by omega) ≠ e_i := fun h => by
              have hinj := List.nodup_iff_injective_getElem.mp hes_nd
              have hfin := hinj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨t, ht⟩) h
              have : k = t := by simpa using congrArg Fin.val hfin
              omega
            have hne_j : es[k]'(by omega) ≠ e_j := fun h => by
              have hinj := List.nodup_iff_injective_getElem.mp hes_nd
              have hfin := hinj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨j, hj_lt⟩) h
              have : k = j := by simpa using congrArg Fin.val hfin
              omega
            rw [mem_uEdgesOfColor] at hv ⊢
            exact ⟨Finset.mem_erase.mpr ⟨fun h => hne_j (UComponent.edge.inj h),
              Finset.mem_erase.mpr ⟨fun h => hne_i (UComponent.edge.inj h), hv.1⟩⟩, hv.2⟩
      alive_not_par := fun k₁ k₂ h1 h2 hal1 hal2 hne => by
        rw [hget_set k₁ (by omega)] at hal1; rw [hget_set k₂ (by omega)] at hal2
        by_cases h1j : k₁ = j
        · simp [h1j] at hal1
        · rw [ite_eq_right h1j] at hal1
          by_cases h2j : k₂ = j
          · simp [h2j] at hal2
          · rw [ite_eq_right h2j] at hal2
            have h1t : k₁ < t := by
              by_contra hge
              have h1eq : k₁ = t := by omega
              rw [h1eq] at hal1; have := hinv.alive_tail t le_rfl (by omega); omega
            have h2t : k₂ < t := by
              by_contra hge
              have h2eq : k₂ = t := by omega
              rw [h2eq] at hal2; have := hinv.alive_tail t le_rfl (by omega); omega
            exact hinv.alive_not_par k₁ k₂ h1t h2t hal1 hal2 hne
      alive_cover := fun k hk hmem => by
        have hmem_e : es[k]'(by omega) ∈ uEdges U₁ := (Finset.mem_filter.mp hmem).1
        rw [hU₁_edges, Finset.mem_erase, Finset.mem_erase] at hmem_e
        obtain ⟨hne_j, hne_i, hmem_U⟩ := hmem_e
        have hkj : k ≠ j := fun h => hne_j (by subst h; rfl)
        have hkt : k ≠ t := fun h => hne_i (by subst h; rfl)
        rw [hget_set k (by omega), ite_eq_right hkj]
        exact hinv.alive_cover k (by omega)
          (mem_uEdgesOfColor.mpr ⟨mem_uEdges.mp hmem_U, (mem_uEdgesOfColor.mp hmem).2⟩)
      uncol_le := by
        show (G.uncolored χ₁).card ≤ (G.uncolored χ₀).card
        have := hinv.uncol_le; omega
      colorCount_le := fun γ => by
        show G.colorCount χ₁ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₁).card)
        have h1 := hinv.colorCount_le γ; have h2 := hcc₁ γ; have h3 := hinv.uncol_le
        split_ifs at h2 <;> omega
      pot_le := by
        show 3 * (uFans U₀).card + (uEdges U₀).card ≤
          3 * ((uFans U₁).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ₁).card)) + (uEdges U₁).card
        have h1 := hinv.pot_le
        have h2 := hinv.uncol_le
        have h3 : (uFans U₁).card = (uFans U).card := by simp [U₁]
        omega }

/-! ### Compaction invariant and post-scan properties -/

/-- Loop invariant for `multiPrunePreCompactProg` after scanning `0 .. t - 1`. -/
structure MultiPreCompactInv (G : EdgeGraph ℕ ℕ) (m : ℕ)
    (es : List (UEdge ℕ ℕ)) (alive0 : List ℕ) (t : ℕ)
    (usC vsC esC aC : List ℕ) (ds0 dsC : DictState) : Prop where
  t_le : t ≤ es.length
  us_len : usC.length = m
  vs_len : vsC.length = m
  es_len : esC.length = m
  a_len : aC.length = m
  pres : DictPreservesNonPar ds0 dsC
  only_kp : ParDictOnlyKeyPar dsC
  par_rem : ∀ a b,
    (∀ j, dsC (keyPar a b) = some j →
      t ≤ j ∧ j < es.length ∧ aC.getD j 0 = 1 ∧ G.ends (es.getD j ⟨0, 0, 0, 0⟩).edge = s(a, b)) ∧
    (dsC (keyPar a b) = none →
      ∀ j, t ≤ j → j < es.length → aC.getD j 0 = 1 →
        G.ends (es.getD j ⟨0, 0, 0, 0⟩).edge ≠ s(a, b))
  a_zero_pre : ∀ j < t, aC.getD j 0 = 0
  a_eq_post : ∀ j, t ≤ j → j < m → aC.getD j 0 = alive0.getD j 0
  out_filled : ∀ (k : ℕ) (hk : k < (parOfAlive es alive0 t).length),
    usC.getD k 0 = ((parOfAlive es alive0 t)[k]'hk).center ∧
    vsC.getD k 0 = ((parOfAlive es alive0 t)[k]'hk).leaf ∧
    esC.getD k 0 = ((parOfAlive es alive0 t)[k]'hk).edge
  mid_zero : ∀ j, (parOfAlive es alive0 t).length ≤ j → j < t →
    usC.getD j 0 = 0 ∧ vsC.getD j 0 = 0 ∧ esC.getD j 0 = 0
  rem_filled : ∀ (j : ℕ), t ≤ j → ∀ (hj2 : j < es.length),
    usC.getD j 0 = (es[j]'hj2).center ∧
    vsC.getD j 0 = (es[j]'hj2).leaf ∧
    esC.getD j 0 = (es[j]'hj2).edge
  tail_zero : ∀ j, es.length ≤ j → j < m →
    usC.getD j 0 = 0 ∧ vsC.getD j 0 = 0 ∧ esC.getD j 0 = 0

theorem parOfAlive_props {G : EdgeGraph ℕ ℕ} {κ α m : ℕ}
    {χ₀ χ' : ℕ → Option ℕ} {U₀ U' : Finset (UComponent ℕ ℕ)}
    {es : List (UEdge ℕ ℕ)} {aliveL : List ℕ} {ds : DictState}
    (hes_nd : es.Nodup) (hes_fin : es.toFinset = uEdgesOfColor U₀ α)
    (hinv : MultiPreScanInv G κ α m χ₀ U₀ es es.length χ' U' aliveL ds) :
    let es' := parOfAlive es aliveL es.length
    es'.Nodup ∧ es'.toFinset = uEdgesOfColor U' α ∧
    es'.length ≤ (uEdgesOfColor U₀ α).card ∧
    (∀ e₁ ∈ uEdgesOfColor U' α, ∀ e₂ ∈ uEdgesOfColor U' α,
      e₁ ≠ e₂ → G.ends e₁.edge ≠ G.ends e₂.edge) ∧
    (∀ e ∈ es', e.color = α) := by
  set es' := parOfAlive es aliveL es.length
  have hmem_iff : ∀ e, e ∈ es' ↔ ∃ (j : ℕ) (hj : j < es.length), aliveL.getD j 0 = 1 ∧ es[j]'hj = e := by
    intro e
    simp only [es', parOfAlive, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨j, ⟨hj, hal⟩, rfl⟩
      exact ⟨j, hj, hal, (List.getD_eq_getElem es _ hj).symm⟩
    · rintro ⟨j, hj, hal, rfl⟩
      exact ⟨j, ⟨hj, hal⟩, List.getD_eq_getElem es _ hj⟩
  have hnd : es'.Nodup := by
    unfold es' parOfAlive
    refine List.Nodup.map_on (fun j₁ h1 j₂ h2 heq => ?_) ((List.nodup_range).filter _)
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at h1 h2
    rw [List.getD_eq_getElem es _ h1.1, List.getD_eq_getElem es _ h2.1] at heq
    have hinj := List.nodup_iff_injective_getElem.mp hes_nd
    have hfin := hinj (a₁ := ⟨j₁, h1.1⟩) (a₂ := ⟨j₂, h2.1⟩) heq
    simpa using congrArg Fin.val hfin
  have hfin : es'.toFinset = uEdgesOfColor U' α := by
    ext e
    rw [List.mem_toFinset, hmem_iff]
    constructor
    · rintro ⟨j, hj, hal, rfl⟩; exact hinv.alive_valid j hj hal
    · intro he
      have he0 : e ∈ uEdgesOfColor U₀ α := uEdgesOfColor_mono hinv.uEdges_sub he
      have he_es : e ∈ es := List.mem_toFinset.mp (hes_fin.symm ▸ he0)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he_es
      exact ⟨j, hj, hinv.alive_cover j hj he, rfl⟩
  have hlen_le : es'.length ≤ (uEdgesOfColor U₀ α).card := by
    rw [← hes_fin, List.toFinset_card_of_nodup hes_nd]
    exact parOfAlive_length_le es aliveL es.length
  have hnopar : ∀ e₁ ∈ uEdgesOfColor U' α, ∀ e₂ ∈ uEdgesOfColor U' α,
      e₁ ≠ e₂ → G.ends e₁.edge ≠ G.ends e₂.edge := by
    intro e₁ h1 e₂ h2 hne
    rw [← hfin, List.mem_toFinset, hmem_iff] at h1 h2
    obtain ⟨j₁, hj₁, hal₁, rfl⟩ := h1
    obtain ⟨j₂, hj₂, hal₂, rfl⟩ := h2
    exact hinv.alive_not_par j₁ j₂ hj₁ hj₂ hal₁ hal₂ (fun h => hne (by subst h; rfl))
  have hcol : ∀ e ∈ es', e.color = α := fun e he => by
    rw [← List.mem_toFinset, hfin] at he
    exact (mem_uEdgesOfColor.mp he).2
  exact ⟨hnd, hfin, hlen_le, hnopar, hcol⟩

end Vizing.MultiConstructProg
