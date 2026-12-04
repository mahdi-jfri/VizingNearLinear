module

public import Vizing.Sec3Prog.BipColorBaseOps

/-!
# Base bipartite coloring: constant-time edge color updates

Implements and verifies `O(1)` edge color updates on `bipBase` (`Vizing/Sec3Prog/BipColorDef.lean`):

* `dllInsert` and `dllRemove`: `O(1)` intrusive doubly-linked list helpers for color classes.
* `bipBaseUncolor`: uncolors edge `e` (no-op if already `none`) in `O(1)`, updating `basePhi`,
  `baseInc`, `colorCount`, the color-class DLL, and `baseMiss` (`vsets`).
* `bipBaseColor`: colors an uncolored edge `e` with `c ∈ G.miss Δ χ u ∩ G.miss Δ χ v` in `O(1)`.
* `bipBaseSetColor`: sets `χ e` to `none` (when `newC = 0`) or `some newC` (when `1 ≤ newC ≤ Δ`
  is missing at both endpoints of `e` under `Function.update χ e none`) in `O(1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Pure state-update lemmas for `colorCount`, `vsets`, and `baseInc` -/

theorem isPartial_update_none {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (hpart : G.IsPartialColoring Δ χ) (e : Fin m) :
    G.IsPartialColoring Δ (Function.update χ e none) := by
  refine ⟨fun f hf c hc => ?_, fun f₁ hf₁ f₂ hf₂ hne hadj c hc₁ hc₂ => ?_⟩
  · by_cases hfe : f = e
    · subst hfe; rw [Function.update_self] at hc; simp at hc
    · rw [Function.update_of_ne hfe] at hc; exact hpart.1 f hf c hc
  · have hsub : ∀ f, Function.update χ e none f = some c → χ f = some c := fun f hf => by
      by_cases hfe : f = e
      · subst hfe; rw [Function.update_self] at hf; simp at hf
      · rwa [Function.update_of_ne hfe] at hf
    exact hpart.2 f₁ hf₁ f₂ hf₂ hne hadj c (hsub f₁ hc₁) (hsub f₂ hc₂)

theorem bipBaseCCFun_update_none {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (huniv : G.edges = Finset.univ)
    {e : Fin m} {c : ℕ} (hc1 : 1 ≤ c) (hce : χ e = some c) :
    0 < bipBaseCCFun G χ (c - 1) ∧
    bipBaseCCFun G (Function.update χ e none) =
      Function.update (bipBaseCCFun G χ) (c - 1) (bipBaseCCFun G χ (c - 1) - 1) := by
  have he_mem : e ∈ G.colorClass χ c :=
    mem_colorClass.mpr ⟨by rw [huniv]; exact Finset.mem_univ _, hce⟩
  have hpos : 0 < bipBaseCCFun G χ (c - 1) := by
    unfold bipBaseCCFun EdgeGraph.colorCount
    rw [show c - 1 + 1 = c by omega]
    exact Finset.card_pos.mpr ⟨e, he_mem⟩
  refine ⟨hpos, ?_⟩
  funext k
  unfold bipBaseCCFun EdgeGraph.colorCount
  by_cases hk : k = c - 1
  · subst hk
    rw [Function.update_self, show c - 1 + 1 = c by omega]
    have her : G.colorClass (Function.update χ e none) c = (G.colorClass χ c).erase e := by
      ext f
      simp only [mem_colorClass, huniv, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hfe : f = e
      · subst hfe; simp [Function.update_self]
      · simp [hfe]
    rw [her, Finset.card_erase_of_mem he_mem]
  · rw [Function.update_of_ne hk]
    congr 1; ext f
    simp only [mem_colorClass, huniv, Finset.mem_univ, true_and]
    by_cases hfe : f = e
    · subst hfe; simp only [Function.update_self, reduceCtorEq, false_iff, hce, Option.some.injEq]
      omega
    · rw [Function.update_of_ne hfe]

theorem bipBaseCCFun_update_some {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (huniv : G.edges = Finset.univ)
    {e : Fin m} {c : ℕ} (hc1 : 1 ≤ c) (huncol : χ e = none) :
    bipBaseCCFun G χ (c - 1) < m ∧
    bipBaseCCFun G (Function.update χ e (some c)) =
      Function.update (bipBaseCCFun G χ) (c - 1) (bipBaseCCFun G χ (c - 1) + 1) := by
  have he_not : e ∉ G.colorClass χ c := fun hm => by
    have := (mem_colorClass.mp hm).2; rw [huncol] at this; simp at this
  have hlt : bipBaseCCFun G χ (c - 1) < m := by
    unfold bipBaseCCFun EdgeGraph.colorCount
    rw [show c - 1 + 1 = c by omega]
    have hss : G.colorClass χ c ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.subset_univ _, fun heq => he_not (by rw [heq]; exact Finset.mem_univ _)⟩
    calc (G.colorClass χ c).card < (Finset.univ : Finset (Fin m)).card := Finset.card_lt_card hss
      _ = m := by simp
  refine ⟨hlt, ?_⟩
  funext k
  unfold bipBaseCCFun EdgeGraph.colorCount
  by_cases hk : k = c - 1
  · subst hk
    rw [Function.update_self, show c - 1 + 1 = c by omega]
    have hins : G.colorClass (Function.update χ e (some c)) c = insert e (G.colorClass χ c) := by
      ext f
      simp only [mem_colorClass, huniv, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hfe : f = e
      · subst hfe; simp [Function.update_self]
      · simp [hfe]
    rw [hins, Finset.card_insert_of_notMem he_not]
  · rw [Function.update_of_ne hk]
    congr 1; ext f
    simp only [mem_colorClass, huniv, Finset.mem_univ, true_and]
    by_cases hfe : f = e
    · subst hfe; simp only [Function.update_self, Option.some.injEq, huncol, reduceCtorEq, iff_false]
      omega
    · rw [Function.update_of_ne hfe]

theorem miss_update_none_of_mem {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (hpart : G.IsPartialColoring Δ χ) (huniv : G.edges = Finset.univ)
    {e : Fin m} {c : ℕ} (hc : c ∈ Finset.Icc 1 Δ) (hce : χ e = some c)
    {w : Fin n} (hw : w ∈ G.ends e) :
    G.miss Δ (Function.update χ e none) w = insert c (G.miss Δ χ w) := by
  ext c'
  rw [Finset.mem_insert, mem_miss, mem_miss]
  constructor
  · rintro ⟨hc', hno⟩
    by_cases hcc : c' = c
    · exact Or.inl hcc
    · right
      refine ⟨hc', fun f hf hfw hfc => hno f hf hfw ?_⟩
      have hfe : f ≠ e := fun h => by subst h; rw [hce] at hfc; exact hcc (Option.some.inj hfc).symm
      rwa [Function.update_of_ne hfe]
  · rintro (rfl | ⟨hc', hno⟩)
    · refine ⟨Finset.mem_Icc.mp hc, fun f hf hfw hfc => ?_⟩
      have hfe : f ≠ e := fun h => by subst h; rw [Function.update_self] at hfc; simp at hfc
      rw [Function.update_of_ne hfe] at hfc
      exact hpart.2 f hf e (by rw [huniv]; exact Finset.mem_univ _) hfe ⟨w, hfw, hw⟩ c' hfc hce
    · refine ⟨hc', fun f hf hfw hfc => ?_⟩
      have hfe : f ≠ e := fun h => by subst h; rw [Function.update_self] at hfc; simp at hfc
      rw [Function.update_of_ne hfe] at hfc
      exact hno f hf hfw hfc

theorem miss_update_some_of_mem {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (huniv : G.edges = Finset.univ)
    {e : Fin m} {c : ℕ} (huncol : χ e = none)
    {w : Fin n} (hw : w ∈ G.ends e) :
    G.miss Δ (Function.update χ e (some c)) w = (G.miss Δ χ w).erase c := by
  ext c'
  rw [Finset.mem_erase, mem_miss, mem_miss]
  constructor
  · rintro ⟨hc', hno⟩
    refine ⟨fun hcc => ?_, hc', fun f hf hfw hfc => ?_⟩
    · subst hcc
      exact hno e (by rw [huniv]; exact Finset.mem_univ _) hw (Function.update_self e (some c') χ)
    · have hfe : f ≠ e := fun h => by subst h; rw [huncol] at hfc; simp at hfc
      exact hno f hf hfw (by rwa [Function.update_of_ne hfe])
  · rintro ⟨hne, hc', hno⟩
    refine ⟨hc', fun f hf hfw hfc => ?_⟩
    by_cases hfe : f = e
    · subst hfe; rw [Function.update_self] at hfc; exact hne (Option.some.inj hfc).symm
    · rw [Function.update_of_ne hfe] at hfc; exact hno f hf hfw hfc

theorem bipBaseVSetState_update_none {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (hpart : G.IsPartialColoring Δ χ) (huniv : G.edges = Finset.univ)
    {e : Fin m} {u v : Fin n} (hends : G.ends e = s(u, v))
    {c : ℕ} (hc : c ∈ Finset.Icc 1 Δ) (hce : χ e = some c) :
    vsetsInsertState (vsetsInsertState (bipBaseVSetState G Δ χ) u.1 c) v.1 c =
      bipBaseVSetState G Δ (Function.update χ e none) := by
  have hu_mem : u ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_left _ _
  have hv_mem : v ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_right _ _
  have hu_deg : 0 < G.deg u := Finset.card_pos.mpr ⟨e, mem_incident.mpr ⟨by rw [huniv]; exact Finset.mem_univ _, hu_mem⟩⟩
  have hv_deg : 0 < G.deg v := Finset.card_pos.mpr ⟨e, mem_incident.mpr ⟨by rw [huniv]; exact Finset.mem_univ _, hv_mem⟩⟩
  have hu_T : u.1 ∈ (bipBaseVSetState G Δ χ).T :=
    Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_deg⟩, rfl⟩
  have hv_T : v.1 ∈ (bipBaseVSetState G Δ χ).T :=
    Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_deg⟩, rfl⟩
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  have huv : u.1 ≠ v.1 := fun h => G.ne_of_ends_eq (by rw [huniv]; exact Finset.mem_univ _) hends (Fin.ext h)
  -- Helper: inserting `c` into `st.S w` when `w ∈ G.ends e` matches `miss_update_none_of_mem`
  have hins_eq : ∀ (w : Fin n) (hw : w ∈ G.ends e),
      (if c ≤ G.deg w then insert c (G.miss Δ χ w ∩ Finset.Icc 1 (G.deg w))
       else G.miss Δ χ w ∩ Finset.Icc 1 (G.deg w)) =
      G.miss Δ (Function.update χ e none) w ∩ Finset.Icc 1 (G.deg w) := by
    intro w hw
    rw [miss_update_none_of_mem hpart huniv hc hce hw]
    ext c'
    split_ifs with hcd
    · simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hc1, hcd⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · omega
        · exact ⟨h1, h2⟩
  have hT_one : ∀ (st : VSetState) (x : ℕ), (vsetsInsertState st x c).T = st.T := fun st x => by
    unfold vsetsInsertState; split_ifs <;> rfl
  have hcap_one : ∀ (st : VSetState) (x : ℕ), (vsetsInsertState st x c).cap = st.cap := fun st x => by
    unfold vsetsInsertState; split_ifs <;> rfl
  have hS_one : ∀ (st : VSetState) (x w : ℕ),
      (vsetsInsertState st x c).S w =
        if w = x ∧ x ∈ st.T ∧ 1 ≤ c ∧ c ≤ st.cap x then insert c (st.S x) else st.S w := fun st x w => by
    unfold vsetsInsertState
    by_cases hcond : x ∈ st.T ∧ 1 ≤ c ∧ c ≤ st.cap x
    · simp only [hcond, ↓reduceIte, and_true]
      by_cases hwx : w = x
      · subst hwx; simp [Function.update_self]
      · simp [hwx]
    · simp only [hcond, and_false, ↓reduceIte]
  have hT_eq : (vsetsInsertState (vsetsInsertState (bipBaseVSetState G Δ χ) u.1 c) v.1 c).T =
      (bipBaseVSetState G Δ (Function.update χ e none)).T := by
    rw [hT_one, hT_one]; rfl
  have hcap_eq : (vsetsInsertState (vsetsInsertState (bipBaseVSetState G Δ χ) u.1 c) v.1 c).cap =
      (bipBaseVSetState G Δ (Function.update χ e none)).cap := by
    rw [hcap_one, hcap_one]; rfl
  cases h1 : vsetsInsertState (vsetsInsertState (bipBaseVSetState G Δ χ) u.1 c) v.1 c with
  | mk T1 cap1 S1 =>
  rw [h1] at hT_eq hcap_eq
  dsimp only at hT_eq hcap_eq
  have hS_eq : S1 = (bipBaseVSetState G Δ (Function.update χ e none)).S := by
    funext w
    have hS_w : S1 w = (vsetsInsertState (vsetsInsertState (bipBaseVSetState G Δ χ) u.1 c) v.1 c).S w := by
      rw [h1]
    rw [hS_w, hS_one, hT_one, hcap_one, hS_one, hS_one]
    by_cases hwv : w = v.1
    · subst hwv
      have hcap_v : (bipBaseVSetState G Δ χ).cap v.1 = G.deg v := by simp [bipBaseVSetState, v.2]
      have hvu : v.1 ≠ u.1 := Ne.symm huv
      simp only [hvu, false_and, ↓reduceIte, true_and, hv_T, hc1, hcap_v]
      simpa [bipBaseVSetState, v.2] using hins_eq v hv_mem
    · simp only [hwv, false_and, ↓reduceIte]
      by_cases hwu : w = u.1
      · subst hwu
        have hcap_u : (bipBaseVSetState G Δ χ).cap u.1 = G.deg u := by simp [bipBaseVSetState, u.2]
        simp only [true_and, hu_T, hc1, hcap_u]
        simpa [bipBaseVSetState, u.2] using hins_eq u hu_mem
      · simp only [hwu, false_and, ↓reduceIte, bipBaseVSetState]
        split_ifs with hwn
        · have hnot : (⟨w, hwn⟩ : Fin n) ∉ G.ends e := by
            rw [hends, Sym2.mem_iff]; rintro (h | h)
            · exact hwu (congrArg Fin.val h)
            · exact hwv (congrArg Fin.val h)
          rw [miss_update_of_not_mem hnot none]
        · rfl
  cases h2 : bipBaseVSetState G Δ (Function.update χ e none) with
  | mk T2 cap2 S2 =>
  rw [h2] at hT_eq hcap_eq hS_eq
  simp only [VSetState.mk.injEq]
  exact ⟨hT_eq, hcap_eq, hS_eq⟩

theorem bipBaseVSetState_update_some {n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (huniv : G.edges = Finset.univ)
    {e : Fin m} {u v : Fin n} (hends : G.ends e = s(u, v))
    {c : ℕ} (huncol : χ e = none) :
    vsetsDeleteState (vsetsDeleteState (bipBaseVSetState G Δ χ) u.1 c) v.1 c =
      bipBaseVSetState G Δ (Function.update χ e (some c)) := by
  have hu_mem : u ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_left _ _
  have hv_mem : v ∈ G.ends e := by rw [hends]; exact Sym2.mem_mk_right _ _
  have huv : u.1 ≠ v.1 := fun h => G.ne_of_ends_eq (by rw [huniv]; exact Finset.mem_univ _) hends (Fin.ext h)
  simp only [vsetsDeleteState, bipBaseVSetState, VSetState.mk.injEq, true_and]
  funext w
  by_cases hwv : w = v.1
  · subst hwv
    simp only [Function.update_self, Function.update_of_ne (Ne.symm huv), v.2, ↓reduceDIte, Fin.eta]
    rw [miss_update_some_of_mem huniv huncol hv_mem, Finset.erase_inter]
  · rw [Function.update_of_ne hwv]
    by_cases hwu : w = u.1
    · subst hwu
      simp only [Function.update_self, u.2, ↓reduceDIte, Fin.eta]
      rw [miss_update_some_of_mem huniv huncol hu_mem, Finset.erase_inter]
    · rw [Function.update_of_ne hwu]
      split_ifs with hwn
      · have hnot : (⟨w, hwn⟩ : Fin n) ∉ G.ends e := by
          rw [hends, Sym2.mem_iff]; rintro (h | h)
          · exact hwu (congrArg Fin.val h)
          · exact hwv (congrArg Fin.val h)
        rw [miss_update_of_not_mem hnot (some c)]
      · rfl

private theorem bip_mul_add_sub_lt {u n c Δ : ℕ} (hu : u < n) (hc1 : 1 ≤ c) (hc2 : c ≤ Δ) :
    u * Δ + (c - 1) < n * Δ := by
  calc u * Δ + (c - 1) < u * Δ + Δ := by omega
    _ = (u + 1) * Δ := by ring
    _ ≤ n * Δ := Nat.mul_le_mul_right Δ hu

private theorem bip_slot_inj {a b c₁ c₂ Δ : ℕ} (hc₁ : c₁ ∈ Finset.Icc 1 Δ) (hc₂ : c₂ ∈ Finset.Icc 1 Δ) :
    a * Δ + (c₁ - 1) = b * Δ + (c₂ - 1) ↔ a = b ∧ c₁ = c₂ := by
  have h1 := Finset.mem_Icc.mp hc₁
  have h2 := Finset.mem_Icc.mp hc₂
  constructor
  · intro h
    have hdiv : (Δ * a + (c₁ - 1)) / Δ = (Δ * b + (c₂ - 1)) / Δ := by
      rw [Nat.mul_comm Δ a, Nat.mul_comm Δ b, h]
    have hmod : (Δ * a + (c₁ - 1)) % Δ = (Δ * b + (c₂ - 1)) % Δ := by
      rw [Nat.mul_comm Δ a, Nat.mul_comm Δ b, h]
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bipBaseInv_uncolor {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {χ : Fin cfg.m → Option ℕ} {uArr vArr basePhi baseInc ccHead ccPrev ccNext : List ℕ}
    {ccL : ℕ → List ℕ}
    (hI : BipBaseInv cfg G χ uArr vArr basePhi baseInc ccHead ccPrev ccNext ccL)
    {e oldC : ℕ} (he : e < cfg.m) (hxe : χ ⟨e, he⟩ = some oldC)
    {ccHead' ccPrev' ccNext' : List ℕ} {ccL' : ℕ → List ℕ}
    (hdll : ColorClassDLLInv cfg.m cfg.Δ (Function.update χ ⟨e, he⟩ none) ccHead' ccPrev' ccNext' ccL') :
    BipBaseInv cfg G (Function.update χ ⟨e, he⟩ none) uArr vArr
      (basePhi.set e 0)
      ((baseInc.set (uArr.getD e 0 * cfg.Δ + (oldC - 1)) 0).set (vArr.getD e 0 * cfg.Δ + (oldC - 1)) 0)
      ccHead' ccPrev' ccNext' ccL' := by
  have holdC_Icc : oldC ∈ Finset.Icc 1 cfg.Δ :=
    Finset.mem_Icc.mpr (hI.isPartial.1 ⟨e, he⟩ (by rw [hI.graphRep.edges_univ]; exact Finset.mem_univ _) oldC hxe)
  have holdC_1 : 1 ≤ oldC := (Finset.mem_Icc.mp holdC_Icc).1
  have holdC_Δ : oldC ≤ cfg.Δ := (Finset.mem_Icc.mp holdC_Icc).2
  obtain ⟨hu_lt, hv_lt, hends⟩ := hI.graphRep.ends_eq ⟨e, he⟩
  have hslotU : uArr.getD e 0 * cfg.Δ + (oldC - 1) < cfg.n * cfg.Δ :=
    bip_mul_add_sub_lt hu_lt holdC_1 holdC_Δ
  have hslotV : vArr.getD e 0 * cfg.Δ + (oldC - 1) < cfg.n * cfg.Δ :=
    bip_mul_add_sub_lt hv_lt holdC_1 holdC_Δ
  refine {
    delta_pos := hI.delta_pos
    maxDeg_le := hI.maxDeg_le
    graphRep := hI.graphRep
    isPartial := isPartial_update_none hI.isPartial ⟨e, he⟩
    phi_len := by simp [hI.phi_len]
    phi_eq := fun f => by
      rw [puf_getD_set, hI.phi_len]
      by_cases hfe : f.1 = e
      · have hf : f = ⟨e, he⟩ := Fin.ext hfe
        subst hf; simp [he, Function.update_self]
      · have hf : f ≠ ⟨e, he⟩ := fun h => hfe (congrArg Fin.val h)
        simp only [hfe, false_and, ↓reduceIte, Function.update_of_ne hf]
        exact hI.phi_eq f
    inc_len := by simp [hI.inc_len]
    inc_spec := fun w c' hc' => by
      rw [puf_getD_set, List.length_set, hI.inc_len, puf_getD_set, hI.inc_len]
      by_cases hV : w.1 * cfg.Δ + (c' - 1) = vArr.getD e 0 * cfg.Δ + (oldC - 1)
      · have ⟨hwv, hcc⟩ := (bip_slot_inj hc' holdC_Icc).mp hV
        subst c'
        simp only [hV, hslotV, and_self, ↓reduceIte]
        refine ⟨fun _ f hfw hfc => ?_, fun _ h => by omega⟩
        have hfe : f ≠ ⟨e, he⟩ := fun h => by subst h; rw [Function.update_self] at hfc; simp at hfc
        rw [Function.update_of_ne hfe] at hfc
        have hwe : w ∈ G.ends ⟨e, he⟩ := by
          rw [hends]; convert Sym2.mem_mk_right _ _ using 1; exact Fin.ext hwv
        exact hI.isPartial.2 f (by rw [hI.graphRep.edges_univ]; exact Finset.mem_univ _)
          ⟨e, he⟩ (by rw [hI.graphRep.edges_univ]; exact Finset.mem_univ _) hfe ⟨w, hfw, hwe⟩ oldC hfc hxe
      · simp only [hV, false_and, ↓reduceIte]
        by_cases hU : w.1 * cfg.Δ + (c' - 1) = uArr.getD e 0 * cfg.Δ + (oldC - 1)
        · have ⟨hwu, hcc⟩ := (bip_slot_inj hc' holdC_Icc).mp hU
          subst c'
          simp only [hU, hslotU, and_self, ↓reduceIte]
          refine ⟨fun _ f hfw hfc => ?_, fun _ h => by omega⟩
          have hfe : f ≠ ⟨e, he⟩ := fun h => by subst h; rw [Function.update_self] at hfc; simp at hfc
          rw [Function.update_of_ne hfe] at hfc
          have hwe : w ∈ G.ends ⟨e, he⟩ := by
            rw [hends]; convert Sym2.mem_mk_left _ _ using 1; exact Fin.ext hwu
          exact hI.isPartial.2 f (by rw [hI.graphRep.edges_univ]; exact Finset.mem_univ _)
            ⟨e, he⟩ (by rw [hI.graphRep.edges_univ]; exact Finset.mem_univ _) hfe ⟨w, hfw, hwe⟩ oldC hfc hxe
        · simp only [hU, false_and, ↓reduceIte]
          have hspec := hI.inc_spec w c' hc'
          refine ⟨fun h0 f hfw hfc => ?_, fun g hg => ?_⟩
          · by_cases hfe : f = ⟨e, he⟩
            · subst hfe; rw [Function.update_self] at hfc; simp at hfc
            · rw [Function.update_of_ne hfe] at hfc; exact hspec.1 h0 f hfw hfc
          · obtain ⟨hg_lt, hgw, hgc⟩ := hspec.2 g hg
            have hne_e : (⟨g, hg_lt⟩ : Fin cfg.m) ≠ ⟨e, he⟩ := fun h => by
              rw [h] at hgc hgw
              rw [hxe] at hgc
              have hcc : c' = oldC := Option.some.inj hgc.symm
              rw [hends, Sym2.mem_iff] at hgw
              rcases hgw with h1 | h2
              · exact hU ((bip_slot_inj hc' holdC_Icc).mpr ⟨congrArg Fin.val h1, hcc⟩)
              · exact hV ((bip_slot_inj hc' holdC_Icc).mpr ⟨congrArg Fin.val h2, hcc⟩)
            exact ⟨hg_lt, hgw, by rwa [Function.update_of_ne hne_e]⟩
    dll := hdll
  }

private theorem bipBaseInv_color {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {χ : Fin cfg.m → Option ℕ} {uArr vArr basePhi baseInc ccHead ccPrev ccNext : List ℕ}
    {ccL : ℕ → List ℕ}
    (hI : BipBaseInv cfg G χ uArr vArr basePhi baseInc ccHead ccPrev ccNext ccL)
    {e c : ℕ} (he : e < cfg.m) (hc : c ∈ Finset.Icc 1 cfg.Δ) (huncol : χ ⟨e, he⟩ = none)
    (hpart' : G.IsPartialColoring cfg.Δ (Function.update χ ⟨e, he⟩ (some c)))
    {ccHead' ccPrev' ccNext' : List ℕ} {ccL' : ℕ → List ℕ}
    (hdll : ColorClassDLLInv cfg.m cfg.Δ (Function.update χ ⟨e, he⟩ (some c)) ccHead' ccPrev' ccNext' ccL') :
    BipBaseInv cfg G (Function.update χ ⟨e, he⟩ (some c)) uArr vArr
      (basePhi.set e c)
      ((baseInc.set (uArr.getD e 0 * cfg.Δ + (c - 1)) (e + 1)).set (vArr.getD e 0 * cfg.Δ + (c - 1)) (e + 1))
      ccHead' ccPrev' ccNext' ccL' := by
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  have hc2 : c ≤ cfg.Δ := (Finset.mem_Icc.mp hc).2
  obtain ⟨hu_lt, hv_lt, hends⟩ := hI.graphRep.ends_eq ⟨e, he⟩
  have hslotU : uArr.getD e 0 * cfg.Δ + (c - 1) < cfg.n * cfg.Δ :=
    bip_mul_add_sub_lt hu_lt hc1 hc2
  have hslotV : vArr.getD e 0 * cfg.Δ + (c - 1) < cfg.n * cfg.Δ :=
    bip_mul_add_sub_lt hv_lt hc1 hc2
  refine {
    delta_pos := hI.delta_pos
    maxDeg_le := hI.maxDeg_le
    graphRep := hI.graphRep
    isPartial := hpart'
    phi_len := by simp [hI.phi_len]
    phi_eq := fun f => by
      rw [puf_getD_set, hI.phi_len]
      by_cases hfe : f.1 = e
      · have hf : f = ⟨e, he⟩ := Fin.ext hfe
        subst hf; simp [he, Function.update_self]
      · have hf : f ≠ ⟨e, he⟩ := fun h => hfe (congrArg Fin.val h)
        simp only [hfe, false_and, ↓reduceIte, Function.update_of_ne hf]
        exact hI.phi_eq f
    inc_len := by simp [hI.inc_len]
    inc_spec := fun w c' hc' => by
      rw [puf_getD_set, List.length_set, hI.inc_len, puf_getD_set, hI.inc_len]
      by_cases hV : w.1 * cfg.Δ + (c' - 1) = vArr.getD e 0 * cfg.Δ + (c - 1)
      · have ⟨hwv, hcc⟩ := (bip_slot_inj hc' hc).mp hV
        subst c'
        simp only [hV, hslotV, and_self, ↓reduceIte]
        refine ⟨fun h => by omega, fun g hg => ?_⟩
        have hge : g = e := by omega
        subst hge
        refine ⟨he, ?_, Function.update_self _ _ _⟩
        rw [hends]; convert Sym2.mem_mk_right _ _ using 1; exact Fin.ext hwv
      · simp only [hV, false_and, ↓reduceIte]
        by_cases hU : w.1 * cfg.Δ + (c' - 1) = uArr.getD e 0 * cfg.Δ + (c - 1)
        · have ⟨hwu, hcc⟩ := (bip_slot_inj hc' hc).mp hU
          subst c'
          simp only [hU, hslotU, and_self, ↓reduceIte]
          refine ⟨fun h => by omega, fun g hg => ?_⟩
          have hge : g = e := by omega
          subst hge
          refine ⟨he, ?_, Function.update_self _ _ _⟩
          rw [hends]; convert Sym2.mem_mk_left _ _ using 1; exact Fin.ext hwu
        · simp only [hU, false_and, ↓reduceIte]
          have hspec := hI.inc_spec w c' hc'
          refine ⟨fun h0 f hfw hfc => ?_, fun g hg => ?_⟩
          · by_cases hfe : f = ⟨e, he⟩
            · subst hfe
              rw [Function.update_self] at hfc
              have hcc : c' = c := Option.some.inj hfc.symm
              rw [hends, Sym2.mem_iff] at hfw
              rcases hfw with h1 | h2
              · exact hU ((bip_slot_inj hc' hc).mpr ⟨congrArg Fin.val h1, hcc⟩)
              · exact hV ((bip_slot_inj hc' hc).mpr ⟨congrArg Fin.val h2, hcc⟩)
            · rw [Function.update_of_ne hfe] at hfc; exact hspec.1 h0 f hfw hfc
          · obtain ⟨hg_lt, hgw, hgc⟩ := hspec.2 g hg
            have hne_e : (⟨g, hg_lt⟩ : Fin cfg.m) ≠ ⟨e, he⟩ := fun h => by
              rw [h] at hgc; rw [huncol] at hgc; simp at hgc
            exact ⟨hg_lt, hgw, by rwa [Function.update_of_ne hne_e]⟩
    dll := hdll
  }

private theorem wordFact_list_mul_lt {w a b : ℕ} {l₁ l₂ : List ℕ}
    (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length) :
    WordFact w (Assn.list a l₁ * Assn.list b l₂) (l₂.length < 2 ^ w) := by
  rintro h c ⟨h1, h2, c1, c2, hd, rfl, rfl, hl1, hl2⟩ hok _ _ _
  rw [Assn.list_eq_cells] at hl1 hl2
  obtain ⟨rfl, -⟩ := hl1
  obtain ⟨rfl, -⟩ := hl2
  have ha : a < 2 ^ w :=
    (Heap.addrOk_union.mp hok).1 a _ (Heap.restrict_apply_of_mem ⟨le_rfl, by omega⟩)
  have hb_end : b + l₂.length - 1 < 2 ^ w :=
    (Heap.addrOk_union.mp hok).2 (b + l₂.length - 1) _
      (Heap.restrict_apply_of_mem ⟨by omega, by omega⟩)
  have hdisj := hd a
  have ha_mem : a ∈ Set.Ico a (a + l₁.length) := ⟨le_rfl, by omega⟩
  rw [Heap.restrict_apply_of_mem ha_mem] at hdisj
  rcases hdisj with hne | hnone
  · simp at hne
  · rw [Heap.restrict_eq_none, Set.mem_Ico] at hnone
    omega

/-! ### Intrusive color-class DLL helpers (`dllInsert`, `dllRemove`) -/

wram_def dllInsert (ccHeadBase, ccPrevBase, ccNextBase, e, c) {
  oldH := mem[ccHeadBase + c]
  mem[ccHeadBase + c] := e + 1
  mem[ccNextBase + e] := oldH
  if 0 < oldH {
    mem[ccPrevBase + (oldH - 1)] := e + 1
  }
  return 0
}

/-- Specification of `dllInsert`: inserts uncolored edge `e` at the head of color class `c` in `O(1)`. -/
def dllInsertSpec :
    Spec (Σ m _Δ : ℕ, (Fin m → Option ℕ) × List ℕ × List ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun ⟨m, Δ, χ, ccHead, ccPrev, ccNext, ccL, e, c⟩ args =>
    ⨆ (ccHeadBase : ℕ) (ccPrevBase : ℕ) (ccNextBase : ℕ),
      ⌜args = [ccHeadBase, ccPrevBase, ccNextBase, e, c] ∧
        ColorClassDLLInv m Δ χ ccHead ccPrev ccNext ccL ∧
        c ∈ Finset.Icc 1 Δ ∧ (∃ he : e < m, χ ⟨e, he⟩ = none)⌝ *
      Assn.list ccHeadBase ccHead * Assn.list ccPrevBase ccPrev * Assn.list ccNextBase ccNext
  post := fun ⟨m, Δ, χ, _, _, _, _, e, c⟩ args v =>
    ⨆ (ccL' : ℕ → List ℕ) (ccHeadBase : ℕ) (ccPrevBase : ℕ) (ccNextBase : ℕ)
      (ccHead' : List ℕ) (ccPrev' : List ℕ) (ccNext' : List ℕ),
      ⌜args = [ccHeadBase, ccPrevBase, ccNextBase, e, c] ∧ v = 0 ∧
        ∀ he : e < m, ColorClassDLLInv m Δ (Function.update χ ⟨e, he⟩ (some c))
          ccHead' ccPrev' ccNext' ccL'⌝ *
      Assn.list ccHeadBase ccHead' * Assn.list ccPrevBase ccPrev' * Assn.list ccNextBase ccNext'

theorem dllInsert_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dllInsert) :
    Meets w p f (dllInsertSpec.withCost fun _ _ => 50) := by
  sep_enter ⟨m, Δ, χ, ccHead, ccPrev, ccNext, ccL, e, c⟩ with hI hc hxe
  obtain ⟨he, huncol⟩ := hxe
  sep_words
  have hhdL := hI.head_len
  have hpvL := hI.prev_len
  have hnxL := hI.next_len
  have hc_lt : c < Δ + 1 := by have := (Finset.mem_Icc.mp hc).2; omega
  have h1_le_c : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  apply SE.words; intro _ hW
  have hm_lt_w : ccPrev.length < 2 ^ w := by
    have hwf := WordFact.mul_right (R := Assn.list ccNextBase ccNext)
      (wordFact_list_mul_lt (w := w) (a := ccHeadBase) (b := ccPrevBase)
        (l₁ := ccHead) (l₂ := ccPrev) (by omega) (by omega))
    exact hW _ (by simpa [List.prod_cons, mul_one, mul_assoc] using hwf)
  have he1_lt_w : e + 1 < 2 ^ w := by omega
  have h1w : 1 < 2 ^ w := by
    have hne : ccHead ≠ [] := List.ne_nil_of_length_pos (by omega)
    have := hwords hne; wr_omega
  have holdH_eq : ccHead[c]'(by wr_omega) = ccHead.getD c 0 :=
    (List.getD_eq_getElem ccHead 0 (by wr_omega)).symm
  have holdH_lt : 0 < ccHead[c]'(by wr_omega) → ccHead[c]'(by wr_omega) - 1 < m := fun hpos => by
    rw [holdH_eq, hI.head_eq c hc] at hpos ⊢
    cases hL : ccL c with
    | nil => simp [hL] at hpos
    | cons a as =>
      simp only [Nat.add_sub_cancel]
      exact hI.lt_m c hc a (by rw [hL]; exact List.mem_cons_self ..)
  have hI' := hI.insertHead (e := ⟨e, he⟩) hc huncol
  dsimp only at hI'
  rw [← holdH_eq] at hI'
  sep_run
  · sep_exists (Function.update ccL c (e :: ccL c))
    intro _; simp only [hcond, ↓reduceIte] at hI'; exact hI'
  · sep_exists (Function.update ccL c (e :: ccL c))
    intro _; simp only [show ¬ 0 < ccHead[c]'(by wr_omega) by omega, ↓reduceIte] at hI'; exact hI'

theorem dllInsert_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dllInsert) :
    MeetsO w p f dllInsertSpec fun _ _ => 1 :=
  MeetsO.of_meets (dllInsert_meets hp) ⟨50, fun _ => by simp⟩

wram_def dllRemove (ccHeadBase, ccPrevBase, ccNextBase, e, c) {
  pv := mem[ccPrevBase + e]
  nx := mem[ccNextBase + e]
  if pv == 0 {
    mem[ccHeadBase + c] := nx
  } else {
    mem[ccNextBase + (pv - 1)] := nx
  }
  if 0 < nx {
    mem[ccPrevBase + (nx - 1)] := pv
  }
  mem[ccPrevBase + e] := 0
  mem[ccNextBase + e] := 0
  return 0
}

/-- Specification of `dllRemove`: removes edge `e` from color class `c` in `O(1)`. -/
def dllRemoveSpec :
    Spec (Σ m _Δ : ℕ, (Fin m → Option ℕ) × List ℕ × List ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun ⟨m, Δ, χ, ccHead, ccPrev, ccNext, ccL, e, c⟩ args =>
    ⨆ (ccHeadBase : ℕ) (ccPrevBase : ℕ) (ccNextBase : ℕ),
      ⌜args = [ccHeadBase, ccPrevBase, ccNextBase, e, c] ∧
        ColorClassDLLInv m Δ χ ccHead ccPrev ccNext ccL ∧
        c ∈ Finset.Icc 1 Δ ∧ (∃ he : e < m, χ ⟨e, he⟩ = some c)⌝ *
      Assn.list ccHeadBase ccHead * Assn.list ccPrevBase ccPrev * Assn.list ccNextBase ccNext
  post := fun ⟨m, Δ, χ, _, _, _, _, e, c⟩ args v =>
    ⨆ (ccL' : ℕ → List ℕ) (ccHeadBase : ℕ) (ccPrevBase : ℕ) (ccNextBase : ℕ)
      (ccHead' : List ℕ) (ccPrev' : List ℕ) (ccNext' : List ℕ),
      ⌜args = [ccHeadBase, ccPrevBase, ccNextBase, e, c] ∧ v = 0 ∧
        ∀ he : e < m, ColorClassDLLInv m Δ (Function.update χ ⟨e, he⟩ none)
          ccHead' ccPrev' ccNext' ccL'⌝ *
      Assn.list ccHeadBase ccHead' * Assn.list ccPrevBase ccPrev' * Assn.list ccNextBase ccNext'

theorem dllRemove_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dllRemove) :
    Meets w p f (dllRemoveSpec.withCost fun _ _ => 70) := by
  sep_enter ⟨m, Δ, χ, ccHead, ccPrev, ccNext, ccL, e, c⟩ with hI hc hxe
  obtain ⟨he, hce⟩ := hxe
  sep_words
  have hhdL := hI.head_len
  have hpvL := hI.prev_len
  have hnxL := hI.next_len
  have hc_lt : c < Δ + 1 := by have := (Finset.mem_Icc.mp hc).2; omega
  have h1_le_c : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  have h1w : 1 < 2 ^ w := by
    have hne : ccHead ≠ [] := List.ne_nil_of_length_pos (by omega)
    have := hwords hne; wr_omega
  have hpv_eq : ccPrev[e]'(by wr_omega) = ccPrev.getD e 0 :=
    (List.getD_eq_getElem ccPrev 0 (by wr_omega)).symm
  have hnx_eq : ccNext[e]'(by wr_omega) = ccNext.getD e 0 :=
    (List.getD_eq_getElem ccNext 0 (by wr_omega)).symm
  have he_mem : e ∈ ccL c := (hI.mem_iff c hc ⟨e, he⟩).mpr hce
  obtain ⟨idx, hidx, hget_idx⟩ := List.getElem_of_mem he_mem
  have hpv_lt : 0 < ccPrev[e]'(by wr_omega) → ccPrev[e]'(by wr_omega) - 1 < m := fun hpos => by
    rw [hpv_eq, ← hget_idx, hI.prev_eq c hc idx hidx] at hpos ⊢
    split_ifs at hpos ⊢ with h0
    · omega
    · rw [Nat.add_sub_cancel]; exact hI.lt_m c hc _ (List.getElem_mem _)
  have hnx_lt : 0 < ccNext[e]'(by wr_omega) → ccNext[e]'(by wr_omega) - 1 < m := fun hpos => by
    rw [hnx_eq, ← hget_idx, hI.next_eq c hc idx hidx] at hpos ⊢
    split_ifs at hpos ⊢ with h1
    · rw [Nat.add_sub_cancel]; exact hI.lt_m c hc _ (List.getElem_mem _)
    · omega
  have hI' := hI.remove (e := ⟨e, he⟩) hc hce
  dsimp only at hI'
  rw [← hpv_eq, ← hnx_eq] at hI'
  sep_run <;> (sep_exists (Function.update ccL c ((ccL c).erase e)); intro _; split_ifs at hI' <;> first | exact hI' | omega)

theorem dllRemove_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dllRemove) :
    MeetsO w p f dllRemoveSpec fun _ _ => 1 :=
  MeetsO.of_meets (dllRemove_meets hp) ⟨70, fun _ => by simp⟩

/-! ### Uncolor an edge (`bipBaseUncolor`) -/

wram_def bipBaseUncolor (fDLLRem fCCDec fVSIns : ℕ) (h, e) {
  phiBase := mem[h + 5]
  oldC := mem[phiBase + e]
  if 0 < oldC {
    Δ := mem[h + 2]
    uBase := mem[h + 3]
    vBase := mem[h + 4]
    incBase := mem[h + 6]
    ccBase := mem[h + 7]
    ccHeadBase := mem[h + 8]
    ccPrevBase := mem[h + 9]
    ccNextBase := mem[h + 10]
    vsH := mem[h + 11]
    u := mem[uBase + e]
    v := mem[vBase + e]
    mem[phiBase + e] := 0
    mem[incBase + (u * Δ + (oldC - 1))] := 0
    mem[incBase + (v * Δ + (oldC - 1))] := 0
    r := fDLLRem(ccHeadBase, ccPrevBase, ccNextBase, e, oldC)
    r := fCCDec(ccBase, oldC - 1)
    r := fVSIns(vsH, u, oldC)
    r := fVSIns(vsH, v, oldC)
  }
  return 0
}

/-- Specification of `bipBaseUncolor`: sets `χ e` to `none` in `O(1)` time. -/
def bipBaseUncolorSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ)) where
  pre := fun ⟨cfg, G, χ⟩ args => ⨆ (h : ℕ) (e : ℕ),
    ⌜args = [h, e] ∧ e < cfg.m⌝ * bipBase h cfg G χ
  post := fun ⟨cfg, G, χ⟩ args v => ⨆ (h : ℕ) (e : ℕ) (χ' : Fin cfg.m → Option ℕ),
    ⌜args = [h, e] ∧ v = 0 ∧ ∀ he : e < cfg.m, χ' = Function.update χ ⟨e, he⟩ none⌝ *
    bipBase h cfg G χ'

theorem bipBaseUncolor_meets {w : ℕ} {p : Program} {f fDLLRem fCCDec fVSIns : ℕ}
    {FRem FDec FIns : ℕ}
    (hp : p.procs[f]? = some (bipBaseUncolor fDLLRem fCCDec fVSIns))
    (hRem : Meets w p fDLLRem (dllRemoveSpec.withCost fun _ _ => FRem))
    (hDec : Meets w p fCCDec (colorCountDecSpec.withCost fun _ _ => FDec))
    (hIns : Meets w p fVSIns (vsetsInsertSpec.withCost fun _ _ => FIns)) :
    Meets w p f (bipBaseUncolorSpec.withCost fun _ _ => FRem + FDec + 2 * FIns + 165) := by
  sep_enter ⟨cfg, G, χ⟩ with he
  sep_apply bipBase_eq h cfg G χ
  sep_words
  have hphiL := h_1.phi_len
  have huL := h_1.graphRep.uArr_len
  have hvL := h_1.graphRep.vArr_len
  have hincL := h_1.inc_len
  have hphi_e : basePhi[e]'(by wr_omega) = optColorWord (χ ⟨e, he⟩) := by
    have := h_1.phi_eq ⟨e, he⟩
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  sep_step; sep_step; sep_step
  · -- `0 < oldC`: `χ ⟨e, he⟩ = some oldC`
    set oldC := basePhi[e]'(by wr_omega)
    have hxe : χ ⟨e, he⟩ = some oldC := by
      cases hval : χ ⟨e, he⟩ with
      | none => rw [hval, optColorWord_none] at hphi_e; omega
      | some c => rw [hval, optColorWord_some] at hphi_e; rw [hphi_e]
    have holdC_Icc : oldC ∈ Finset.Icc 1 cfg.Δ :=
      Finset.mem_Icc.mpr (h_1.isPartial.1 ⟨e, he⟩ (by rw [h_1.graphRep.edges_univ]; exact Finset.mem_univ _) oldC hxe)
    have holdC_1 : 1 ≤ oldC := (Finset.mem_Icc.mp holdC_Icc).1
    have holdC_Δ : oldC ≤ cfg.Δ := (Finset.mem_Icc.mp holdC_Icc).2
    obtain ⟨hu_lt, hv_lt, hends⟩ := h_1.graphRep.ends_eq ⟨e, he⟩
    have hu_eq : uArr[e]'(by wr_omega) = uArr.getD e 0 := (List.getD_eq_getElem uArr 0 (by wr_omega)).symm
    have hv_eq : vArr[e]'(by wr_omega) = vArr.getD e 0 := (List.getD_eq_getElem vArr 0 (by wr_omega)).symm
    have hu_lt' : uArr[e]'(by wr_omega) < cfg.n := by rw [hu_eq]; exact hu_lt
    have hv_lt' : vArr[e]'(by wr_omega) < cfg.n := by rw [hv_eq]; exact hv_lt
    have hu_vs : uArr[e]'(by wr_omega) < cfg.vsCfg.n := hu_lt'
    have hv_vs : vArr[e]'(by wr_omega) < cfg.vsCfg.n := hv_lt'
    have hslotU : uArr[e]'(by wr_omega) * cfg.Δ + (oldC - 1) < cfg.n * cfg.Δ :=
      bip_mul_add_sub_lt hu_lt' holdC_1 holdC_Δ
    have hslotV : vArr[e]'(by wr_omega) * cfg.Δ + (oldC - 1) < cfg.n * cfg.Δ :=
      bip_mul_add_sub_lt hv_lt' holdC_1 holdC_Δ
    have hinc_le_w : cfg.n * cfg.Δ ≤ 2 ^ w := by
      have hpos : 0 < cfg.n * cfg.Δ := Nat.lt_of_le_of_lt (Nat.zero_le _) hslotU
      have hne : baseInc ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have := hwords_16 hne; wr_omega
    sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step
    sep_step from ⟨cfg.m, cfg.Δ, χ, ccHead, ccPrev, ccNext, ccL, e, oldC⟩ with hdll
    · have ⟨hcc_pos, hcc_upd⟩ := bipBaseCCFun_update_none h_1.graphRep.edges_univ holdC_1 hxe
      have hvs_upd := bipBaseVSetState_update_none h_1.isPartial h_1.graphRep.edges_univ hends holdC_Icc hxe
      sep_step
      sep_step from (cfg.Δ, cfg.m, bipBaseCCFun G χ)
      sep_run
      rw [← hcc_upd, hu_eq, hv_eq, hvs_upd]
      sep_apply bipBase_intro (bipBaseInv_uncolor h_1 he hxe (hdll he))
      sep_entail
    · exact h_1.dll
    · exact ⟨he, hxe⟩
  · -- `oldC = 0`: edge `e` is already uncolored!
    have huncol : χ ⟨e, he⟩ = none := by
      cases hval : χ ⟨e, he⟩ with
      | none => rfl
      | some c =>
        have hc1 := (h_1.isPartial.1 ⟨e, he⟩
          (by rw [h_1.graphRep.edges_univ]; exact Finset.mem_univ _) c hval).1
        rw [hval, optColorWord_some] at hphi_e; omega
    sep_run
    sep_apply bipBase_intro h_1
    sep_entail

theorem bipBaseUncolor_meetsO {w : ℕ} {p : Program} {f fDLLRem fCCDec fVSIns : ℕ}
    (hp : p.procs[f]? = some (bipBaseUncolor fDLLRem fCCDec fVSIns))
    (hRem : MeetsO w p fDLLRem dllRemoveSpec fun _ _ => 1)
    (hDec : MeetsO w p fCCDec colorCountDecSpec fun _ _ => 1)
    (hIns : MeetsO w p fVSIns vsetsInsertSpec fun _ _ => 1) :
    MeetsO w p f bipBaseUncolorSpec fun _ _ => 1 := by
  obtain ⟨K1, hK1⟩ := hRem
  obtain ⟨K2, hK2⟩ := hDec
  obtain ⟨K3, hK3⟩ := hIns
  exact MeetsO.of_meets
    (bipBaseUncolor_meets (FRem := K1 * 1) (FDec := K2 * 1) (FIns := K3 * 1) hp hK1 hK2 hK3)
    ⟨K1 + K2 + 2 * K3 + 165, fun _ => by dsimp only; wr_omega⟩

/-! ### Color an uncolored edge (`bipBaseColor`) -/

wram_def bipBaseColor (fDLLIns fCCInc fVSDel : ℕ) (h, e, c) {
  Δ := mem[h + 2]
  uBase := mem[h + 3]
  vBase := mem[h + 4]
  phiBase := mem[h + 5]
  incBase := mem[h + 6]
  ccBase := mem[h + 7]
  ccHeadBase := mem[h + 8]
  ccPrevBase := mem[h + 9]
  ccNextBase := mem[h + 10]
  vsH := mem[h + 11]
  u := mem[uBase + e]
  v := mem[vBase + e]
  mem[phiBase + e] := c
  mem[incBase + (u * Δ + (c - 1))] := e + 1
  mem[incBase + (v * Δ + (c - 1))] := e + 1
  r := fDLLIns(ccHeadBase, ccPrevBase, ccNextBase, e, c)
  r := fCCInc(ccBase, c - 1)
  r := fVSDel(vsH, u, c)
  r := fVSDel(vsH, v, c)
  return 0
}

/-- Specification of `bipBaseColor`: colors an uncolored edge `e` with `c ∈ [1 .. cfg.Δ]`
missing at both endpoints of `e` in `O(1)` time. -/
def bipBaseColorSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ)) where
  pre := fun ⟨cfg, G, χ⟩ args => ⨆ (h : ℕ) (e : ℕ) (c : ℕ),
    ⌜args = [h, e, c] ∧ c ∈ Finset.Icc 1 cfg.Δ ∧
      ∃ he : e < cfg.m, χ ⟨e, he⟩ = none ∧
        ∀ w ∈ G.ends ⟨e, he⟩, c ∈ G.miss cfg.Δ χ w⌝ *
    bipBase h cfg G χ
  post := fun ⟨cfg, G, χ⟩ args v => ⨆ (h : ℕ) (e : ℕ) (c : ℕ) (χ' : Fin cfg.m → Option ℕ),
    ⌜args = [h, e, c] ∧ v = 0 ∧ ∀ he : e < cfg.m, χ' = Function.update χ ⟨e, he⟩ (some c)⌝ *
    bipBase h cfg G χ'

theorem bipBaseColor_meets {w : ℕ} {p : Program} {f fDLLIns fCCInc fVSDel : ℕ}
    {FIns FInc FDel : ℕ}
    (hp : p.procs[f]? = some (bipBaseColor fDLLIns fCCInc fVSDel))
    (hIns : Meets w p fDLLIns (dllInsertSpec.withCost fun _ _ => FIns))
    (hInc : Meets w p fCCInc (colorCountIncSpec.withCost fun _ _ => FInc))
    (hDel : Meets w p fVSDel (vsetsDeleteSpec.withCost fun _ _ => FDel)) :
    Meets w p f (bipBaseColorSpec.withCost fun _ _ => FIns + FInc + 2 * FDel + 135) := by
  sep_enter ⟨cfg, G, χ⟩ with hc hpre
  obtain ⟨he, huncol, hmiss⟩ := hpre
  sep_apply bipBase_eq h cfg G χ
  sep_words
  have hphiL := h_1.phi_len
  have huL := h_1.graphRep.uArr_len
  have hvL := h_1.graphRep.vArr_len
  have hincL := h_1.inc_len
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  have hc2 : c ≤ cfg.Δ := (Finset.mem_Icc.mp hc).2
  obtain ⟨hu_lt, hv_lt, hends⟩ := h_1.graphRep.ends_eq ⟨e, he⟩
  have hu_eq : uArr[e]'(by wr_omega) = uArr.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hv_eq : vArr[e]'(by wr_omega) = vArr.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hu_lt' : uArr[e]'(by wr_omega) < cfg.n := by rw [hu_eq]; exact hu_lt
  have hv_lt' : vArr[e]'(by wr_omega) < cfg.n := by rw [hv_eq]; exact hv_lt
  have hu_vs : uArr[e]'(by wr_omega) < cfg.vsCfg.n := hu_lt'
  have hv_vs : vArr[e]'(by wr_omega) < cfg.vsCfg.n := hv_lt'
  have hslotU : uArr[e]'(by wr_omega) * cfg.Δ + (c - 1) < cfg.n * cfg.Δ :=
    bip_mul_add_sub_lt hu_lt' hc1 hc2
  have hslotV : vArr[e]'(by wr_omega) * cfg.Δ + (c - 1) < cfg.n * cfg.Δ :=
    bip_mul_add_sub_lt hv_lt' hc1 hc2
  have hinc_le_w : cfg.n * cfg.Δ ≤ 2 ^ w := by
    have hpos : 0 < cfg.n * cfg.Δ := Nat.lt_of_le_of_lt (Nat.zero_le _) hslotU
    have hne : baseInc ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    have := hwords_16 hne; wr_omega
  have he1_lt_w : e + 1 < 2 ^ w := by wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from ⟨cfg.m, cfg.Δ, χ, ccHead, ccPrev, ccNext, ccL, e, c⟩ with hdll
  · have ⟨hcc_lt, hcc_upd⟩ := bipBaseCCFun_update_some h_1.graphRep.edges_univ hc1 huncol
    have hvs_upd := bipBaseVSetState_update_some (Δ := cfg.Δ) (c := c) h_1.graphRep.edges_univ hends huncol
    have hmissU : c ∈ G.miss cfg.Δ χ ⟨uArr.getD e 0, hu_lt⟩ :=
      hmiss _ (by rw [hends]; exact Sym2.mem_mk_left _ _)
    have hmissV : c ∈ G.miss cfg.Δ χ ⟨vArr.getD e 0, hv_lt⟩ :=
      hmiss _ (by rw [hends]; exact Sym2.mem_mk_right _ _)
    have hpart' := h_1.isPartial.update_some (by rw [h_1.graphRep.edges_univ]; exact Finset.mem_univ _)
      hends hmissU hmissV
    sep_step from (cfg.Δ, cfg.m, bipBaseCCFun G χ)
    sep_run
    rw [← hcc_upd, hu_eq, hv_eq, hvs_upd]
    sep_apply bipBase_intro (bipBaseInv_color h_1 he hc huncol hpart' (hdll he))
    sep_entail
  · exact h_1.dll
  · exact ⟨he, huncol⟩

theorem bipBaseColor_meetsO {w : ℕ} {p : Program} {f fDLLIns fCCInc fVSDel : ℕ}
    (hp : p.procs[f]? = some (bipBaseColor fDLLIns fCCInc fVSDel))
    (hIns : MeetsO w p fDLLIns dllInsertSpec fun _ _ => 1)
    (hInc : MeetsO w p fCCInc colorCountIncSpec fun _ _ => 1)
    (hDel : MeetsO w p fVSDel vsetsDeleteSpec fun _ _ => 1) :
    MeetsO w p f bipBaseColorSpec fun _ _ => 1 := by
  obtain ⟨K1, hK1⟩ := hIns
  obtain ⟨K2, hK2⟩ := hInc
  obtain ⟨K3, hK3⟩ := hDel
  exact MeetsO.of_meets
    (bipBaseColor_meets (FIns := K1 * 1) (FInc := K2 * 1) (FDel := K3 * 1) hp hK1 hK2 hK3)
    ⟨K1 + K2 + 2 * K3 + 165, fun _ => by dsimp only; wr_omega⟩

/-! ### General edge color update (`bipBaseSetColor`) -/

wram_def bipBaseSetColor (fUncolor fColor : ℕ) (h, e, newC) {
  r := fUncolor(h, e)
  if 0 < newC {
    r := fColor(h, e, newC)
  }
  return 0
}

/-- Specification of `bipBaseSetColor`: sets `χ e` to `none` (when `newC = 0`) or `some newC`
(when `1 ≤ newC ≤ cfg.Δ` is missing at both endpoints of `e` under `Function.update χ e none`) in
`O(1)` time. -/
def bipBaseSetColorSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ)) where
  pre := fun ⟨cfg, G, χ⟩ args => ⨆ (h : ℕ) (e : ℕ) (newC : ℕ),
    ⌜args = [h, e, newC] ∧ newC ≤ cfg.Δ ∧
      ∃ he : e < cfg.m,
        0 < newC → ∀ w ∈ G.ends ⟨e, he⟩, newC ∈ G.miss cfg.Δ (Function.update χ ⟨e, he⟩ none) w⌝ *
    bipBase h cfg G χ
  post := fun ⟨cfg, G, χ⟩ args v => ⨆ (h : ℕ) (e : ℕ) (newC : ℕ) (χ' : Fin cfg.m → Option ℕ),
    ⌜args = [h, e, newC] ∧ v = 0 ∧
      ∀ he : e < cfg.m,
        χ' = Function.update χ ⟨e, he⟩ (if newC = 0 then none else some newC)⌝ *
    bipBase h cfg G χ'

theorem bipBaseSetColor_meets {w : ℕ} {p : Program} {f fUncolor fColor : ℕ} {FUn FCol : ℕ}
    (hp : p.procs[f]? = some (bipBaseSetColor fUncolor fColor))
    (hUn : Meets w p fUncolor (bipBaseUncolorSpec.withCost fun _ _ => FUn))
    (hCol : Meets w p fColor (bipBaseColorSpec.withCost fun _ _ => FCol)) :
    Meets w p f (bipBaseSetColorSpec.withCost fun _ _ => FUn + FCol + 35) := by
  sep_enter ⟨cfg, G, χ⟩ with hle hpre
  obtain ⟨he, hmiss⟩ := hpre
  sep_words
  sep_step from ⟨cfg, G, χ⟩ with hχ1_all
  have hχ1 : χ' = Function.update χ ⟨e, he⟩ none := hχ1_all he
  sep_step
  · have hc_Icc : newC ∈ Finset.Icc 1 cfg.Δ := Finset.mem_Icc.mpr ⟨by omega, hle⟩
    have huncol : χ' ⟨e, he⟩ = none := by rw [hχ1, Function.update_self]
    have hmiss' : ∀ w ∈ G.ends ⟨e, he⟩, newC ∈ G.miss cfg.Δ χ' w := by
      rw [hχ1]; exact hmiss hcond
    sep_step from ⟨cfg, G, χ'⟩ with hχ2_all
    · sep_run
      intro _
      rw [hχ2_all he, hχ1, Function.update_idem]
      simp [show newC ≠ 0 by omega]
    · exact ⟨he, huncol, hmiss'⟩
  · have h0 : newC = 0 := by omega
    sep_run

theorem bipBaseSetColor_meetsO {w : ℕ} {p : Program} {f fUncolor fColor : ℕ}
    (hp : p.procs[f]? = some (bipBaseSetColor fUncolor fColor))
    (hUn : MeetsO w p fUncolor bipBaseUncolorSpec fun _ _ => 1)
    (hCol : MeetsO w p fColor bipBaseColorSpec fun _ _ => 1) :
    MeetsO w p f bipBaseSetColorSpec fun _ _ => 1 := by
  obtain ⟨K1, hK1⟩ := hUn
  obtain ⟨K2, hK2⟩ := hCol
  exact MeetsO.of_meets
    (bipBaseSetColor_meets (FUn := K1 * 1) (FCol := K2 * 1) hp hK1 hK2)
    ⟨K1 + K2 + 35, fun _ => by dsimp only; wr_omega⟩

end Sec3

end Vizing
