module

public import Vizing.Sec3Prog.PathUFModel

/-!
# Edge addition and path merging in `PathUFGraphInv`

Proves `PathUFGraphInv.addEdge` (`Vizing/Sec3Prog/PathUFModel.lean`): coloring a tracked uncolored
edge `e₀ = (lu, lv)` with color `colorOfBit α β cBit` (missing at both endpoints) via
`IsPathUFMerge` and setting `edgeBase[i₀] := xorBit cBit (st.par lu) + 1` preserves
`PathUFGraphInv` for `Function.update χ e₀ (some (colorOfBit α β cBit))`.

The proof is decomposed into modular lemmas:
* `walkVertices_concat`: vertex sequence of concatenating two paths across `e₀`.
* `miss_update_left` / `miss_update_right`: exact `G.miss` update at the endpoints of `e₀`.
* `addEdge_cycle`: even-cycle closing case (`st.S lu = st.S lv`, occurring during initialization).
* `oriented_path_ending_at` / `oriented_path_starting_at`: extracting oriented maximal paths
  from the two components to be merged.
* `addEdge_merge_link`: path concatenation and link preservation (`st.S lu ≠ st.S lv`).
* `PathUFGraphInv.addEdge`: combines both cases.
-/

@[expose] public section

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Helper lemmas for path concatenation and `miss` updates -/

private theorem walkVertices_concat {V E : Type*} {G : EdgeGraph V E}
    {P₁ P₂ : List E} {vs₁ vs₂ : List V} {u v : V} {e₀ : E}
    (hw₁ : G.WalkVertices P₁ vs₁) (hlast₁ : vs₁.getLast? = some u)
    (hw₂ : G.WalkVertices P₂ vs₂) (hhead₂ : vs₂.head? = some v)
    (he₀ : e₀ ∈ G.edges) (hends : G.ends e₀ = s(u, v)) :
    G.WalkVertices (P₁ ++ e₀ :: P₂) (vs₁ ++ vs₂) := by
  have hl₁ := hw₁.1
  have hl₂ := hw₂.1
  refine ⟨by simp [hl₁, hl₂]; omega, fun i hi => ?_⟩
  simp only [List.length_append, List.length_cons] at hi
  by_cases h1 : i < P₁.length
  · have hstep := hw₁.2 i h1
    have hp : (P₁ ++ e₀ :: P₂)[i]'(by simp; omega) = P₁[i] := List.getElem_append_left h1
    have hv1 : (vs₁ ++ vs₂)[i]'(by simp [hl₁, hl₂]; omega) = vs₁[i]'(by omega) :=
      List.getElem_append_left (by omega)
    have hv2 : (vs₁ ++ vs₂)[i + 1]'(by simp [hl₁, hl₂]; omega) = vs₁[i + 1]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [hp, hv1, hv2]; exact hstep
  · by_cases h2 : i = P₁.length
    · subst h2
      have hp : (P₁ ++ e₀ :: P₂)[P₁.length]'(by simp) = e₀ := by
        rw [List.getElem_append_right le_rfl]; simp
      have hv1 : (vs₁ ++ vs₂)[P₁.length]'(by simp [hl₁, hl₂]; omega) = u := by
        rw [List.getElem_append_left (by omega)]
        have hne₁ : vs₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hgl := List.getLast?_eq_some_getLast hne₁
        rw [hlast₁] at hgl
        have h1 := Option.some.inj hgl.symm
        rw [List.getLast_eq_getElem] at h1
        simpa [hl₁] using h1
      have hv2 : (vs₁ ++ vs₂)[P₁.length + 1]'(by simp [hl₁, hl₂]) = v := by
        rw [List.getElem_append_right (by omega)]
        have hidx : P₁.length + 1 - vs₁.length = 0 := by omega
        simp only [hidx]
        cases vs₂ with
        | nil => simp at hl₂
        | cons a t => simpa using hhead₂
      rw [hp, hv1, hv2]; exact ⟨he₀, hends⟩
    · have hj : i - P₁.length - 1 < P₂.length := by omega
      have hstep := hw₂.2 (i - P₁.length - 1) hj
      have hp : (P₁ ++ e₀ :: P₂)[i]'(by simp; omega) = P₂[i - P₁.length - 1] := by
        rw [List.getElem_append_right (by omega)]
        have hcons : ∀ (k : ℕ) (hk : 0 < k) (hlt : k < (e₀ :: P₂).length),
            (e₀ :: P₂)[k]'hlt = P₂[k - 1]'(by simp at hlt; omega) := fun k hk hlt => by
          cases k with | zero => omega | succ q => rfl
        exact hcons (i - P₁.length) (by omega) _
      have hv1 : (vs₁ ++ vs₂)[i]'(by simp [hl₁, hl₂]; omega) = vs₂[i - P₁.length - 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      have hv2 : (vs₁ ++ vs₂)[i + 1]'(by simp [hl₁, hl₂]; omega) =
          vs₂[(i - P₁.length - 1) + 1]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [hp, hv1, hv2]; exact hstep

private theorem miss_update_mem_end {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ c : ℕ} {χ : E → Option ℕ} {e₀ : E} {w : V}
    (he₀E : e₀ ∈ G.edges) (hw : w ∈ G.ends e₀) (huncol : χ e₀ = none) :
    G.miss Δ (Function.update χ e₀ (some c)) w = (G.miss Δ χ w).erase c := by
  ext k; simp only [mem_miss, Finset.mem_erase]
  constructor
  · rintro ⟨hk, hno⟩
    refine ⟨fun hkc => hno e₀ he₀E hw (by simp [hkc]), hk, fun e heE hwe hec => ?_⟩
    by_cases hee : e = e₀
    · subst hee; rw [huncol] at hec; simp at hec
    · exact hno e heE hwe (by rwa [Function.update_of_ne hee])
  · rintro ⟨hne, hk, hno⟩
    refine ⟨hk, fun e heE hwe hec => ?_⟩
    by_cases hee : e = e₀
    · subst hee; simp only [Function.update_self, Option.some.injEq] at hec; exact hne hec.symm
    · rw [Function.update_of_ne hee] at hec; exact hno e heE hwe hec

private theorem not_mem_path_of_uncolored {V E : Type*} [DecidableEq V]
    {G : EdgeGraph V E} {Δ α β : ℕ} {χ : E → Option ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom Δ χ α β x y P) {e₀ : E} (huncol : χ e₀ = none) : e₀ ∉ P := by
  intro hm
  obtain ⟨k, hk, hek⟩ := List.getElem_of_mem hm
  have hcol : χ P[k] = some α ∨ χ P[k] = some β := by
    rcases hP.1.2 with halt | halt
    · have := halt k hk; split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
    · have := halt k hk; split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
  rw [hek, huncol] at hcol; rcases hcol with h | h <;> simp at h

/-! ### Cycle-closing case (`st.S lu = st.S lv`) -/

private theorem addEdge_cycle {n m : ℕ} {M : PathUFMap n m}
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} {χ : Fin m → Option ℕ}
    {st : PathUFState} {edgeBase : List ℕ} {i₀ cBit : ℕ}
    (hG : PathUFGraphInv M G Δ α β χ st edgeBase)
    (hi₀ : i₀ < M.K) (hcBit : cBit < 2) (huncol : χ (M.globE i₀ hi₀) = none)
    (hmu : colorOfBit α β cBit ∈ G.miss Δ χ (M.globV (M.edgeLU.getD i₀ 0) (M.edgeLU_lt i₀ hi₀)))
    (hmv : colorOfBit α β cBit ∈ G.miss Δ χ (M.globV (M.edgeLV.getD i₀ 0) (M.edgeLV_lt i₀ hi₀)))
    (hsame : st.S (M.edgeLU.getD i₀ 0) = st.S (M.edgeLV.getD i₀ 0)) :
    PathUFGraphInv M G Δ α β
      (Function.update χ (M.globE i₀ hi₀) (some (colorOfBit α β cBit)))
      st
      (edgeBase.set i₀ (xorBit cBit (st.par (M.edgeLU.getD i₀ 0)) + 1)) := by
  set lu := M.edgeLU.getD i₀ 0
  set lv := M.edgeLV.getD i₀ 0
  have hlu : lu < M.V := M.edgeLU_lt i₀ hi₀
  have hlv : lv < M.V := M.edgeLV_lt i₀ hi₀
  set e₀ := M.globE i₀ hi₀
  set c := colorOfBit α β cBit
  set c' := colorOfBit α β (flipBit cBit)
  set χ' := Function.update χ e₀ (some c)
  set eb' := edgeBase.set i₀ (xorBit cBit (st.par lu) + 1)
  obtain ⟨he₀E, he₀Ends⟩ := hG.matchesGraph i₀ hi₀
  have hpart' : G.IsPartialColoring Δ χ' := hG.isPartial.update_some he₀E he₀Ends hmu hmv
  have hlu_ne_lv : lu ≠ lv := fun heq => G.ne_of_ends_eq he₀E he₀Ends (by congr 1)
  have hc_ab : c = α ∨ c = β := by unfold c colorOfBit; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hmiss_u_ab : α ∈ G.miss Δ χ (M.globV lu hlu) ∨ β ∈ G.miss Δ χ (M.globV lu hlu) := by
    rcases hc_ab with h | h <;> [exact Or.inl (h ▸ hmu); exact Or.inr (h ▸ hmu)]
  have hmiss_v_ab : α ∈ G.miss Δ χ (M.globV lv hlv) ∨ β ∈ G.miss Δ χ (M.globV lv hlv) := by
    rcases hc_ab with h | h <;> [exact Or.inl (h ▸ hmv); exact Or.inr (h ▸ hmv)]
  have hmiss_update_ne : ∀ w : Fin n, w ≠ M.globV lu hlu → w ≠ M.globV lv hlv →
      G.miss Δ χ' w = G.miss Δ χ w := fun w h1 h2 =>
    miss_update_of_not_mem (by rw [he₀Ends, Sym2.mem_iff]; push Not; exact ⟨h1, h2⟩) (some c)
  have hmiss_lu : G.miss Δ χ' (M.globV lu hlu) = (G.miss Δ χ (M.globV lu hlu)).erase c :=
    miss_update_mem_end he₀E (by rw [he₀Ends]; exact Sym2.mem_mk_left _ _) huncol
  have hmiss_lv : G.miss Δ χ' (M.globV lv hlv) = (G.miss Δ χ (M.globV lv hlv)).erase c :=
    miss_update_mem_end he₀E (by rw [he₀Ends]; exact Sym2.mem_mk_right _ _) huncol
  have hru := hG.rep_lt lu hlu
  have hSru := hG.rep_rep lu hlu
  obtain ⟨he1, he2, P, vs, hP, hw, hhead, hlast, hnd, hmem, _, hszgt⟩ :=
    hG.pathComp_of_miss hlu hmiss_u_ab
  have hlu_vs : M.globV lu hlu ∈ vs := (hmem lu hlu).mpr rfl
  have hlv_vs : M.globV lv hlv ∈ vs := (hmem lv hlv).mpr hsame.symm
  have hgt : 1 < pufClassSize M.V st.S (st.S lu) := by
    rcases classSize_eq_one_or_gt_one hru hSru with h1 | hgt
    · exfalso
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
      have h1' : lu ∈ (Finset.range M.V).filter fun z => st.S z = st.S lu :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlu, rfl⟩
      have h2' : lv ∈ (Finset.range M.V).filter fun z => st.S z = st.S lu :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlv, hsame.symm⟩
      rw [hw_eq, Finset.mem_singleton] at h1' h2'; exact hlu_ne_lv (h1'.trans h2'.symm)
    · exact hgt
  obtain ⟨_, _, _, hm1_not, _, hm2_not⟩ := hszgt hgt
  have hlu_ep := mem_walkVertices_endpoints_of_miss hP hw hhead hlast hlu_vs hmiss_u_ab
  have hlv_ep := mem_walkVertices_endpoints_of_miss hP hw hhead hlast hlv_vs hmiss_v_ab
  have hc'_not_ep : ∀ {v : Fin n},
      (v = M.globV (st.ep (st.S lu)).1 he1 ∨ v = M.globV (st.ep (st.S lu)).2 he2) →
      c ∈ G.miss Δ χ v → c' ∉ G.miss Δ χ v := by
    intro v hvep hcm
    have hms := hG.ms_lt _ hru hSru
    rcases hvep with rfl | rfl
    · by_cases hceq : cBit = (st.ms (st.S lu)).1
      · change colorOfBit α β (flipBit cBit) ∉ _; rw [hceq]; exact hm1_not
      · exfalso; have hfl : cBit = flipBit (st.ms (st.S lu)).1 := by unfold flipBit; have := hms.1; omega
        exact hm1_not (hfl ▸ hcm)
    · by_cases hceq : cBit = (st.ms (st.S lu)).2
      · change colorOfBit α β (flipBit cBit) ∉ _; rw [hceq]; exact hm2_not
      · exfalso; have hfl : cBit = flipBit (st.ms (st.S lu)).2 := by unfold flipBit; have := hms.2; omega
        exact hm2_not (hfl ▸ hcm)
  have hc'_not_lu : c' ∉ G.miss Δ χ (M.globV lu hlu) := hc'_not_ep hlu_ep hmu
  have hc'_not_lv : c' ∉ G.miss Δ χ (M.globV lv hlv) := hc'_not_ep hlv_ep hmv
  have hnot_ab_of_erase : ∀ {s : Finset ℕ}, c ∉ s → c' ∉ s → α ∉ s ∧ β ∉ s := by
    intro s h1 h2
    dsimp only [c, c', colorOfBit, flipBit] at h1 h2
    by_cases hb : cBit = 0
    · simp only [hb, ↓reduceIte, show 1 - 0 ≠ 0 by omega] at h1 h2; exact ⟨h1, h2⟩
    · simp only [hb, ↓reduceIte, show 1 - cBit = 0 by omega] at h1 h2; exact ⟨h2, h1⟩
  refine {
    matchesGraph := hG.matchesGraph
    isPartial := hpart'
    hα := hG.hα
    hβ := hG.hβ
    hαβ := hG.hαβ
    rep_lt := hG.rep_lt
    rep_rep := hG.rep_rep
    par_lt := hG.par_lt
    ep_lt := hG.ep_lt
    ms_lt := hG.ms_lt
    edgeBase_len := by simp [eb', hG.edgeBase_len]
    edgeBase_lt := fun i hi => by
      rw [puf_getD_set, hG.edgeBase_len]
      split_ifs
      · have := xorBit_lt cBit (st.par lu); omega
      · exact hG.edgeBase_lt i hi
    ab_tracked := fun e heE hcab => by
      by_cases hee : e = e₀
      · exact ⟨i₀, hi₀, hee.symm⟩
      · rw [show χ' e = χ e from Function.update_of_ne hee _ _] at hcab
        exact hG.ab_tracked e heE hcab
    edge_decode_zero := fun i hi h0' => by
      rw [puf_getD_set, hG.edgeBase_len] at h0'
      have hne_i : i ≠ i₀ := by intro heq; subst heq; simp [hi₀] at h0'
      simp only [hne_i, false_and, ↓reduceIte] at h0'
      have hne_e : M.globE i hi ≠ e₀ := fun h => hne_i (M.globE_inj hi hi₀ h)
      rw [show χ' (M.globE i hi) = χ (M.globE i hi) from Function.update_of_ne hne_e _ _]
      exact hG.edge_decode_zero i hi h0'
    edge_decode_pos := fun i hi hpos' => by
      rw [puf_getD_set, hG.edgeBase_len] at hpos' ⊢
      by_cases hei : i = i₀
      · subst hei
        simp only [hi₀, and_self, ↓reduceIte]
        refine ⟨hsame, ?_⟩
        change Function.update χ e₀ (some c) e₀ =
          some (colorOfBit α β (xorBit (xorBit cBit (st.par lu) + 1 - 1) (st.par lu)))
        rw [Function.update_self, Nat.add_sub_cancel, xorBit_cancel_right hcBit]
      · simp only [hei, false_and, ↓reduceIte] at hpos' ⊢
        have hne_e : M.globE i hi ≠ e₀ := fun h => hei (M.globE_inj hi hi₀ h)
        rw [show χ' (M.globE i hi) = χ (M.globE i hi) from Function.update_of_ne hne_e _ _]
        exact hG.edge_decode_pos i hi hpos'
    comps := fun r' hr' hSr' => by
      by_cases hr'eq : r' = st.S lu
      · subst hr'eq
        left
        intro y hy hSy
        have hy_vs : M.globV y hy ∈ vs := (hmem y hy).mpr hSy
        by_cases hylu : y = lu
        · have hgy : M.globV y hy = M.globV lu hlu := by congr 1
          rw [hgy, hmiss_lu]
          exact hnot_ab_of_erase (Finset.notMem_erase _ _) (fun hm => hc'_not_lu (Finset.mem_of_mem_erase hm))
        · by_cases hylv : y = lv
          · have hgy : M.globV y hy = M.globV lv hlv := by congr 1
            rw [hgy, hmiss_lv]
            exact hnot_ab_of_erase (Finset.notMem_erase _ _) (fun hm => hc'_not_lv (Finset.mem_of_mem_erase hm))
          · have hy_ne_u : M.globV y hy ≠ M.globV lu hlu := fun h => hylu (M.globV_inj hy hlu h)
            have hy_ne_v : M.globV y hy ≠ M.globV lv hlv := fun h => hylv (M.globV_inj hy hlv h)
            rw [hmiss_update_ne _ hy_ne_u hy_ne_v]
            have hy_not_ep : M.globV y hy ≠ M.globV (st.ep (st.S lu)).1 he1 ∧
                M.globV y hy ≠ M.globV (st.ep (st.S lu)).2 he2 := by
              rcases hlu_ep with h1 | h1 <;> rcases hlv_ep with h2 | h2
              · exact absurd (M.globV_inj hlu hlv (h1.trans h2.symm)) hlu_ne_lv
              · exact ⟨h1 ▸ hy_ne_u, h2 ▸ hy_ne_v⟩
              · exact ⟨h2 ▸ hy_ne_v, h1 ▸ hy_ne_u⟩
              · exact absurd (M.globV_inj hlu hlv (h1.trans h2.symm)) hlu_ne_lv
            constructor <;> intro hm
            · rcases mem_walkVertices_endpoints_of_miss hP hw hhead hlast hy_vs (Or.inl hm) with h | h
              · exact hy_not_ep.1 h
              · exact hy_not_ep.2 h
            · rcases mem_walkVertices_endpoints_of_miss hP hw hhead hlast hy_vs (Or.inr hm) with h | h
              · exact hy_not_ep.1 h
              · exact hy_not_ep.2 h
      · have hmiss_r' : ∀ y (hy : y < M.V), st.S y = r' →
            G.miss Δ χ' (M.globV y hy) = G.miss Δ χ (M.globV y hy) := by
          intro y hy hSy
          apply hmiss_update_ne
          · intro h; exact hr'eq (hSy.symm.trans (by rw [M.globV_inj hy hlu h]))
          · intro h; exact hr'eq (hSy.symm.trans (by rw [M.globV_inj hy hlv h, hsame]))
        rcases hG.comps r' hr' hSr' with hcyc | hpath
        · left; intro y hy hSy; rw [hmiss_r' y hy hSy]; exact hcyc y hy hSy
        · right
          obtain ⟨he1', he2', P', vs', hP', hw', hhead', hlast', hnd', hmem', hsz1', hszgt'⟩ := hpath
          have he0_not : e₀ ∉ P' := not_mem_path_of_uncolored hP' huncol
          have he1'_r' : st.S (st.ep r').1 = r' := (hmem' _ he1').mp (by
            rw [← (puf_walkVertices_head_last hw' hhead' hlast').1]
            exact List.getElem_mem (by rw [hw'.1]; omega))
          have he2'_r' : st.S (st.ep r').2 = r' := (hmem' _ he2').mp (by
            rw [← (puf_walkVertices_head_last hw' hhead' hlast').2]
            exact List.getElem_mem (by rw [hw'.1]; omega))
          have hP'_still : G.IsMaxAltPathFrom Δ χ' α β (M.globV (st.ep r').1 he1')
              (M.globV (st.ep r').2 he2') P' := by
            refine ⟨⟨hP'.1.1, ?_⟩, ?_, ?_⟩
            · rcases hP'.1.2 with halt | halt
              · left; intro k hk
                have hne' : P'[k] ≠ e₀ := fun h => he0_not (h ▸ List.getElem_mem hk)
                rw [show χ' P'[k] = χ P'[k] from Function.update_of_ne hne' _ _]; exact halt k hk
              · right; intro k hk
                have hne' : P'[k] ≠ e₀ := fun h => he0_not (h ▸ List.getElem_mem hk)
                rw [show χ' P'[k] = χ P'[k] from Function.update_of_ne hne' _ _]; exact halt k hk
            · intro hnil; rw [hmiss_r' _ he1' he1'_r']; exact hP'.2.1 hnil
            · intro hne'; rw [hmiss_r' _ he1' he1'_r', hmiss_r' _ he2' he2'_r']; exact hP'.2.2 hne'
          refine ⟨he1', he2', P', vs', hP'_still, hw', hhead', hlast', hnd', hmem', hsz1', fun hgt' => ?_⟩
          rw [hmiss_r' _ he1' he1'_r', hmiss_r' _ he2' he2'_r']
          exact hszgt' hgt'
  }

/-! ### Oriented path extraction for path merging (`st.S lu ≠ st.S lv`) -/

private theorem oriented_path_from_end {n m : ℕ} {M : PathUFMap n m}
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} {χ : Fin m → Option ℕ}
    {st : PathUFState} {edgeBase : List ℕ} {e₀ : Fin m} {lu lv cBit : ℕ}
    (hG : PathUFGraphInv M G Δ α β χ st edgeBase)
    (hlu : lu < M.V) (hlv : lv < M.V) (hcBit : cBit < 2) (hsame : st.S lu ≠ st.S lv)
    (he₀E : e₀ ∈ G.edges) (he₀Ends : G.ends e₀ = s(M.globV lu hlu, M.globV lv hlv))
    (huncol : χ e₀ = none)
    (hmu : colorOfBit α β cBit ∈ G.miss Δ χ (M.globV lu hlu)) :
    let p1 := pufSurvivingEnd M.V st lu cBit
    let χ' := Function.update χ e₀ (some (colorOfBit α β cBit))
    ∃ (hp1 : p1.1 < M.V) (Pu : List (Fin m)) (vsu : List (Fin n)),
      p1.2 < 2 ∧
      G.IsMaxAltPathFrom Δ χ α β (M.globV p1.1 hp1) (M.globV lu hlu) Pu ∧
      G.WalkVertices Pu vsu ∧
      vsu.head? = some (M.globV p1.1 hp1) ∧
      vsu.getLast? = some (M.globV lu hlu) ∧
      vsu.Nodup ∧
      (∀ y (hy : y < M.V), M.globV y hy ∈ vsu ↔ st.S y = st.S lu) ∧
      colorOfBit α β p1.2 ∈ G.miss Δ χ' (M.globV p1.1 hp1) ∧
      colorOfBit α β (flipBit p1.2) ∉ G.miss Δ χ' (M.globV p1.1 hp1) := by
  dsimp only
  set ru := st.S lu
  set p1 := pufSurvivingEnd M.V st lu cBit
  set χ' := Function.update χ e₀ (some (colorOfBit α β cBit))
  have hru := hG.rep_lt lu hlu
  have hSru := hG.rep_rep lu hlu
  have hmiss_u_ab : α ∈ G.miss Δ χ (M.globV lu hlu) ∨ β ∈ G.miss Δ χ (M.globV lu hlu) := by
    unfold colorOfBit at hmu; split_ifs at hmu <;> [exact Or.inl hmu; exact Or.inr hmu]
  obtain ⟨heu1, heu2, Pu0, vsu0, hPu0, hwu0, hhu0, hlu0, hndu0, hmemu0, hszu1, hszugt⟩ :=
    hG.pathComp_of_miss hlu hmiss_u_ab
  have hmiss_lu : G.miss Δ χ' (M.globV lu hlu) = (G.miss Δ χ (M.globV lu hlu)).erase (colorOfBit α β cBit) :=
    miss_update_mem_end he₀E (by rw [he₀Ends]; exact Sym2.mem_mk_left _ _) huncol
  have hmiss_ne : ∀ w : Fin n, w ≠ M.globV lu hlu → w ≠ M.globV lv hlv →
      G.miss Δ χ' w = G.miss Δ χ w := fun w h1 h2 =>
    miss_update_of_not_mem (by rw [he₀Ends, Sym2.mem_iff]; push Not; exact ⟨h1, h2⟩)
      (some (colorOfBit α β cBit))
  have hp1_bounds : p1.1 < M.V ∧ p1.2 < 2 := by
    unfold p1 pufSurvivingEnd; dsimp only
    have hep := hG.ep_lt ru hru hSru; have hms := hG.ms_lt ru hru hSru
    split_ifs; exacts [⟨hlu, flipBit_lt⟩, ⟨hep.2, hms.2⟩, ⟨hep.1, hms.1⟩]
  rcases classSize_eq_one_or_gt_one hru hSru with h1 | hgt
  · obtain ⟨hre1, _, hnil⟩ := hszu1 h1
    have hlu_eq_ru : lu = ru := by
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
      have h1' : lu ∈ (Finset.range M.V).filter fun z => st.S z = ru :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlu, rfl⟩
      have h2' : ru ∈ (Finset.range M.V).filter fun z => st.S z = ru :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hru, hSru⟩
      rw [hw_eq, Finset.mem_singleton] at h1' h2'; omega
    have hp1_eq : p1 = (lu, flipBit cBit) := by unfold p1 pufSurvivingEnd; simp [h1]
    have hp1_1 : p1.1 = lu := congrArg Prod.fst hp1_eq
    have hp1_2 : p1.2 = flipBit cBit := congrArg Prod.snd hp1_eq
    have hboth := hPu0.2.1 hnil
    have hglu : M.globV lu hlu = M.globV (st.ep ru).1 heu1 := by congr 1; exact hlu_eq_ru.trans hre1.symm
    have hgp1 : M.globV p1.1 hp1_bounds.1 = M.globV lu hlu := by congr 1
    refine ⟨hp1_bounds.1, [], [M.globV lu hlu], hp1_bounds.2, ?_, WalkVertices.nil _,
      by simp [hgp1], by simp, List.nodup_singleton _, fun y hy => ?_, ?_, ?_⟩
    · rw [hgp1]; refine ⟨⟨IsPathFrom.nil _, Or.inl (AltColors.nil _ _ _)⟩,
        fun _ => by rw [hglu]; exact hboth, fun h => absurd rfl h⟩
    · simp only [List.mem_singleton]
      refine ⟨fun h => by rw [M.globV_inj hy hlu h], fun hSy => ?_⟩
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
      have h1' : y ∈ (Finset.range M.V).filter fun z => st.S z = ru :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy, hSy⟩
      have h2' : lu ∈ (Finset.range M.V).filter fun z => st.S z = ru :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlu, rfl⟩
      rw [hw_eq, Finset.mem_singleton] at h1' h2'; congr 1; omega
    · rw [hgp1, hmiss_lu, hp1_2]
      refine Finset.mem_erase.mpr ⟨(colorOfBit_ne_flipBit hG.hαβ hcBit).symm, ?_⟩
      rw [hglu]; unfold colorOfBit; split_ifs; exacts [hboth.1, hboth.2]
    · rw [hgp1, hmiss_lu, hp1_2, flipBit_invol hcBit]; exact Finset.notMem_erase _ _
  · obtain ⟨hne, _, hm1_in, hm1_not, hm2_in, hm2_not⟩ := hszugt hgt
    have hne_sz : pufClassSize M.V st.S (st.S lu) ≠ 1 := by omega
    have hlu_vs : M.globV lu hlu ∈ vsu0 := (hmemu0 lu hlu).mpr rfl
    rcases mem_walkVertices_endpoints_of_miss hPu0 hwu0 hhu0 hlu0 hlu_vs hmiss_u_ab with h1 | h2
    · have hlu_e1 : (st.ep (st.S lu)).1 = lu := (M.globV_inj hlu heu1 h1).symm
      have hp1_eq : p1 = ((st.ep (st.S lu)).2, (st.ms (st.S lu)).2) := by
        unfold p1 pufSurvivingEnd; dsimp only
        simp only [hne_sz, hlu_e1, ↓reduceIte]
      have hp1_1 : p1.1 = (st.ep (st.S lu)).2 := by rw [hp1_eq]
      have hp1_2 : p1.2 = (st.ms (st.S lu)).2 := by rw [hp1_eq]
      have hgp1 : M.globV p1.1 hp1_bounds.1 = M.globV (st.ep (st.S lu)).2 heu2 := by congr 1
      have hp1_ne_lu : M.globV p1.1 hp1_bounds.1 ≠ M.globV lu hlu := fun h =>
        hne (hlu_e1.trans ((M.globV_inj hp1_bounds.1 hlu h).symm.trans hp1_1))
      have hp1_ne_lv : M.globV p1.1 hp1_bounds.1 ≠ M.globV lv hlv := fun h => by
        have hS2 : st.S (st.ep (st.S lu)).2 = st.S lu := (hmemu0 _ heu2).mp (by
          rw [← (puf_walkVertices_head_last hwu0 hhu0 hlu0).2]
          exact List.getElem_mem (by rw [hwu0.1]; omega))
        exact hsame (by dsimp only [ru]; rw [← hS2, ← hp1_1, M.globV_inj hp1_bounds.1 hlv h])
      refine ⟨hp1_bounds.1, Pu0.reverse, vsu0.reverse, hp1_bounds.2, ?_, hwu0.reverse, ?_, ?_,
        List.nodup_reverse.mpr hndu0, fun y hy => by rw [List.mem_reverse]; exact hmemu0 y hy, ?_, ?_⟩
      · rw [hgp1, h1]; exact hPu0.reverse
      · rw [hgp1, List.head?_reverse, hlu0]
      · rw [h1, List.getLast?_reverse, hhu0]
      · rw [hmiss_ne _ hp1_ne_lu hp1_ne_lv, hgp1, hp1_2]; exact hm2_in
      · rw [hmiss_ne _ hp1_ne_lu hp1_ne_lv, hgp1, hp1_2]; exact hm2_not
    · have hlu_e2 : (st.ep (st.S lu)).2 = lu := (M.globV_inj hlu heu2 h2).symm
      have hne_e1 : (st.ep (st.S lu)).1 ≠ lu := fun h => hne (h.trans hlu_e2.symm)
      have hp1_eq : p1 = ((st.ep (st.S lu)).1, (st.ms (st.S lu)).1) := by
        unfold p1 pufSurvivingEnd; dsimp only
        simp only [hne_sz, hne_e1, ↓reduceIte]
      have hp1_1 : p1.1 = (st.ep (st.S lu)).1 := by rw [hp1_eq]
      have hp1_2 : p1.2 = (st.ms (st.S lu)).1 := by rw [hp1_eq]
      have hgp1 : M.globV p1.1 hp1_bounds.1 = M.globV (st.ep (st.S lu)).1 heu1 := by congr 1
      have hp1_ne_lu : M.globV p1.1 hp1_bounds.1 ≠ M.globV lu hlu := fun h =>
        hne_e1 (hp1_1.symm.trans (M.globV_inj hp1_bounds.1 hlu h))
      have hp1_ne_lv : M.globV p1.1 hp1_bounds.1 ≠ M.globV lv hlv := fun h => by
        have hS1 : st.S (st.ep (st.S lu)).1 = st.S lu := (hmemu0 _ heu1).mp (by
          rw [← (puf_walkVertices_head_last hwu0 hhu0 hlu0).1]
          exact List.getElem_mem (by rw [hwu0.1]; omega))
        exact hsame (by dsimp only [ru]; rw [← hS1, ← hp1_1, M.globV_inj hp1_bounds.1 hlv h])
      refine ⟨hp1_bounds.1, Pu0, vsu0, hp1_bounds.2, by rwa [hgp1, h2], hwu0, by rwa [hgp1],
        by rwa [h2], hndu0, hmemu0, ?_, ?_⟩
      · rw [hmiss_ne _ hp1_ne_lu hp1_ne_lv, hgp1, hp1_2]; exact hm1_in
      · rw [hmiss_ne _ hp1_ne_lu hp1_ne_lv, hgp1, hp1_2]; exact hm1_not

/-! ### Path-merging case (`st.S lu ≠ st.S lv`) -/

private theorem addEdge_merge {n m : ℕ} {M : PathUFMap n m}
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} {χ : Fin m → Option ℕ}
    {st st' : PathUFState} {edgeBase : List ℕ} {i₀ cBit r : ℕ}
    (hG : PathUFGraphInv M G Δ α β χ st edgeBase)
    (hi₀ : i₀ < M.K) (hcBit : cBit < 2) (huncol : χ (M.globE i₀ hi₀) = none)
    (hmu : colorOfBit α β cBit ∈ G.miss Δ χ (M.globV (M.edgeLU.getD i₀ 0) (M.edgeLU_lt i₀ hi₀)))
    (hmv : colorOfBit α β cBit ∈ G.miss Δ χ (M.globV (M.edgeLV.getD i₀ 0) (M.edgeLV_lt i₀ hi₀)))
    (hsame : st.S (M.edgeLU.getD i₀ 0) ≠ st.S (M.edgeLV.getD i₀ 0))
    (hlink : IsPathUFLink st (st.S (M.edgeLU.getD i₀ 0)) (st.S (M.edgeLV.getD i₀ 0))
      ((pufSurvivingEnd M.V st (M.edgeLU.getD i₀ 0) cBit).1,
       (pufSurvivingEnd M.V st (M.edgeLV.getD i₀ 0) cBit).1)
      ((pufSurvivingEnd M.V st (M.edgeLU.getD i₀ 0) cBit).2,
       (pufSurvivingEnd M.V st (M.edgeLV.getD i₀ 0) cBit).2) r st') :
    PathUFGraphInv M G Δ α β
      (Function.update χ (M.globE i₀ hi₀) (some (colorOfBit α β cBit)))
      st'
      (edgeBase.set i₀ (xorBit cBit (st.par (M.edgeLU.getD i₀ 0)) + 1)) := by
  set lu := M.edgeLU.getD i₀ 0
  set lv := M.edgeLV.getD i₀ 0
  have hlu : lu < M.V := M.edgeLU_lt i₀ hi₀
  have hlv : lv < M.V := M.edgeLV_lt i₀ hi₀
  set e₀ := M.globE i₀ hi₀
  set c := colorOfBit α β cBit
  set c' := colorOfBit α β (flipBit cBit)
  set χ' := Function.update χ e₀ (some c)
  set eb' := edgeBase.set i₀ (xorBit cBit (st.par lu) + 1)
  set ru := st.S lu
  set rv := st.S lv
  set p1 := pufSurvivingEnd M.V st lu cBit
  set p2 := pufSurvivingEnd M.V st lv cBit
  obtain ⟨he₀E, he₀Ends⟩ := hG.matchesGraph i₀ hi₀
  have hpart' : G.IsPartialColoring Δ χ' := hG.isPartial.update_some he₀E he₀Ends hmu hmv
  have hlu_ne_lv : lu ≠ lv := fun heq => G.ne_of_ends_eq he₀E he₀Ends (by congr 1)
  have hru := hG.rep_lt lu hlu
  have hrv := hG.rep_lt lv hlv
  have hSru := hG.rep_rep lu hlu
  have hSrv := hG.rep_rep lv hlv
  -- Extract both oriented paths using `oriented_path_from_end` (using `Sym2.eq_swap` for `lv`)
  obtain ⟨hp1_lt, Pu, vsu, hp1_m, hPu, hwu, hhu, hlu', hndu, hmemu, hmp1_in, hmp1_not⟩ :=
    oriented_path_from_end hG hlu hlv hcBit hsame he₀E he₀Ends huncol hmu
  obtain ⟨hp2_lt, Pv_rev, vsv_rev, hp2_m, hPv_rev, hwv_rev, hhv_rev, hlv_rev, hndv_rev, hmemv_rev,
      hmp2_in, hmp2_not⟩ :=
    oriented_path_from_end hG hlv hlu hcBit (Ne.symm hsame) he₀E
      (he₀Ends.trans Sym2.eq_swap) huncol hmv
  set Pv := Pv_rev.reverse
  set vsv := vsv_rev.reverse
  have hPv : G.IsMaxAltPathFrom Δ χ α β (M.globV lv hlv) (M.globV p2.1 hp2_lt) Pv := hPv_rev.reverse
  have hwv : G.WalkVertices Pv vsv := hwv_rev.reverse
  have hhv : vsv.head? = some (M.globV lv hlv) := by simp [vsv, List.head?_reverse, hlv_rev]
  have hlv' : vsv.getLast? = some (M.globV p2.1 hp2_lt) := by
    simp only [vsv, List.getLast?_reverse, hhv_rev]; rfl
  have hndv : vsv.Nodup := List.nodup_reverse.mpr hndv_rev
  have hmemv : ∀ y (hy : y < M.V), M.globV y hy ∈ vsv ↔ st.S y = rv := fun y hy => by
    simp only [vsv, List.mem_reverse]; exact hmemv_rev y hy
  -- Disjointness of `vsu` and `vsv`
  have hdisj_vs : ∀ w ∈ vsu, w ∉ vsv := by
    intro w hw1 hw2
    have hw_ex : ∃ y, ∃ hy : y < M.V, M.globV y hy = w := by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw1
      by_cases hPu_nil : Pu = []
      · subst hPu_nil
        have hk0 : k = 0 := by have := hwu.1; simp at this; omega
        subst hk0
        exact ⟨p1.1, hp1_lt, (puf_walkVertices_head_last hwu hhu hlu').1.symm⟩
      · have hstep_ex : ∃ e ∈ Pu, vsu[k] ∈ G.ends e := by
          by_cases hklt : k < Pu.length
          · exact ⟨Pu[k], List.getElem_mem hklt, by rw [(hwu.2 k hklt).2]; exact Sym2.mem_mk_left _ _⟩
          · have hkl : k = Pu.length := by have := hwu.1; omega
            have hpos : 0 < Pu.length := List.length_pos_iff.mpr hPu_nil
            refine ⟨Pu[Pu.length - 1], List.getElem_mem (by omega), ?_⟩
            have hs := (hwu.2 (Pu.length - 1) (by omega)).2
            have hvk : vsu[k] = vsu[Pu.length - 1 + 1]'(by rw [hwu.1]; omega) := by congr 1; omega
            rw [hs, hvk]; exact Sym2.mem_mk_right _ _
        obtain ⟨e, hePu, hwe⟩ := hstep_ex
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hePu
        have heE := (hwu.2 j hj).1
        have hcol : χ Pu[j] = some α ∨ χ Pu[j] = some β := by
          rcases hPu.1.2 with halt | halt
          · have := halt j hj; split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
          · have := halt j hj; split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
        obtain ⟨idx, hidx, hidxeq⟩ := hG.ab_tracked Pu[j] heE hcol
        rw [← hidxeq] at hwe
        rw [(hG.matchesGraph idx hidx).2, Sym2.mem_iff] at hwe
        rcases hwe with h | h
        · exact ⟨M.edgeLU.getD idx 0, M.edgeLU_lt idx hidx, h.symm⟩
        · exact ⟨M.edgeLV.getD idx 0, M.edgeLV_lt idx hidx, h.symm⟩
    obtain ⟨y, hy, rfl⟩ := hw_ex
    exact hsame (((hmemu y hy).mp hw1).symm.trans ((hmemv y hy).mp hw2))
  -- Build concatenated maximal path `Pcat := Pu ++ e₀ :: Pv`
  set Pcat := Pu ++ e₀ :: Pv
  set vscat := vsu ++ vsv
  have hvsu_ne : vsu ≠ [] := List.ne_nil_of_length_pos (by rw [hwu.1]; omega)
  have hvsv_ne : vsv ≠ [] := List.ne_nil_of_length_pos (by rw [hwv.1]; omega)
  have hnd_cat : vscat.Nodup :=
    List.nodup_append.mpr ⟨hndu, hndv, fun a ha b hb hab => hdisj_vs a ha (hab ▸ hb)⟩
  have hw_cat : G.WalkVertices Pcat vscat := walkVertices_concat hwu hlu' hwv hhv he₀E he₀Ends
  have hhead_cat : vscat.head? = some (M.globV p1.1 hp1_lt) := by
    rw [List.head?_append_of_ne_nil _ hvsu_ne, hhu]
  have hlast_cat : vscat.getLast? = some (M.globV p2.1 hp2_lt) := by
    rw [List.getLast?_append_of_ne_nil _ hvsv_ne, hlv']
  have he0_not_Pu : e₀ ∉ Pu := not_mem_path_of_uncolored hPu huncol
  have he0_not_Pv : e₀ ∉ Pv := not_mem_path_of_uncolored hPv huncol
  -- Alternating colors on `Pu`, `Pv`, and `Pcat`
  have hPu_alt : AltColors χ (if Pu.length % 2 = 0 then c else c')
      (if Pu.length % 2 = 0 then c' else c) Pu := by
    by_cases hnil : Pu = []
    · rw [hnil]; exact AltColors.nil _ _ _
    · have hrev_alt : AltColors χ c' c Pu.reverse := by
        have hrev := hPu.reverse
        have hrev_ne : Pu.reverse ≠ [] := by simp [hnil]
        by_cases hcb : cBit = 0
        · have hc_eq : c = α := by dsimp only [c, colorOfBit]; simp [hcb]
          have hc'_eq : c' = β := by dsimp only [c']; rw [colorOfBit_flipBit α β hcBit]; simp [hcb]
          rw [hc_eq, hc'_eq]; exact (hrev.first_altColors_of_miss (hc_eq ▸ hmu) hrev_ne).1
        · have hc_eq : c = β := by dsimp only [c, colorOfBit]; simp [hcb]
          have hc'_eq : c' = α := by dsimp only [c']; rw [colorOfBit_flipBit α β hcBit]; simp [hcb]
          rw [hc_eq, hc'_eq]; exact (hrev.symm.first_altColors_of_miss (hc_eq ▸ hmu) hrev_ne).1
      intro i hi
      have hr := hrev_alt (Pu.length - 1 - i) (by simp; omega)
      rw [List.getElem_reverse] at hr
      have hidx : Pu.length - 1 - (Pu.length - 1 - i) = i := by omega
      simp only [hidx] at hr
      rw [hr]
      by_cases hev : Pu.length % 2 = 0 <;> by_cases hi2 : i % 2 = 0
      · simp [hev, hi2, show (Pu.length - 1 - i) % 2 ≠ 0 by omega]
      · simp [hev, hi2, show (Pu.length - 1 - i) % 2 = 0 by omega]
      · simp [hev, hi2, show (Pu.length - 1 - i) % 2 = 0 by omega]
      · simp [hev, hi2, show (Pu.length - 1 - i) % 2 ≠ 0 by omega]
  have hPv_alt : AltColors χ c' c Pv := by
    by_cases hnil : Pv = []
    · rw [hnil]; exact AltColors.nil _ _ _
    · by_cases hcb : cBit = 0
      · have hc_eq : c = α := by dsimp only [c, colorOfBit]; simp [hcb]
        have hc'_eq : c' = β := by dsimp only [c']; rw [colorOfBit_flipBit α β hcBit]; simp [hcb]
        rw [hc_eq, hc'_eq]; exact (hPv.first_altColors_of_miss (hc_eq ▸ hmv) hnil).1
      · have hc_eq : c = β := by dsimp only [c, colorOfBit]; simp [hcb]
        have hc'_eq : c' = α := by dsimp only [c']; rw [colorOfBit_flipBit α β hcBit]; simp [hcb]
        rw [hc_eq, hc'_eq]; exact (hPv.symm.first_altColors_of_miss (hc_eq ▸ hmv) hnil).1
  have hPcat_alt : AltColors χ' α β Pcat ∨ AltColors χ' β α Pcat := by
    have hcat : AltColors χ' (if Pu.length % 2 = 0 then c else c')
        (if Pu.length % 2 = 0 then c' else c) Pcat := by
      intro i hi
      simp only [Pcat, List.length_append, List.length_cons] at hi
      by_cases h1 : i < Pu.length
      · have hp : Pcat[i]'(by simp [Pcat]; omega) = Pu[i] := List.getElem_append_left h1
        have hne' : Pu[i] ≠ e₀ := fun h => he0_not_Pu (h ▸ List.getElem_mem h1)
        rw [hp, show χ' Pu[i] = χ Pu[i] from Function.update_of_ne hne' _ _]
        exact hPu_alt i h1
      · by_cases h2 : i = Pu.length
        · subst h2
          have hp : Pcat[Pu.length]'(by simp [Pcat]) = e₀ := by
            simp only [Pcat]; rw [List.getElem_append_right le_rfl]; simp
          rw [hp, show χ' e₀ = some c from Function.update_self _ _ _]
          by_cases hev : Pu.length % 2 = 0 <;> simp [hev]
        · have hj : i - Pu.length - 1 < Pv.length := by omega
          have hp : Pcat[i]'(by simp [Pcat]; omega) = Pv[i - Pu.length - 1] := by
            simp only [Pcat]; rw [List.getElem_append_right (by omega)]
            have hcons : ∀ (k : ℕ) (hk : 0 < k) (hlt : k < (e₀ :: Pv).length),
                (e₀ :: Pv)[k]'hlt = Pv[k - 1]'(by simp at hlt; omega) := fun k hk hlt => by
              cases k with
              | zero => omega
              | succ q => rfl
            exact hcons (i - Pu.length) (by omega) _
          have hne' : Pv[i - Pu.length - 1] ≠ e₀ := fun h => he0_not_Pv (h ▸ List.getElem_mem hj)
          rw [hp, show χ' Pv[i - Pu.length - 1] = χ Pv[i - Pu.length - 1] from
            Function.update_of_ne hne' _ _, hPv_alt (i - Pu.length - 1) hj]
          by_cases hev : Pu.length % 2 = 0 <;> by_cases hi2 : i % 2 = 0
          · simp [hev, hi2, show (i - Pu.length - 1) % 2 ≠ 0 by omega]
          · simp [hev, hi2, show (i - Pu.length - 1) % 2 = 0 by omega]
          · simp [hev, hi2, show (i - Pu.length - 1) % 2 = 0 by omega]
          · simp [hev, hi2, show (i - Pu.length - 1) % 2 ≠ 0 by omega]
    by_cases hcb : cBit = 0
    · have hc_eq : c = α := by dsimp only [c, colorOfBit]; simp [hcb]
      have hc'_eq : c' = β := by dsimp only [c']; rw [colorOfBit_flipBit α β hcBit]; simp [hcb]
      by_cases hev : Pu.length % 2 = 0
      · left; simpa [hev, hc_eq, hc'_eq] using hcat
      · right; simpa [hev, hc_eq, hc'_eq] using hcat
    · have hc_eq : c = β := by dsimp only [c, colorOfBit]; simp [hcb]
      have hc'_eq : c' = α := by dsimp only [c']; rw [colorOfBit_flipBit α β hcBit]; simp [hcb]
      by_cases hev : Pu.length % 2 = 0
      · right; simpa [hev, hc_eq, hc'_eq] using hcat
      · left; simpa [hev, hc_eq, hc'_eq] using hcat
  have hPcat_ne : Pcat ≠ [] := by simp [Pcat]
  have hcolor_or : ∀ (S : Finset ℕ) (b : ℕ), colorOfBit α β b ∈ S → α ∈ S ∨ β ∈ S := by
    intro S b hb; unfold colorOfBit at hb; split_ifs at hb
    · exact Or.inl hb
    · exact Or.inr hb
  have hPcat_max : G.IsMaxAltPathFrom Δ χ' α β (M.globV p1.1 hp1_lt) (M.globV p2.1 hp2_lt) Pcat :=
    ⟨⟨⟨vscat, hw_cat, hhead_cat, hlast_cat, hnd_cat⟩, hPcat_alt⟩,
      fun h => absurd h hPcat_ne, fun _ => ⟨hcolor_or _ _ hmp1_in, hcolor_or _ _ hmp2_in⟩⟩
  have hp1_ne_p2 : p1.1 ≠ p2.1 := fun heq => by
    have hm1 : M.globV p1.1 hp1_lt ∈ vsu := by
      rw [← (puf_walkVertices_head_last hwu hhu hlu').1]
      exact List.getElem_mem (by rw [hwu.1]; omega)
    have hm2 : M.globV p1.1 hp1_lt ∈ vsv := by
      have : M.globV p1.1 hp1_lt = M.globV p2.1 hp2_lt := by congr 1
      rw [this, ← (puf_walkVertices_head_last hwv hhv hlv').2]
      exact List.getElem_mem (by rw [hwv.1]; omega)
    exact hdisj_vs _ hm1 hm2
  have hmiss_ne : ∀ w : Fin n, w ≠ M.globV lu hlu → w ≠ M.globV lv hlv →
      G.miss Δ χ' w = G.miss Δ χ w := fun w h1 h2 =>
    miss_update_of_not_mem (by rw [he₀Ends, Sym2.mem_iff]; push Not; exact ⟨h1, h2⟩) (some c)
  -- Close both symmetric link orientations (`r = ru` vs `r = rv`) uniformly
  have hfinish : ∀ (rWin rLose : ℕ),
      ((rWin = ru ∧ rLose = rv) ∨ (rWin = rv ∧ rLose = ru)) →
      st' = pathUFLinkState st rWin rLose (p1.1, p2.1) (p1.2, p2.2) →
      PathUFGraphInv M G Δ α β χ' st' eb' := by
    intro rWin rLose hor hst'
    rw [hst']
    have hrWin : rWin < M.V := by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hSrWin : st.S rWin = rWin := by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hne_wl : rWin ≠ rLose := by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hsame, Ne.symm hsame]
    have hmem_cat : ∀ y (hy : y < M.V),
        M.globV y hy ∈ vscat ↔ (if st.S y = rLose then rWin else st.S y) = rWin := by
      intro y hy
      simp only [vscat, List.mem_append, hmemu y hy, hmemv y hy]
      rcases hor with ⟨hW, hL⟩ | ⟨hW, hL⟩
      · rw [hW, hL]; dsimp only [ru, rv]; by_cases h1 : st.S y = st.S lv <;> simp [h1]
      · rw [hW, hL]; dsimp only [ru, rv]; by_cases h1 : st.S y = st.S lu <;> simp [h1]
    refine {
      matchesGraph := hG.matchesGraph
      isPartial := hpart'
      hα := hG.hα
      hβ := hG.hβ
      hαβ := hG.hαβ
      rep_lt := fun y hy => by
        dsimp only [pathUFLinkState]; split_ifs; exacts [hrWin, hG.rep_lt y hy]
      rep_rep := fun y hy => by
        dsimp only [pathUFLinkState]
        by_cases h1 : st.S y = rLose
        · simp [h1, hSrWin, hne_wl]
        · simp [h1, hG.rep_rep y hy]
      par_lt := hG.par_lt
      ep_lt := fun r' hr' hSr' => by
        dsimp only [pathUFLinkState] at hSr' ⊢
        by_cases h1 : st.S r' = rLose
        · simp only [h1, ↓reduceIte] at hSr'
          subst hSr'; exact absurd (hSrWin.symm.trans h1) hne_wl
        · simp only [h1, ↓reduceIte] at hSr'
          split_ifs; exacts [⟨hp1_lt, hp2_lt⟩, hG.ep_lt r' hr' hSr']
      ms_lt := fun r' hr' hSr' => by
        dsimp only [pathUFLinkState] at hSr' ⊢
        by_cases h1 : st.S r' = rLose
        · simp only [h1, ↓reduceIte] at hSr'
          subst hSr'; exact absurd (hSrWin.symm.trans h1) hne_wl
        · simp only [h1, ↓reduceIte] at hSr'
          split_ifs; exacts [⟨hp1_m, hp2_m⟩, hG.ms_lt r' hr' hSr']
      edgeBase_len := by simp [eb', hG.edgeBase_len]
      edgeBase_lt := fun i hi => by
        rw [puf_getD_set, hG.edgeBase_len]
        split_ifs
        · have := xorBit_lt cBit (st.par lu); omega
        · exact hG.edgeBase_lt i hi
      ab_tracked := fun e heE hcab => by
        by_cases hee : e = e₀
        · exact ⟨i₀, hi₀, hee.symm⟩
        · rw [show χ' e = χ e from Function.update_of_ne hee _ _] at hcab
          exact hG.ab_tracked e heE hcab
      edge_decode_zero := fun i hi h0' => by
        rw [puf_getD_set, hG.edgeBase_len] at h0'
        have hne_i : i ≠ i₀ := by intro heq; subst heq; simp [hi₀] at h0'
        simp only [hne_i, false_and, ↓reduceIte] at h0'
        have hne_e : M.globE i hi ≠ e₀ := fun h => hne_i (M.globE_inj hi hi₀ h)
        rw [show χ' (M.globE i hi) = χ (M.globE i hi) from Function.update_of_ne hne_e _ _]
        exact hG.edge_decode_zero i hi h0'
      edge_decode_pos := fun i hi hpos' => by
        dsimp only [pathUFLinkState]
        rw [puf_getD_set, hG.edgeBase_len] at hpos' ⊢
        by_cases hei : i = i₀
        · subst hei
          simp only [hi₀, and_self, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · change (if ru = rLose then rWin else ru) = (if rv = rLose then rWin else rv)
            rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hsame, Ne.symm hsame]
          · change Function.update χ e₀ (some c) e₀ =
              some (colorOfBit α β (xorBit (xorBit cBit (st.par lu) + 1 - 1) (st.par lu)))
            rw [Function.update_self, Nat.add_sub_cancel, xorBit_cancel_right hcBit]
        · simp only [hei, false_and, ↓reduceIte] at hpos' ⊢
          obtain ⟨hS_eq, hcol⟩ := hG.edge_decode_pos i hi hpos'
          refine ⟨by rw [hS_eq], ?_⟩
          have hne_e : M.globE i hi ≠ e₀ := fun h => hei (M.globE_inj hi hi₀ h)
          rw [show χ' (M.globE i hi) = χ (M.globE i hi) from Function.update_of_ne hne_e _ _]
          exact hcol
      comps := fun r' hr' hSr' => by
        dsimp only [pathUFLinkState] at hSr'
        by_cases h1 : st.S r' = rLose
        · simp only [h1, ↓reduceIte] at hSr'
          subst hSr'; exact absurd (hSrWin.symm.trans h1) hne_wl
        · simp only [h1, ↓reduceIte] at hSr'
          by_cases hr'eq : r' = rWin
          · rcases hr'eq with rfl
            right
            dsimp only [IsPathComp, pathUFLinkState]
            simp only [↓reduceIte]
            refine ⟨hp1_lt, hp2_lt, Pcat, vscat, hPcat_max, hw_cat, hhead_cat, hlast_cat,
              hnd_cat, hmem_cat, fun hsz1' => ?_, fun _ => ?_⟩
            · exfalso
              have hlu_in : lu ∈ (Finset.range M.V).filter
                  (fun z => (if st.S z = rLose then r' else st.S z) = r') := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlu, ?_⟩
                change (if ru = rLose then r' else ru) = r'
                rcases hor with ⟨hW, hL⟩ | ⟨hW, hL⟩
                · rw [hW, hL]; split_ifs <;> rfl
                · rw [hW, hL]; simp
              have hlv_in : lv ∈ (Finset.range M.V).filter
                  (fun z => (if st.S z = rLose then r' else st.S z) = r') := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlv, ?_⟩
                change (if rv = rLose then r' else rv) = r'
                rcases hor with ⟨hW, hL⟩ | ⟨hW, hL⟩
                · rw [hW, hL]; simp
                · rw [hW, hL]; split_ifs <;> rfl
              obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsz1'
              rw [hw_eq, Finset.mem_singleton] at hlu_in hlv_in
              exact hlu_ne_lv (hlu_in.trans hlv_in.symm)
            · exact ⟨hp1_ne_p2, hPcat_ne, hmp1_in, hmp1_not, hmp2_in, hmp2_not⟩
          · have hr'_ne_ru : r' ≠ ru := by
              rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hr'eq, fun h => h1 (hSr'.trans h)]
            have hr'_ne_rv : r' ≠ rv := by
              rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [fun h => h1 (hSr'.trans h), hr'eq]
            have hS_iff : ∀ y, (if st.S y = rLose then rWin else st.S y) = r' ↔ st.S y = r' := by
              intro y; split_ifs with hL
              · exact ⟨fun h => absurd h.symm hr'eq, fun h => absurd (h.symm.trans hL) (by
                  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hr'_ne_rv, hr'_ne_ru])⟩
              · rfl
            have hmiss_r' : ∀ y (hy : y < M.V), st.S y = r' →
                G.miss Δ χ' (M.globV y hy) = G.miss Δ χ (M.globV y hy) := by
              intro y hy hSy
              apply hmiss_ne
              · intro h; exact hr'_ne_ru (hSy.symm.trans (by rw [M.globV_inj hy hlu h]))
              · intro h; exact hr'_ne_rv (hSy.symm.trans (by rw [M.globV_inj hy hlv h]))
            have hcs_eq : pufClassSize M.V (fun z => if st.S z = rLose then rWin else st.S z) r' =
                pufClassSize M.V st.S r' := by
              rw [pufClassSize_link hne_wl]
              simp [hr'eq, show r' ≠ rLose from fun h => h1 (hSr'.trans h)]
            rcases hG.comps r' hr' hSr' with hcyc | hpath
            · left; intro y hy hSy'
              have hSy := (hS_iff y).mp hSy'
              rw [hmiss_r' y hy hSy]; exact hcyc y hy hSy
            · right
              obtain ⟨he1', he2', P', vs', hP', hw', hhead', hlast', hnd', hmem', hsz1', hszgt'⟩ := hpath
              have he0_not : e₀ ∉ P' := not_mem_path_of_uncolored hP' huncol
              have he1'_r' : st.S (st.ep r').1 = r' := (hmem' _ he1').mp (by
                rw [← (puf_walkVertices_head_last hw' hhead' hlast').1]
                exact List.getElem_mem (by rw [hw'.1]; omega))
              have he2'_r' : st.S (st.ep r').2 = r' := (hmem' _ he2').mp (by
                rw [← (puf_walkVertices_head_last hw' hhead' hlast').2]
                exact List.getElem_mem (by rw [hw'.1]; omega))
              have hP'_still : G.IsMaxAltPathFrom Δ χ' α β (M.globV (st.ep r').1 he1')
                  (M.globV (st.ep r').2 he2') P' := by
                refine ⟨⟨hP'.1.1, ?_⟩, ?_, ?_⟩
                · rcases hP'.1.2 with halt | halt
                  · left; intro k hk
                    have hne' : P'[k] ≠ e₀ := fun h => he0_not (h ▸ List.getElem_mem hk)
                    rw [show χ' P'[k] = χ P'[k] from Function.update_of_ne hne' _ _]; exact halt k hk
                  · right; intro k hk
                    have hne' : P'[k] ≠ e₀ := fun h => he0_not (h ▸ List.getElem_mem hk)
                    rw [show χ' P'[k] = χ P'[k] from Function.update_of_ne hne' _ _]; exact halt k hk
                · intro hnil; rw [hmiss_r' _ he1' he1'_r']; exact hP'.2.1 hnil
                · intro hne'; rw [hmiss_r' _ he1' he1'_r', hmiss_r' _ he2' he2'_r']; exact hP'.2.2 hne'
              dsimp only [IsPathComp, pathUFLinkState]
              simp only [hr'eq, ↓reduceIte]
              refine ⟨he1', he2', P', vs', hP'_still, hw', hhead', hlast', hnd',
                fun y hy => by rw [hS_iff y]; exact hmem' y hy,
                fun h1' => hsz1' (hcs_eq ▸ h1'), fun hgt' => ?_⟩
              rw [hmiss_r' _ he1' he1'_r', hmiss_r' _ he2' he2'_r']
              exact hszgt' (hcs_eq ▸ hgt')
    }
  rcases hlink with ⟨-, hst'⟩ | ⟨-, hst'⟩
  · exact hfinish ru rv (Or.inl ⟨rfl, rfl⟩) hst'
  · exact hfinish rv ru (Or.inr ⟨rfl, rfl⟩) hst'

/-! ### Main edge-addition theorem (`PathUFGraphInv.addEdge`) -/

/-- Coloring a tracked uncolored edge `e₀ = (lu, lv)` with color `colorOfBit α β cBit` (missing
at both endpoints) via `IsPathUFMerge` and setting `edgeBase[i₀] := xorBit cBit (st.par lu) + 1`
preserves `PathUFGraphInv` for `Function.update χ e₀ (some (colorOfBit α β cBit))`. -/
theorem PathUFGraphInv.addEdge {n m : ℕ} {M : PathUFMap n m}
    {G : EdgeGraph (Fin n) (Fin m)} {Δ α β : ℕ} {χ : Fin m → Option ℕ}
    {st st' : PathUFState} {edgeBase : List ℕ} {i₀ cBit r : ℕ}
    (hG : PathUFGraphInv M G Δ α β χ st edgeBase)
    (hi₀ : i₀ < M.K) (hcBit : cBit < 2) (huncol : χ (M.globE i₀ hi₀) = none)
    (hmu : colorOfBit α β cBit ∈ G.miss Δ χ (M.globV (M.edgeLU.getD i₀ 0) (M.edgeLU_lt i₀ hi₀)))
    (hmv : colorOfBit α β cBit ∈ G.miss Δ χ (M.globV (M.edgeLV.getD i₀ 0) (M.edgeLV_lt i₀ hi₀)))
    (hmerge : IsPathUFMerge M.V st (M.edgeLU.getD i₀ 0) (M.edgeLV.getD i₀ 0) cBit r st') :
    PathUFGraphInv M G Δ α β
      (Function.update χ (M.globE i₀ hi₀) (some (colorOfBit α β cBit)))
      st'
      (edgeBase.set i₀ (xorBit cBit (st.par (M.edgeLU.getD i₀ 0)) + 1)) := by
  unfold IsPathUFMerge at hmerge
  by_cases hsame : st.S (M.edgeLU.getD i₀ 0) = st.S (M.edgeLV.getD i₀ 0)
  · simp only [hsame, ↓reduceIte] at hmerge
    rw [hmerge.2]
    exact addEdge_cycle hG hi₀ hcBit huncol hmu hmv hsame
  · simp only [hsame, ↓reduceIte] at hmerge
    exact addEdge_merge hG hi₀ hcBit huncol hmu hmv hsame hmerge

end Sec3

end Vizing
