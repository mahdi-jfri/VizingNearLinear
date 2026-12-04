module

public import Vizing.MSVA.FanAlg

/-!
# Correctness of the multigraph Vizing fan algorithms (Lemmas A.1 and A.2 of [Dhawan24])

This file proves the loop invariant for `vizingFanLoop` and deduces:
* **Lemma A.1 of [Dhawan24]** (`lemma_A_1`) for `firstVizingFan`, together with its simple-graph
  specialization **[Bernshteyn22, Lemma 4.8]** (`lemma_4_8_ber22`).
* **Lemma A.2 of [Dhawan24]** (`lemma_A_2`) for `nextVizingFan` (strengthened to "for all
  `γ ∈ M(φ, x) \ {α}`", matching [BernshteynD23, Lemma 3.10]), together with its simple-graph
  specialization **[Bernshteyn22, Lemma 4.9]** (`lemma_4_9_ber22`).
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Loop invariant and specification for `vizingFanLoop` -/

private structure FanLoopInv [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) (x : V) (base : V → Finset ℕ) (stopColor : Option ℕ)
    (fuel : ℕ) (F : List E) (yk : V) (avail : V → Finset ℕ) : Prop where
  hF : IsFan G x F
  hstart : chainStart F hF.1.nonempty = e
  hyk : yk = fanVEnd G x F hF
  hfuel : F.length + fuel = G.deg x + 1
  hcol : ∀ (i : ℕ) (hi : i + 1 < F.length),
    ∃ c, φ F[i + 1] = some c ∧
      c ∈ G.miss κ φ (G.otherEnd (hF.2 F[i] (List.getElem_mem (by omega)))) ∧
      c ∉ G.miss κ φ x ∧ stopColor ≠ some c
  havail_sub : ∀ z, avail z ⊆ base z
  havail_rem : ∀ (i : ℕ) (hi : i + 1 < F.length) (c : ℕ),
    φ F[i + 1] = some c → c ∉ avail (G.otherEnd (hF.2 F[i] (List.getElem_mem (by omega))))
  havail_card : ∀ z,
    (base z).card ≤ (avail z).card + (F.dropLast.filter (fun f => z ∈ G.ends f)).length

private structure FanLoopPost [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) (x : V) (base : V → Finset ℕ) (stopColor : Option ℕ)
    (out : FanOut E) : Prop where
  hF : IsFan G x out.fan
  hstart : chainStart out.fan hF.1.nonempty = e
  hsh : IsShiftable G κ φ out.fan
  hcol : ∀ (i : ℕ) (hi : i + 1 < out.fan.length),
    ∃ c, φ out.fan[i + 1] = some c ∧
      c ∈ G.miss κ φ (G.otherEnd (hF.2 out.fan[i] (List.getElem_mem (by omega)))) ∧
      c ∉ G.miss κ φ x ∧ stopColor ≠ some c
  hcolor_mem : out.color ∈ base (fanVEnd G x out.fan hF)
  hidx_bounds : 1 ≤ out.idx ∧ out.idx ≤ out.fan.length
  hsteps_le : out.steps ≤ G.deg x
  hcases :
    (out.idx = out.fan.length ∧ out.color ∈ G.miss κ φ x ∧ IsHappyChain G κ φ out.fan) ∨
    (out.idx = out.fan.length ∧ out.color ∉ G.miss κ φ x ∧ stopColor = some out.color) ∨
    (∃ hjlt : out.idx < out.fan.length, out.color ∉ G.miss κ φ x ∧ stopColor ≠ some out.color ∧
      φ (out.fan[out.idx]'hjlt) = some out.color ∧
      out.color ∈ G.miss κ φ (fanVEnd G x (out.fan.take out.idx) (hF.take hidx_bounds.1)) ∧
      fanVEnd G x (out.fan.take out.idx) (hF.take hidx_bounds.1) ≠ fanVEnd G x out.fan hF)

private theorem card_filter_dropLast_lt_mult [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {x : V} {F : List E} (hF : IsFan G x F) :
    (F.dropLast.filter (fun f => fanVEnd G x F hF ∈ G.ends f)).length + 1 ≤
      G.mult x (fanVEnd G x F hF) := by
  let yk := fanVEnd G x F hF
  let L := F.dropLast.filter (fun f => yk ∈ G.ends f)
  have hL_nodup : L.Nodup := (hF.1.nodup.sublist (List.dropLast_sublist F)).filter _
  have hend_not : chainEnd F hF.1.nonempty ∉ L := by
    intro hmem
    have hdl : chainEnd F hF.1.nonempty ∈ F.dropLast := (List.mem_filter.mp hmem).1
    have hsplit := List.dropLast_append_getLast hF.1.nonempty
    have hnd : (F.dropLast ++ [F.getLast hF.1.nonempty]).Nodup := hsplit.symm ▸ hF.1.nodup
    rw [List.nodup_append] at hnd
    exact hnd.2.2 _ hdl _ (List.mem_singleton_self _) rfl
  have hsub : insert (chainEnd F hF.1.nonempty) L.toFinset ⊆
      G.edges.filter (fun f => G.ends f = s(x, yk)) := by
    intro f hf
    rw [Finset.mem_filter]
    rw [Finset.mem_insert, List.mem_toFinset] at hf
    rcases hf with rfl | hmemL
    · exact ⟨hF.1.edges_mem _ (chainEnd_mem _), (G.otherEnd_spec _).symm⟩
    · have hfF : f ∈ F := List.dropLast_subset F (List.mem_filter.mp hmemL).1
      have hyf : yk ∈ G.ends f := of_decide_eq_true (List.mem_filter.mp hmemL).2
      have hxf : x ∈ G.ends f := hF.2 f hfF
      refine ⟨hF.1.edges_mem f hfF, ?_⟩
      have hs := (G.otherEnd_spec hxf).symm
      have hy' : yk ∈ s(x, G.otherEnd hxf) := hs ▸ hyf
      rw [Sym2.mem_iff] at hy'
      rcases hy' with hxe | hye
      · exact (fanVEnd_ne_pivot hF hxe).elim
      · rwa [hye]
  have hcard1 : (insert (chainEnd F hF.1.nonempty) L.toFinset).card = L.length + 1 := by
    rw [Finset.card_insert_of_notMem (by simpa using hend_not), List.toFinset_card_of_nodup hL_nodup]
  rw [← hcard1]
  exact Finset.card_le_card hsub

private theorem vizingFanLoop_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {e : E} (he : e ∈ G.edges)
    (hnone : φ e = none) {x : V} (hx : x ∈ G.ends e)
    {base : V → Finset ℕ} (hbase_sub : ∀ z, base z ⊆ G.miss κ φ z)
    (hbase_card : ∀ z, G.mult x z ≤ (base z).card)
    (stopColor : Option ℕ) :
    ∀ (fuel : ℕ) (F : List E) (yk : V) (avail : V → Finset ℕ) (steps : ℕ),
      FanLoopInv G κ φ e x base stopColor fuel F yk avail →
      steps + fuel = G.deg x →
      FanLoopPost G κ φ e x base stopColor
        (vizingFanLoop G κ φ x stopColor fuel F yk avail steps)
  | 0, F, _, _, _, hinv, _ => by
    exfalso
    have hsub : F.toFinset ⊆ G.incident x := fun f hf =>
      EdgeGraph.mem_incident.mpr ⟨hinv.hF.1.edges_mem f (List.mem_toFinset.mp hf),
        hinv.hF.2 f (List.mem_toFinset.mp hf)⟩
    have hle : F.length ≤ G.deg x := by
      rw [← List.toFinset_card_of_nodup hinv.hF.1.nodup]
      exact Finset.card_le_card hsub
    have := hinv.hfuel
    omega
  | fuel + 1, F, yk, avail, steps, hinv, hsteps => by
    have hshF : IsShiftable G κ φ F :=
      isShiftable_of_fan_miss hφ hinv.hF (by rw [hinv.hstart]; exact hnone) fun i hi => by
        obtain ⟨c, hc1, hc2, _, _⟩ := hinv.hcol i hi
        exact ⟨c, hc1, hc2⟩
    have hne : (avail yk).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := hinv.havail_card yk
      have h2 := card_filter_dropLast_lt_mult hinv.hF
      rw [← hinv.hyk] at h2
      have h3 := hbase_card yk
      omega
    unfold vizingFanLoop
    simp only [hne, ↓reduceDIte]
    have hη_avail : (avail yk).min' hne ∈ avail yk := Finset.min'_mem _ hne
    have hη_base : (avail yk).min' hne ∈ base yk := hinv.havail_sub yk hη_avail
    have hη_miss : (avail yk).min' hne ∈ G.miss κ φ yk := hbase_sub yk hη_base
    have hη_Icc : (avail yk).min' hne ∈ Finset.Icc 1 κ :=
      Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hη_miss).1
    by_cases hηx : (avail yk).min' hne ∈ G.miss κ φ x
    · simp only [hηx, ↓reduceIte]
      have hhappy : IsHappyChain G κ φ F := by
        refine ⟨hshF, hinv.hF.1.edges_mem _ (chainEnd_mem _), shift_chainEnd hinv.hF.1.nodup _, ?_⟩
        refine ⟨x, yk, by rw [hinv.hyk]; exact (G.otherEnd_spec _).symm,
          (avail yk).min' hne, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · rwa [miss_shift_fan_pivot hinv.hF hshF]
        · refine (mem_miss_shift_fan_of_ne hφ hinv.hF hη_Icc).mpr
            ⟨Or.inl hη_miss, fun i hi _ hcol => ?_⟩
          exact (EdgeGraph.mem_miss.mp hηx).2 _ (hinv.hF.1.edges_mem _ (List.getElem_mem hi))
            (hinv.hF.2 _ (List.getElem_mem hi)) hcol
      exact ⟨hinv.hF, hinv.hstart, hshF, hinv.hcol, by rw [← hinv.hyk]; exact hη_base,
        ⟨List.length_pos_iff.mpr hinv.hF.1.nonempty, le_refl _⟩, by dsimp; omega,
        Or.inl ⟨rfl, hηx, hhappy⟩⟩
    · simp only [hηx, ↓reduceIte]
      by_cases hstop : stopColor = some ((avail yk).min' hne)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hstop h)]
        exact ⟨hinv.hF, hinv.hstart, hshF, hinv.hcol, by rw [← hinv.hyk]; exact hη_base,
          ⟨List.length_pos_iff.mpr hinv.hF.1.nonempty, le_refl _⟩, by dsimp; omega,
          Or.inr (Or.inl ⟨rfl, hηx, hstop⟩)⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hstop)]
        obtain ⟨eNext, hnbr, heNext, hxNext, hcolNext⟩ :=
          nbrEdge_eq_some_of_not_miss hη_Icc hηx
        rw [hnbr]
        dsimp only
        by_cases hmem : eNext ∈ F
        · simp only [hmem, ↓reduceIte]
          let η := (avail yk).min' hne
          let j := F.idxOf eNext
          have hjlt : j < F.length := List.idxOf_lt_length_of_mem hmem
          have hFj : F[j] = eNext := List.getElem_idxOf hjlt
          have hj1 : 1 ≤ j := by
            by_contra h0
            have hj0 : j = 0 := by omega
            have he0 : F[j] = e := by
              rw [← hinv.hstart, chainStart_eq_getElem_zero]; simp [hj0]
            rw [hFj] at he0
            rw [he0, hnone] at hcolNext; simp at hcolNext
          have hFj_col : φ F[j] = some η := hFj ▸ hcolNext
          obtain ⟨c', hc', hcmiss, _, _⟩ := hinv.hcol (j - 1) (by omega)
          have hidx1 : j - 1 + 1 = j := by omega
          simp only [hidx1] at hc'
          have hcc : c' = η := Option.some.inj (hc'.symm.trans hFj_col)
          subst hcc
          have hFj_end : chainEnd (F.take j) (hinv.hF.take hj1).1.nonempty = F[j - 1]'(by omega) := by
            rw [chainEnd_eq_getElem_last]
            have hlen : (F.take j).length = j := by rw [List.length_take]; omega
            simp only [hlen, List.getElem_take]
          have hyj_eq : fanVEnd G x (F.take j) (hinv.hF.take hj1) =
              G.otherEnd (hinv.hF.2 (F[j - 1]'(by omega)) (List.getElem_mem (by omega))) := by
            have hs : G.ends (F[j - 1]'(by omega)) = s(x, fanVEnd G x (F.take j) (hinv.hF.take hj1)) := by
              rw [← hFj_end]; exact (G.otherEnd_spec _).symm
            exact (G.otherEnd_eq_of_ends_eq _ hs).symm
          have hne_ends : fanVEnd G x (F.take j) (hinv.hF.take hj1) ≠ fanVEnd G x F hinv.hF := by
            intro heq
            have hrem := hinv.havail_rem (j - 1) (by omega) η (by simpa only [hidx1] using hFj_col)
            rw [← hyj_eq, heq, ← hinv.hyk] at hrem
            exact hrem hη_avail
          exact ⟨hinv.hF, hinv.hstart, hshF, hinv.hcol, by rw [← hinv.hyk]; exact hη_base,
            ⟨hj1, le_of_lt hjlt⟩, by dsimp; omega,
            Or.inr (Or.inr ⟨hjlt, hηx, hstop, hFj_col, hyj_eq ▸ hcmiss, hne_ends⟩)⟩
        · simp only [hmem, hxNext, ↓reduceIte, ↓reduceDIte]
          let η := (avail yk).min' hne
          have hF_next : IsFan G x (F ++ [eNext]) := by
            refine ⟨⟨by simp, List.nodup_append.mpr ⟨hinv.hF.1.nodup, List.nodup_singleton eNext,
              fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hmem ha⟩,
              fun f hf => by
                rw [List.mem_append, List.mem_singleton] at hf
                rcases hf with hf | rfl
                · exact hinv.hF.1.edges_mem f hf
                · exact heNext,
              fun i hi => ?_⟩,
              fun f hf => by
                rw [List.mem_append, List.mem_singleton] at hf
                rcases hf with hf | rfl
                · exact hinv.hF.2 f hf
                · exact hxNext⟩
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hlt : i + 1 < F.length
            · simp only [List.getElem_append_left (by omega : i < F.length),
                List.getElem_append_left hlt]
              exact hinv.hF.1.adj i hlt
            · have hi_last : i = F.length - 1 := by omega
              have hleft : (F ++ [eNext])[i]'(by simp; omega) = chainEnd F hinv.hF.1.nonempty := by
                rw [List.getElem_append_left (by omega), chainEnd_eq_getElem_last]; congr 1
              have hright : (F ++ [eNext])[i + 1]'(by simp; omega) = eNext := by
                have hi1 : i + 1 = F.length := by omega
                simp [hi1]
              rw [hleft, hright, shareOneEnd_iff_exists_and_ends_ne (hinv.hF.1.edges_mem _ (chainEnd_mem _))]
              refine ⟨⟨x, hinv.hF.2 _ (chainEnd_mem _), hxNext⟩, ?_⟩
              intro heq
              have hy_in : yk ∈ G.ends eNext := by
                rw [← heq]
                exact Eq.mpr (congrArg (· ∈ G.ends (chainEnd F hinv.hF.1.nonempty)) hinv.hyk)
                  (G.otherEnd_mem _)
              exact (EdgeGraph.mem_miss.mp hη_miss).2 eNext heNext hy_in hcolNext
          have hinv_next : FanLoopInv G κ φ e x base stopColor fuel (F ++ [eNext])
              (G.otherEnd hxNext) (Function.update avail yk ((avail yk).erase η)) := by
            refine ⟨hF_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · cases F with
              | nil => exact absurd rfl hinv.hF.1.nonempty
              | cons a t => simpa [chainStart] using hinv.hstart
            · have hgl : chainEnd (F ++ [eNext]) hF_next.1.nonempty = eNext := by
                simp [chainEnd]
              have hs : G.ends eNext = s(x, fanVEnd G x (F ++ [eNext]) hF_next) :=
                (congrArg G.ends hgl.symm).trans
                  (G.otherEnd_spec (hF_next.2 _ (chainEnd_mem hF_next.1.nonempty))).symm
              exact G.otherEnd_eq_of_ends_eq hxNext hs
            · simp only [List.length_append, List.length_singleton]; have := hinv.hfuel; omega
            · intro i hi
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < F.length
              · have h1 : (F ++ [eNext])[i]'(by simp; omega) = F[i]'(by omega) :=
                  List.getElem_append_left (by omega)
                have h2 : (F ++ [eNext])[i + 1]'(by simp; omega) = F[i + 1]'hlt :=
                  List.getElem_append_left hlt
                obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hinv.hcol i hlt
                refine ⟨c, by rwa [h2], ?_, hc3, hc4⟩
                have hs : G.ends (F ++ [eNext])[i] =
                    s(x, G.otherEnd (hinv.hF.2 F[i] (List.getElem_mem (by omega)))) := by
                  rw [h1]; exact (G.otherEnd_spec _).symm
                rwa [G.otherEnd_eq_of_ends_eq _ hs]
              · have hi_last : i = F.length - 1 := by omega
                have h1 : (F ++ [eNext])[i]'(by simp; omega) = chainEnd F hinv.hF.1.nonempty := by
                  rw [List.getElem_append_left (by omega), chainEnd_eq_getElem_last]; congr 1
                have h2 : (F ++ [eNext])[i + 1]'(by simp; omega) = eNext := by
                  have : i + 1 = F.length := by omega
                  simp [this]
                refine ⟨η, by rw [h2]; exact hcolNext, ?_, hηx, hstop⟩
                have hs : G.ends (F ++ [eNext])[i] = s(x, yk) := by
                  rw [h1]
                  exact ((G.otherEnd_spec (hinv.hF.2 _ (chainEnd_mem hinv.hF.1.nonempty))).symm).trans
                    (congrArg (s(x, ·)) hinv.hyk.symm)
                rwa [G.otherEnd_eq_of_ends_eq _ hs]
            · intro z
              by_cases hzy : z = yk
              · subst hzy
                simp only [Function.update_self]
                exact Finset.Subset.trans (Finset.erase_subset _ _) (hinv.havail_sub z)
              · simp only [Function.update_of_ne hzy]
                exact hinv.havail_sub z
            · intro i hi c hc
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < F.length
              · have h1 : (F ++ [eNext])[i]'(by simp; omega) = F[i]'(by omega) :=
                  List.getElem_append_left (by omega)
                have h2 : (F ++ [eNext])[i + 1]'(by simp; omega) = F[i + 1]'hlt :=
                  List.getElem_append_left hlt
                have hs : G.ends (F ++ [eNext])[i] =
                    s(x, G.otherEnd (hinv.hF.2 F[i] (List.getElem_mem (by omega)))) := by
                  rw [h1]; exact (G.otherEnd_spec _).symm
                rw [G.otherEnd_eq_of_ends_eq _ hs]
                have hrem := hinv.havail_rem i hlt c (h2 ▸ hc)
                let yi := G.otherEnd (hinv.hF.2 F[i] (List.getElem_mem (by omega)))
                change c ∉ Function.update avail yk ((avail yk).erase η) yi
                by_cases hyi : yi = yk
                · rw [hyi, Function.update_self]
                  intro h
                  have h' : c ∈ avail yk := Finset.mem_of_mem_erase h
                  rw [← hyi] at h'
                  exact hrem h'
                · rw [Function.update_of_ne hyi]; exact hrem
              · have hi_last : i = F.length - 1 := by omega
                have h1 : (F ++ [eNext])[i]'(by simp; omega) = chainEnd F hinv.hF.1.nonempty := by
                  rw [List.getElem_append_left (by omega), chainEnd_eq_getElem_last]; congr 1
                have h2 : (F ++ [eNext])[i + 1]'(by simp; omega) = eNext := by
                  have : i + 1 = F.length := by omega
                  simp [this]
                rw [h2, hcolNext] at hc
                have hcη : c = η := (Option.some.inj hc).symm
                subst hcη
                have hs : G.ends (F ++ [eNext])[i] = s(x, yk) := by
                  rw [h1]
                  exact ((G.otherEnd_spec (hinv.hF.2 _ (chainEnd_mem hinv.hF.1.nonempty))).symm).trans
                    (congrArg (s(x, ·)) hinv.hyk.symm)
                rw [G.otherEnd_eq_of_ends_eq _ hs, Function.update_self]
                exact Finset.notMem_erase _ _
            · intro z
              have hdl : (F ++ [eNext]).dropLast = F := by
                simp [List.dropLast_append_of_ne_nil]
              rw [hdl]
              have hsplit : F = F.dropLast ++ [chainEnd F hinv.hF.1.nonempty] :=
                (List.dropLast_append_getLast hinv.hF.1.nonempty).symm
              have hfilt : (F.filter (fun f => z ∈ G.ends f)).length =
                  (F.dropLast.filter (fun f => z ∈ G.ends f)).length +
                  if z ∈ G.ends (chainEnd F hinv.hF.1.nonempty) then 1 else 0 := by
                conv_lhs => rw [hsplit]
                rw [List.filter_append, List.length_append]
                by_cases hz : z ∈ G.ends (chainEnd F hinv.hF.1.nonempty)
                · simp only [List.filter_cons, List.filter_nil, hz, decide_true, ↓reduceIte,
                    List.length_singleton]
                · simp only [List.filter_cons, List.filter_nil, hz, decide_false, Bool.false_eq_true,
                    ↓reduceIte, List.length_nil]
              rw [hfilt]
              by_cases hzy : z = yk
              · rw [hzy, Function.update_self]
                have hmem_yk : yk ∈ G.ends (chainEnd F hinv.hF.1.nonempty) :=
                  Eq.mpr (congrArg (· ∈ G.ends (chainEnd F hinv.hF.1.nonempty)) hinv.hyk)
                    (G.otherEnd_mem _)
                simp only [hmem_yk, ↓reduceIte]
                have hcard_er : ((avail yk).erase η).card + 1 = (avail yk).card :=
                  Finset.card_erase_add_one hη_avail
                have := hinv.havail_card yk
                omega
              · simp only [Function.update_of_ne hzy]
                have := hinv.havail_card z
                omega
          exact vizingFanLoop_spec hφ he hnone hx hbase_sub hbase_card stopColor
            fuel (F ++ [eNext]) (G.otherEnd hxNext) _ (steps + 1) hinv_next (by omega)

/-! ### Lemma A.1 and Lemma A.2 of [Dhawan24] (and [Bernshteyn22, Lemmas 4.8 and 4.9]) -/

/-- **Lemma A.1 of [Dhawan24]** (`vizing.tex:69-120`):
given a proper partial `κ`-edge coloring `φ` (with `G.deg z + μ ≤ κ` and `G.mult u v ≤ μ` for all
`u, v, z`), an uncolored edge `e ∈ G.edges`, and pivot `x ∈ G.ends e`, let `(F, β, j, steps)` be
the output of `firstVizingFan`. Then:
* `F` is a `φ`-shiftable fan with `Start(F) = e`, `Pivot(F) = x`, all edges of `F.tail` colored,
  `1 ≤ j ≤ F.length`, `steps ≤ G.deg x`, `β ∈ M(φ, vEnd(F))`;
* either `j = F.length`, `β ∈ M(φ, x)`, and `F` is `φ`-happy;
* or `1 ≤ j < F.length`, `β ∉ M(φ, x)`, and for `F' = F|j` and every `α ∈ M(φ, x)`:
  both `F` and `F'` are `(φ, αβ)`-hopeful, `β ∈ M(Shift(φ, F), vEnd(F))` and
  `β ∈ M(Shift(φ, F'), vEnd(F'))`, and either `F` or `F'` is `(φ, αβ)`-successful. -/
theorem lemma_A_1 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none) {x : V} (hx : x ∈ G.ends e) :
    let out := firstVizingFan G κ φ e hx
    ∃ (hF : IsFan G x out.fan) (hj1 : 1 ≤ out.idx),
      chainStart out.fan hF.1.nonempty = e ∧
      IsShiftable G κ φ out.fan ∧
      (∀ e' ∈ out.fan.tail, φ e' ≠ none) ∧
      out.idx ≤ out.fan.length ∧
      out.steps ≤ G.deg x ∧
      out.color ∈ G.miss κ φ (fanVEnd G x out.fan hF) ∧
      ((out.idx = out.fan.length ∧ out.color ∈ G.miss κ φ x ∧ IsHappyChain G κ φ out.fan) ∨
       (out.idx < out.fan.length ∧ out.color ∉ G.miss κ φ x ∧
        ∀ α ∈ G.miss κ φ x,
          IsHopefulFan G κ φ α out.color x out.fan ∧
          IsHopefulFan G κ φ α out.color x (out.fan.take out.idx) ∧
          out.color ∈ G.miss κ (shift φ out.fan) (fanVEnd G x out.fan hF) ∧
          out.color ∈ G.miss κ (shift φ (out.fan.take out.idx))
            (fanVEnd G x (out.fan.take out.idx) (hF.take hj1)) ∧
          (IsSuccessfulFan G κ φ α out.color x out.fan ∨
           IsSuccessfulFan G κ φ α out.color x (out.fan.take out.idx)))) := by
  have hbase_card : ∀ z, G.mult x z ≤ (G.miss κ φ z).card := fun z => by
    have h1 := G.card_miss_add_deg hφ z
    have h2 := hκ z
    have h3 := hμ x z
    omega
  have hinit : FanLoopInv G κ φ e x (fun z => G.miss κ φ z) none (G.deg x) [e] (G.otherEnd hx)
      (fun z => G.miss κ φ z) := by
    refine ⟨⟨IsChain.singleton he, fun f hf => by simp at hf; exact hf ▸ hx⟩, rfl, rfl,
      by simp [Nat.add_comm], fun i hi => by simp at hi, fun _ => Finset.Subset.refl _,
      fun i hi => by simp at hi, fun z => by simp⟩
  have hpost : FanLoopPost G κ φ e x (fun z => G.miss κ φ z) none (firstVizingFan G κ φ e hx) :=
    vizingFanLoop_spec hφ he hnone hx (fun _ => Finset.Subset.refl _) hbase_card none
      (G.deg x) [e] (G.otherEnd hx) (fun z => G.miss κ φ z) 0 hinit (by omega)
  refine ⟨hpost.hF, hpost.hidx_bounds.1, hpost.hstart, hpost.hsh, ?_, hpost.hidx_bounds.2,
    hpost.hsteps_le, hpost.hcolor_mem, ?_⟩
  · intro e' he'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
    have hi1 : i + 1 < (firstVizingFan G κ φ e hx).fan.length := by
      simp only [List.length_tail] at hi; omega
    have hget : (firstVizingFan G κ φ e hx).fan.tail[i] = (firstVizingFan G κ φ e hx).fan[i + 1] :=
      List.getElem_tail hi
    rw [hget]
    obtain ⟨c, hc, _, _, _⟩ := hpost.hcol i hi1
    rw [hc]; exact Option.some_ne_none c
  · rcases hpost.hcases with h1 | ⟨_, _, h2⟩ | ⟨hjlt, hβx, _, hcol_j, hβ_end', hne_ends⟩
    · exact Or.inl h1
    · simp at h2
    · right
      refine ⟨hjlt, hβx, fun α hαx => ?_⟩
      have hsh' := isShiftable_take_of_fan_miss hφ hpost.hF (by rw [hpost.hstart]; exact hnone)
        (fun i hi => by obtain ⟨c, hc1, hc2, _, _⟩ := hpost.hcol i hi; exact ⟨c, hc1, hc2⟩)
        hpost.hidx_bounds.1 hpost.hidx_bounds.2
      exact fan_or_prefix_successful hφ hpost.hF hpost.hsh hpost.hidx_bounds.1 hjlt hsh'
        hαx hβx hcol_j hpost.hcolor_mem hβ_end' hne_ends

/-- **[Bernshteyn22, Lemma 4.8] / [BernshteynD23, Lemma 3.9]**:
simple-graph (`μ = 1`, `κ = Δ + 1`) specialization of `lemma_A_1`. -/
theorem lemma_4_8_ber22 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + 1 ≤ κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none) {x : V} (hx : x ∈ G.ends e) :
    let out := firstVizingFan G κ φ e hx
    ∃ hF : IsFan G x out.fan,
      chainStart out.fan hF.1.nonempty = e ∧
      IsShiftable G κ φ out.fan ∧
      ((out.idx = out.fan.length ∧ out.color ∈ G.miss κ φ x ∧ IsHappyChain G κ φ out.fan) ∨
       (out.idx < out.fan.length ∧ out.color ∉ G.miss κ φ x ∧
        ∀ α ∈ G.miss κ φ x,
          IsSuccessfulFan G κ φ α out.color x out.fan ∨
          IsSuccessfulFan G κ φ α out.color x (out.fan.take out.idx))) := by
  have hμ : ∀ u v, G.mult u v ≤ 1 := fun u v =>
    Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => by
      rw [Finset.mem_filter] at h1 h2
      exact hsimp e₁ h1.1 e₂ h2.1 (h1.2.trans h2.2.symm)
  obtain ⟨hF, _, hstart, hsh, _, _, _, _, hcases⟩ := lemma_A_1 hφ hκ hμ he hnone hx
  refine ⟨hF, hstart, hsh, ?_⟩
  rcases hcases with h1 | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2, fun α hα => (h3 α hα).2.2.2.2⟩

/-- **Lemma A.2 of [Dhawan24]** (`vizing.tex:187-210`) / **Lemma 3.10 of [BernshteynD23]**:
given a proper partial `κ`-edge coloring `φ` (with `G.deg z + μ ≤ κ` and `G.mult u v ≤ μ`), an
uncolored edge `e ∈ G.edges`, pivot `x ∈ G.ends e`, `y = otherEnd(e, x)`, `β ∈ M(φ, y)`, and
`α ∈ M(φ, x)`, let `(F, δ, j, steps)` be the output of `nextVizingFan`. Then:
* `F` is a `φ`-shiftable fan with `Start(F) = e`, `Pivot(F) = x`, all edges of `F.tail` colored,
  **no edge of `F` colored `α` or `β`**, `1 ≤ j ≤ F.length`, `steps ≤ G.deg x`, `δ ∈ M(φ, vEnd(F))`;
* if `vEnd(F) = y` (`vStart(F)`), then `δ ≠ β` (key multigraph property for `Chain1` in Lemma 5.7);
* and one of the following three cases holds:
  1. `j = F.length`, `δ ∈ M(φ, x)`, and `F` is `φ`-happy;
  2. `j = F.length`, `δ = β`, `δ ∉ M(φ, x)`, `F` is `(φ, αβ)`-hopeful, and `β ∈ M(Shift(φ, F), vEnd(F))`;
  3. `1 ≤ j < F.length`, `δ ≠ β`, `δ ∉ M(φ, x)`, and for **all** `γ ∈ M(φ, x) \ {α}`:
     both `F` and `F|j` are `(φ, γδ)`-hopeful, `δ ∈ M(Shift(φ, F), vEnd(F))`,
     `δ ∈ M(Shift(φ, F|j), vEnd(F|j))`, and either `F` or `F|j` is `(φ, γδ)`-successful.

Lemma A.2 (`vizing.tex:193`) says "for *some* `γ ∈ M(φ, x) \ {α}`", while `NextChain` takes
`γ = min(M(φ, x) \ {α})`. Its proof ("follows identically" to Lemma A.1) gives "for all
`γ ∈ M(φ, x) \ {α}`", as [BernshteynD23, Lemma 3.10] states it; we state that form. See
`corrections/cited.md`, "[Dhawan24], Lemma A.2". -/
theorem lemma_A_2 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none) {x : V} (hx : x ∈ G.ends e)
    {α β : ℕ} (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx)) :
    let out := nextVizingFan G κ φ e hx β
    ∃ (hF : IsFan G x out.fan) (hj1 : 1 ≤ out.idx),
      chainStart out.fan hF.1.nonempty = e ∧
      IsShiftable G κ φ out.fan ∧
      (∀ e' ∈ out.fan.tail, φ e' ≠ none) ∧
      (∀ e' ∈ out.fan, φ e' ≠ some α ∧ φ e' ≠ some β) ∧
      out.idx ≤ out.fan.length ∧
      out.steps ≤ G.deg x ∧
      out.color ∈ G.miss κ φ (fanVEnd G x out.fan hF) ∧
      (fanVEnd G x out.fan hF = G.otherEnd hx → out.color ≠ β) ∧
      ((out.idx = out.fan.length ∧ out.color ∈ G.miss κ φ x ∧ IsHappyChain G κ φ out.fan) ∨
       (out.idx = out.fan.length ∧ out.color = β ∧ out.color ∉ G.miss κ φ x ∧
        IsHopefulFan G κ φ α β x out.fan ∧
        β ∈ G.miss κ (shift φ out.fan) (fanVEnd G x out.fan hF)) ∨
       (out.idx < out.fan.length ∧ out.color ≠ β ∧ out.color ∉ G.miss κ φ x ∧
        ∀ γ ∈ (G.miss κ φ x).erase α,
          IsHopefulFan G κ φ γ out.color x out.fan ∧
          IsHopefulFan G κ φ γ out.color x (out.fan.take out.idx) ∧
          out.color ∈ G.miss κ (shift φ out.fan) (fanVEnd G x out.fan hF) ∧
          out.color ∈ G.miss κ (shift φ (out.fan.take out.idx))
            (fanVEnd G x (out.fan.take out.idx) (hF.take hj1)) ∧
          (IsSuccessfulFan G κ φ γ out.color x out.fan ∨
           IsSuccessfulFan G κ φ γ out.color x (out.fan.take out.idx)))) := by
  let y := G.otherEnd hx
  let base := Function.update (fun z => G.miss κ φ z) y ((G.miss κ φ y).erase β)
  have hbase_sub : ∀ z, base z ⊆ G.miss κ φ z := fun z => by
    by_cases hzy : z = y
    · subst hzy; simp [base, Finset.erase_subset]
    · simp [base, hzy]
  have hbase_card : ∀ z, G.mult x z ≤ (base z).card := fun z => by
    have h1 := G.card_miss_add_deg hφ z
    have h2 := hκ z
    have h3 := hμ x z
    by_cases hzy : z = y
    · rw [hzy]
      have hunc_pos : 1 ≤ (G.uncoloredIncident φ y).card :=
        Finset.card_pos.mpr ⟨e, EdgeGraph.mem_uncoloredIncident.mpr ⟨he, G.otherEnd_mem hx, hnone⟩⟩
      simp only [base, Function.update_self]
      have her : ((G.miss κ φ y).erase β).card + 1 = (G.miss κ φ y).card :=
        Finset.card_erase_add_one hβy
      rw [hzy] at h1 h2 h3
      omega
    · simp only [base, Function.update_of_ne hzy]; omega
  have hinit : FanLoopInv G κ φ e x base (some β) (G.deg x) [e] y base := by
    refine ⟨⟨IsChain.singleton he, fun f hf => by simp at hf; exact hf ▸ hx⟩, rfl, rfl,
      by simp [Nat.add_comm], fun i hi => by simp at hi, fun _ => Finset.Subset.refl _,
      fun i hi => by simp at hi, fun z => by simp⟩
  have hpost : FanLoopPost G κ φ e x base (some β) (nextVizingFan G κ φ e hx β) :=
    vizingFanLoop_spec hφ he hnone hx hbase_sub hbase_card (some β)
      (G.deg x) [e] y base 0 hinit (by omega)
  have hno_αβ : ∀ e' ∈ (nextVizingFan G κ φ e hx β).fan, φ e' ≠ some α ∧ φ e' ≠ some β := by
    intro e' he'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
    cases i with
    | zero =>
      have h0 : (nextVizingFan G κ φ e hx β).fan[0] = e := by
        rw [← chainStart_eq_getElem_zero hpost.hF.1.nonempty, hpost.hstart]
      rw [h0, hnone]; simp
    | succ j =>
      obtain ⟨c, hc, _, hcx, hcβ⟩ := hpost.hcol j hi
      refine ⟨?_, ?_⟩
      · intro h; rw [hc] at h; exact hcx ((Option.some.inj h) ▸ hαx)
      · intro h; rw [hc] at h; exact hcβ (congrArg some (Option.some.inj h).symm)
  have hend_ne_β : fanVEnd G x (nextVizingFan G κ φ e hx β).fan hpost.hF = y →
      (nextVizingFan G κ φ e hx β).color ≠ β := by
    intro heq
    have hm := hpost.hcolor_mem
    rw [heq] at hm
    simp only [base, Function.update_self, Finset.mem_erase] at hm
    exact hm.1
  refine ⟨hpost.hF, hpost.hidx_bounds.1, hpost.hstart, hpost.hsh, ?_, hno_αβ, hpost.hidx_bounds.2,
    hpost.hsteps_le, hbase_sub _ hpost.hcolor_mem, hend_ne_β, ?_⟩
  · intro e' he'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
    have hi1 : i + 1 < (nextVizingFan G κ φ e hx β).fan.length := by
      simp only [List.length_tail] at hi; omega
    have hget : (nextVizingFan G κ φ e hx β).fan.tail[i] = (nextVizingFan G κ φ e hx β).fan[i + 1] :=
      List.getElem_tail hi
    rw [hget]
    obtain ⟨c, hc, _, _, _⟩ := hpost.hcol i hi1
    rw [hc]; exact Option.some_ne_none c
  · rcases hpost.hcases with h1 | ⟨hj_eq, hδx, hδ_eq⟩ | ⟨hjlt, hδx, hδne, hcol_j, hδ_end', hne_ends⟩
    · exact Or.inl h1
    · right; left
      have hδβ : (nextVizingFan G κ φ e hx β).color = β := (Option.some.inj hδ_eq).symm
      have hαIcc : α ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαx).1
      have hβIcc : β ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβy).1
      have hne_ab : α ≠ β := fun h => hδx (by rw [hδβ, ← h]; exact hαx)
      have hβ_end : β ∈ G.miss κ φ (fanVEnd G x (nextVizingFan G κ φ e hx β).fan hpost.hF) :=
        Eq.mp (congrArg (· ∈ G.miss κ φ _) hδβ) (hbase_sub _ hpost.hcolor_mem)
      have hhop : IsHopefulFan G κ φ α β x (nextVizingFan G κ φ e hx β).fan :=
        ⟨hpost.hF, hpost.hsh, hαIcc, hβIcc,
          (bicolorDeg_lt_two_iff hφ hαIcc hβIcc hne_ab x).mpr (Or.inl hαx),
          (bicolorDeg_lt_two_iff hφ hαIcc hβIcc hne_ab _).mpr (Or.inr hβ_end)⟩
      have hβ_shift : β ∈ G.miss κ (shift φ (nextVizingFan G κ φ e hx β).fan)
          (fanVEnd G x (nextVizingFan G κ φ e hx β).fan hpost.hF) :=
        (mem_miss_shift_fan_of_ne hφ hpost.hF hβIcc).mpr
          ⟨Or.inl hβ_end, fun i hi _ => (hno_αβ _ (List.getElem_mem hi)).2⟩
      exact ⟨hj_eq, hδβ, hδx, hhop, hβ_shift⟩
    · right; right
      have hδ_ne_β : (nextVizingFan G κ φ e hx β).color ≠ β := fun h => hδne (congrArg some h.symm)
      refine ⟨hjlt, hδ_ne_β, hδx, fun γ hγ => ?_⟩
      have hγx : γ ∈ G.miss κ φ x := Finset.mem_of_mem_erase hγ
      have hsh' := isShiftable_take_of_fan_miss hφ hpost.hF (by rw [hpost.hstart]; exact hnone)
        (fun i hi => by obtain ⟨c, hc1, hc2, _, _⟩ := hpost.hcol i hi; exact ⟨c, hc1, hc2⟩)
        hpost.hidx_bounds.1 hpost.hidx_bounds.2
      exact fan_or_prefix_successful hφ hpost.hF hpost.hsh hpost.hidx_bounds.1 hjlt hsh'
        hγx hδx hcol_j (hbase_sub _ hpost.hcolor_mem) hδ_end' hne_ends

/-- **[Bernshteyn22, Lemma 4.9] / [BernshteynD23, Lemma 3.10]**:
simple-graph (`μ = 1`, `κ = Δ + 1`) specialization of `lemma_A_2`. -/
theorem lemma_4_9_ber22 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + 1 ≤ κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none) {x : V} (hx : x ∈ G.ends e)
    {α β : ℕ} (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx)) :
    let out := nextVizingFan G κ φ e hx β
    ∃ hF : IsFan G x out.fan,
      chainStart out.fan hF.1.nonempty = e ∧
      (∀ e' ∈ out.fan, φ e' ≠ some α ∧ φ e' ≠ some β) ∧
      ((out.idx = out.fan.length ∧ out.color ∈ G.miss κ φ x ∧ IsHappyChain G κ φ out.fan) ∨
       (out.idx = out.fan.length ∧ out.color = β ∧ out.color ∉ G.miss κ φ x ∧
        IsHopefulFan G κ φ α β x out.fan) ∨
       (out.idx < out.fan.length ∧ out.color ≠ β ∧ out.color ∉ G.miss κ φ x ∧
        ∀ γ ∈ (G.miss κ φ x).erase α,
          IsSuccessfulFan G κ φ γ out.color x out.fan ∨
          IsSuccessfulFan G κ φ γ out.color x (out.fan.take out.idx))) := by
  have hμ : ∀ u v, G.mult u v ≤ 1 := fun u v =>
    Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => by
      rw [Finset.mem_filter] at h1 h2
      exact hsimp e₁ h1.1 e₂ h2.1 (h1.2.trans h2.2.symm)
  obtain ⟨hF, _, hstart, _, _, hno, _, _, _, _, hcases⟩ := lemma_A_2 hφ hκ hμ he hnone hx hαx hβy
  refine ⟨hF, hstart, hno, ?_⟩
  rcases hcases with h1 | ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h3, fun γ hγ => (h4 γ hγ).2.2.2.2⟩)

end Vizing.MSVA
