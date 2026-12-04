module

public import Vizing.Sec3Prog.BipColorBaseUpdate

/-!
# Base bipartite coloring: linear-time initialization and teardown

Implements and verifies `O(m + Δ + 1)` initialization from `Assn.free` and teardown back to
`Assn.free` for `bipBase` (`Vizing/Sec3Prog/BipColorDef.lean`), never scanning `0 .. n - 1` or
`n * Δ`:

* `bipBaseInitHeader`: writes the 12-word header from `Assn.free h 12` in `O(1)`.
* `bipBaseTouchVert`: helper that touches and fills `u` in `vsets` iff `deg[u] > 0`, resetting
  `deg[u] := 0`.
* `bipBaseInit`: initializes `bipBase h cfg G (fun _ => none)` from `Assn.free` scratch plus a
  reusable zeroed `deg[0..n-1]` array (returning `Assn.free degBase n`) in `O(m + Δ + 1)` steps.
* `bipBaseClear`: uncolors all edges, clears `colorCount`, `vsets`, and header, returning all 11
  owned regions completely zeroed (`Assn.free`) in `O(m + Δ + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Helper lemmas for empty coloring and degree counting -/

/-- The prefix-restricted coloring that uncolors edges `< k` and preserves edges `≥ k`. -/
def clearPrefixColoring {m : ℕ} (χ : Fin m → Option ℕ) (k : ℕ) (e : Fin m) : Option ℕ :=
  if e.1 < k then none else χ e

theorem clearPrefixColoring_zero {m : ℕ} (χ : Fin m → Option ℕ) :
    clearPrefixColoring χ 0 = χ := by
  funext e; simp [clearPrefixColoring]

theorem clearPrefixColoring_full {m : ℕ} (χ : Fin m → Option ℕ) :
    clearPrefixColoring χ m = fun _ => none := by
  funext e; simp [clearPrefixColoring, e.2]

theorem clearPrefixColoring_succ {m : ℕ} (χ : Fin m → Option ℕ) {k : ℕ} (hk : k < m) :
    Function.update (clearPrefixColoring χ k) ⟨k, hk⟩ none = clearPrefixColoring χ (k + 1) := by
  funext e
  by_cases he : e = ⟨k, hk⟩
  · subst he; simp [clearPrefixColoring]
  · have hne : e.1 ≠ k := fun h => he (Fin.ext h)
    rw [Function.update_of_ne he]
    unfold clearPrefixColoring
    by_cases hlt : e.1 < k
    · simp [hlt, show e.1 < k + 1 by omega]
    · simp [hlt, show ¬ (e.1 < k + 1) by omega]

/-- Under `BipBaseInv` for the empty coloring `fun _ => none`, all 5 mutable arrays (`basePhi`,
`baseInc`, `ccHead`, `ccPrev`, `ccNext`) are all zeros. -/
theorem BipBaseInv.arrays_zero_of_empty {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {uArr vArr basePhi baseInc ccHead ccPrev ccNext : List ℕ} {ccL : ℕ → List ℕ}
    (hI : BipBaseInv cfg G (fun _ => none) uArr vArr basePhi baseInc ccHead ccPrev ccNext ccL) :
    basePhi = List.replicate cfg.m 0 ∧
    baseInc = List.replicate (cfg.n * cfg.Δ) 0 ∧
    ccHead = List.replicate (cfg.Δ + 1) 0 ∧
    ccPrev = List.replicate cfg.m 0 ∧
    ccNext = List.replicate cfg.m 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine List.eq_replicate_iff.mpr ⟨hI.phi_len, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ _ hi]
    exact hI.phi_eq ⟨i, by rw [← hI.phi_len]; exact hi⟩
  · refine List.eq_replicate_iff.mpr ⟨hI.inc_len, fun a ha => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
    have hidx' : idx < cfg.n * cfg.Δ := by rwa [← hI.inc_len]
    have hΔpos : 0 < cfg.Δ := hI.delta_pos
    set u := idx / cfg.Δ
    set r := idx % cfg.Δ
    have hu : u < cfg.n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : r < cfg.Δ := Nat.mod_lt idx hΔpos
    have hidx_eq : idx = u * cfg.Δ + r := by
      have := Nat.div_add_mod idx cfg.Δ; rw [Nat.mul_comm] at this; exact this.symm
    have hspec := hI.inc_spec ⟨u, hu⟩ (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel, ← hidx_eq, List.getD_eq_getElem _ _ hidx] at hspec
    by_contra hne
    obtain ⟨_, _, hc⟩ := hspec.2 (baseInc[idx]'hidx - 1) (by omega)
    simp at hc
  · refine List.eq_replicate_iff.mpr ⟨hI.dll.head_len, fun a ha => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ _ hc]
    by_cases hc0 : c = 0
    · subst hc0; exact hI.dll.head_zero
    · have hcIcc : c ∈ Finset.Icc 1 cfg.Δ := Finset.mem_Icc.mpr ⟨by omega, by have := hI.dll.head_len; omega⟩
      have hnil : ccL c = [] := by
        cases hL : ccL c with
        | nil => rfl
        | cons e _ =>
          have he := hI.dll.lt_m c hcIcc e (by rw [hL]; exact List.mem_cons_self ..)
          have hcol := (hI.dll.mem_iff c hcIcc ⟨e, he⟩).mp (by rw [hL]; exact List.mem_cons_self ..)
          simp at hcol
      rw [hI.dll.head_eq c hcIcc, hnil]
  · refine List.eq_replicate_iff.mpr ⟨hI.dll.prev_len, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ _ hi]
    exact (hI.dll.uncol_zero ⟨i, by rw [← hI.dll.prev_len]; exact hi⟩ rfl).1
  · refine List.eq_replicate_iff.mpr ⟨hI.dll.next_len, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ _ hi]
    exact (hI.dll.uncol_zero ⟨i, by rw [← hI.dll.next_len]; exact hi⟩ rfl).2

theorem bipBaseInv_empty {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {uArr vArr : List ℕ} (hΔ : 1 ≤ cfg.Δ) (hmax : G.maxDeg ≤ cfg.Δ)
    (hrep : BipGraphRep G uArr vArr) :
    BipBaseInv cfg G (fun _ => none) uArr vArr
      (List.replicate cfg.m 0) (List.replicate (cfg.n * cfg.Δ) 0)
      (List.replicate (cfg.Δ + 1) 0) (List.replicate cfg.m 0) (List.replicate cfg.m 0)
      (fun _ => []) where
  delta_pos := hΔ
  maxDeg_le := hmax
  graphRep := hrep
  isPartial := ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ _ _ _ h => by simp at h⟩
  phi_len := List.length_replicate
  phi_eq e := by simp [List.getD_eq_getElem?_getD, e.2]
  inc_len := List.length_replicate
  inc_spec u c hc := by
    have hslot : u.1 * cfg.Δ + (c - 1) < cfg.n * cfg.Δ := by
      have h1 : (u.1 + 1) * cfg.Δ ≤ cfg.n * cfg.Δ := Nat.mul_le_mul_right cfg.Δ u.2
      have := (Finset.mem_Icc.mp hc).1
      have := (Finset.mem_Icc.mp hc).2
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hslot, ↓reduceIte,
      Option.getD_some, EdgeOfColorSpec]
    exact ⟨fun _ _ _ h => by simp at h, fun _ h => by omega⟩
  dll := ColorClassDLLInv.empty cfg.m cfg.Δ

/-- Partial degree of vertex `u` over edges with index `< k`. -/
def partialDeg {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (k : ℕ) (u : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun e => e.1 < k ∧ u ∈ G.ends e).card

theorem partialDeg_zero {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (u : Fin n) :
    partialDeg G 0 u = 0 := by
  simp [partialDeg]

theorem partialDeg_full {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (huniv : G.edges = Finset.univ)
    (u : Fin n) : partialDeg G m u = G.deg u := by
  unfold partialDeg EdgeGraph.deg EdgeGraph.incident
  rw [huniv]; congr 1; ext e; simp

theorem partialDeg_succ {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (huniv : G.edges = Finset.univ)
    {k : ℕ} (hk : k < m) {u0 v0 : Fin n} (hends : G.ends ⟨k, hk⟩ = s(u0, v0)) (w : Fin n) :
    partialDeg G (k + 1) w =
      partialDeg G k w + (if w = u0 then 1 else 0) + (if w = v0 then 1 else 0) := by
  have huv : u0 ≠ v0 := G.ne_of_ends_eq (by rw [huniv]; exact Finset.mem_univ _) hends
  unfold partialDeg
  by_cases hmem : w ∈ G.ends ⟨k, hk⟩
  · have hnot : (⟨k, hk⟩ : Fin m) ∉ (Finset.univ : Finset (Fin m)).filter fun e => e.1 < k ∧ w ∈ G.ends e := by
      simp
    have hins : ((Finset.univ : Finset (Fin m)).filter fun e => e.1 < k + 1 ∧ w ∈ G.ends e) =
        insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin m)).filter fun e => e.1 < k ∧ w ∈ G.ends e) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hw⟩
        by_cases hek : e.1 = k
        · left; exact Fin.ext hek
        · right; exact ⟨by omega, hw⟩
      · rintro (rfl | ⟨hlt, hw⟩)
        · exact ⟨Nat.lt_succ_self k, hmem⟩
        · exact ⟨by omega, hw⟩
    rw [hins, Finset.card_insert_of_notMem hnot]
    rw [hends, Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · simp [huv]
    · simp [Ne.symm huv]
  · have heq : ((Finset.univ : Finset (Fin m)).filter fun e => e.1 < k + 1 ∧ w ∈ G.ends e) =
        ((Finset.univ : Finset (Fin m)).filter fun e => e.1 < k ∧ w ∈ G.ends e) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hw⟩
        have hne : e.1 ≠ k := fun h => hmem (by convert hw using 2; exact Fin.ext h.symm)
        exact ⟨by omega, hw⟩
      · rintro ⟨hlt, hw⟩; exact ⟨by omega, hw⟩
    rw [heq]
    rw [hends, Sym2.mem_iff, not_or] at hmem
    simp [hmem.1, hmem.2]

/-! ### Header initialization (`bipBaseInitHeader`) -/

wram_def bipBaseInitHeader (h, n, m, Δ, uBase, vBase, phiBase, incBase,
    ccBase, ccHeadBase, ccPrevBase, ccNextBase, vsH) {
  mem[h] := n
  mem[h + 1] := m
  mem[h + 2] := Δ
  mem[h + 3] := uBase
  mem[h + 4] := vBase
  mem[h + 5] := phiBase
  mem[h + 6] := incBase
  mem[h + 7] := ccBase
  mem[h + 8] := ccHeadBase
  mem[h + 9] := ccPrevBase
  mem[h + 10] := ccNextBase
  mem[h + 11] := vsH
  return 0
}

def bipBaseInitHeaderSpec : Spec BipBaseCfg where
  pre := fun cfg args => ⨆ (h : ℕ),
    ⌜args = [h, cfg.n, cfg.m, cfg.Δ, cfg.uBase, cfg.vBase, cfg.phiBase, cfg.incBase,
      cfg.ccBase, cfg.ccHeadBase, cfg.ccPrevBase, cfg.ccNextBase, cfg.vsH]⌝ *
    Assn.free h 12
  post := fun cfg args v => ⨆ (h : ℕ),
    ⌜args = [h, cfg.n, cfg.m, cfg.Δ, cfg.uBase, cfg.vBase, cfg.phiBase, cfg.incBase,
      cfg.ccBase, cfg.ccHeadBase, cfg.ccPrevBase, cfg.ccNextBase, cfg.vsH] ∧ v = 0⌝ *
    bipBaseHeader h cfg

theorem bipBaseInitHeader_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseInitHeader) :
    Meets w p f (bipBaseInitHeaderSpec.withCost fun _ _ => 75) := by
  sep_enter cfg
  sep_apply free_split_bipBaseHeader h
  sep_run
  unfold bipBaseHeader
  sep_entail

theorem bipBaseInitHeader_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseInitHeader) :
    MeetsO w p f bipBaseInitHeaderSpec fun _ _ => 1 :=
  MeetsO.of_meets (bipBaseInitHeader_meets hp) ⟨75, fun _ => by simp⟩

/-! ### Touch-and-fill helper (`bipBaseTouchVert`) -/

wram_def bipBaseTouchVert (fVSTouch fVSFill : ℕ) (vsH, degBase, u) {
  d := mem[degBase + u]
  if 0 < d {
    r := fVSTouch(vsH, u, d)
    r := fVSFill(vsH, u)
    mem[degBase + u] := 0
  }
  return 0
}

/-- State invariant during the touch-and-fill pass of `bipBaseInit`: `st` holds the vertices
already touched (with `cap w = G.deg w` and `S w = Icc 1 (G.deg w)`), and `deg` holds `0` on
touched vertices and `G.deg w` on untouched vertices. -/
structure TouchPassInv {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (st : VSetState)
    (deg : List ℕ) : Prop where
  deg_len : deg.length = n
  T_sub : ∀ u ∈ st.T, ∃ hu : u < n, 0 < G.deg ⟨u, hu⟩
  cap_eq : ∀ u ∈ st.T, ∀ hu : u < n, st.cap u = G.deg ⟨u, hu⟩
  S_eq : ∀ u ∈ st.T, ∀ hu : u < n, st.S u = Finset.Icc 1 (G.deg ⟨u, hu⟩)
  S_untouched : ∀ u, u ∉ st.T → st.S u = ∅
  deg_eq : ∀ u : Fin n, deg.getD u.1 0 = if u.1 ∈ st.T then 0 else G.deg u

theorem TouchPassInv.poolUsed_le {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)} {st : VSetState}
    {deg : List ℕ} (huniv : G.edges = Finset.univ) (hI : TouchPassInv G st deg)
    {u : Fin n} (hnot : u.1 ∉ st.T) (hpos : 0 < G.deg u) :
    st.T.card < 2 * m ∧ st.poolUsed + (2 * G.deg u + 2) ≤ 8 * m := by
  have hsub : insert u.1 st.T ⊆ (Finset.univ.filter fun w : Fin n => 0 < G.deg w).image Fin.val := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩
    · obtain ⟨hx_lt, hx_pos⟩ := hI.T_sub x hx
      exact Finset.mem_image.mpr ⟨⟨x, hx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_pos⟩, rfl⟩
  have hcard_le : (insert u.1 st.T).card ≤ 2 * m := by
    calc (insert u.1 st.T).card
        ≤ ((Finset.univ.filter fun w : Fin n => 0 < G.deg w).image Fin.val).card :=
            Finset.card_le_card hsub
      _ ≤ 2 * m := bipBaseVSetState_card_le (Δ := 0) G huniv (fun _ => none)
  rw [Finset.card_insert_of_notMem hnot] at hcard_le
  have hpool : st.poolUsed + (2 * G.deg u + 2) =
      ∑ x ∈ insert u.1 st.T, (2 * (if hx : x < n then G.deg ⟨x, hx⟩ else 0) + 2) := by
    rw [Finset.sum_insert hnot]
    simp only [u.2, ↓reduceDIte, Fin.eta]
    have hcongr : st.poolUsed = ∑ x ∈ st.T, (2 * (if hx : x < n then G.deg ⟨x, hx⟩ else 0) + 2) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx_lt, _⟩ := hI.T_sub x hx
      simp only [hx_lt, ↓reduceDIte, hI.cap_eq x hx hx_lt]
    rw [hcongr, Nat.add_comm]
  have hpool_le : st.poolUsed + (2 * G.deg u + 2) ≤ 8 * m := by
    rw [hpool]
    calc ∑ x ∈ insert u.1 st.T, (2 * (if hx : x < n then G.deg ⟨x, hx⟩ else 0) + 2)
        ≤ ∑ x ∈ (Finset.univ.filter fun w : Fin n => 0 < G.deg w).image Fin.val,
            (2 * (if hx : x < n then G.deg ⟨x, hx⟩ else 0) + 2) :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ 8 * m := bipBaseVSetState_poolUsed_le (Δ := 0) G huniv (fun _ => none)
  exact ⟨by omega, hpool_le⟩

/-- Remaining degree budget `∑ u : Fin n, deg.getD u.1 0`. -/
def remDegSum (n : ℕ) (deg : List ℕ) : ℕ :=
  ∑ u : Fin n, deg.getD u.1 0

theorem remDegSum_set_zero {n : ℕ} {deg : List ℕ} (hlen : deg.length = n) (u : Fin n) :
    remDegSum n (deg.set u.1 0) + deg.getD u.1 0 = remDegSum n deg := by
  unfold remDegSum
  rw [← Finset.add_sum_erase Finset.univ (fun w : Fin n => (deg.set u.1 0).getD w.1 0) (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ (fun w : Fin n => deg.getD w.1 0) (Finset.mem_univ u)]
  have h0 : (deg.set u.1 0).getD u.1 0 = 0 := by rw [puf_getD_set, hlen]; simp [u.2]
  have hcongr : ∑ w ∈ Finset.univ.erase u, (deg.set u.1 0).getD w.1 0 =
      ∑ w ∈ Finset.univ.erase u, deg.getD w.1 0 :=
    Finset.sum_congr rfl fun w hw => by
      have hne : w.1 ≠ u.1 := fun h => Finset.ne_of_mem_erase hw (Fin.ext h)
      rw [puf_getD_set, hlen]; simp [hne]
  rw [h0, zero_add, hcongr, Nat.add_comm]

def bipBaseTouchVertSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × VSetState × List ℕ × ℕ) where
  pre := fun ⟨cfg, G, st, deg, u⟩ args => ⨆ (degBase : ℕ),
    ⌜args = [cfg.vsH, degBase, u] ∧ G.edges = Finset.univ ∧ u < cfg.n ∧
      TouchPassInv G st deg⌝ *
    vsets cfg.vsH cfg.vsCfg st * Assn.list degBase deg
  post := fun ⟨cfg, G, st, deg, u⟩ args v => ⨆ (degBase : ℕ) (st' : VSetState) (deg' : List ℕ),
    ⌜args = [cfg.vsH, degBase, u] ∧ v = 0 ∧
      TouchPassInv G st' deg' ∧
      (∀ w ∈ st.T, w ∈ st'.T) ∧
      (∀ hu : u < cfg.n, 0 < G.deg ⟨u, hu⟩ → u ∈ st'.T) ∧
      remDegSum cfg.n deg' + deg.getD u 0 = remDegSum cfg.n deg⌝ *
    vsets cfg.vsH cfg.vsCfg st' * Assn.list degBase deg'

theorem bipBaseTouchVert_meets {w : ℕ} {p : Program} {f fVSTouch fVSFill : ℕ}
    {FTouch KFill : ℕ}
    (hp : p.procs[f]? = some (bipBaseTouchVert fVSTouch fVSFill))
    (hTouch : Meets w p fVSTouch (vsetsTouchSpec.withCost fun _ _ => FTouch))
    (hFill : Meets w p fVSFill (vsetsFillAllSpec.withCost fun x _ => KFill * (x.2.1.cap x.2.2 + 1))) :
    Meets w p f (bipBaseTouchVertSpec.withCost fun x _ =>
      KFill * x.2.2.2.1.getD x.2.2.2.2 0 + (FTouch + KFill + 50)) := by
  sep_enter ⟨cfg, G, st, deg, u⟩ with huniv hu hTI
  sep_words
  have hdegL := hTI.deg_len
  have hdu_eq : deg[u]'(by wr_omega) = deg.getD u 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step; sep_step
  · -- `0 < d`: `u ∉ st.T` and `d = G.deg u > 0`
    have hdu_pos : 0 < deg.getD u 0 := by rw [← hdu_eq]; exact hcond
    have hnotT : u ∉ st.T := by
      intro hm; have := hTI.deg_eq ⟨u, hu⟩; dsimp only at this; simp only [hm, ↓reduceIte] at this; omega
    have hdeg_val : deg.getD u 0 = G.deg ⟨u, hu⟩ := by
      have := hTI.deg_eq ⟨u, hu⟩; dsimp only at this; simp only [hnotT, ↓reduceIte] at this; exact this
    have hdeg_pos : 0 < G.deg ⟨u, hu⟩ := by omega
    have hroom := hTI.poolUsed_le huniv hnotT hdeg_pos
    have hroom' : u ∉ st.T → st.T.card < cfg.vsCfg.maxT ∧
        st.poolUsed + (2 * deg[u]'(by wr_omega) + 2) ≤ cfg.vsCfg.poolCap := fun _ => by
      simp only [BipBaseCfg.vsCfg, hdu_eq, hdeg_val]; exact hroom
    have hu_vs : u < cfg.vsCfg.n := hu
    sep_step; sep_step
    have hst1 : vsetsTouchState st u (deg[u]'(by wr_omega)) =
        ⟨insert u st.T, Function.update st.cap u (G.deg ⟨u, hu⟩), st.S⟩ := by
      simp only [vsetsTouchState, hnotT, ↓reduceIte, hdu_eq, hdeg_val]
    rw [hst1]
    have hu_in1 : u ∈ (⟨insert u st.T, Function.update st.cap u (G.deg ⟨u, hu⟩), st.S⟩ : VSetState).T :=
      Finset.mem_insert_self u st.T
    have hempty1 : (⟨insert u st.T, Function.update st.cap u (G.deg ⟨u, hu⟩), st.S⟩ : VSetState).S u = ∅ :=
      hTI.S_untouched u hnotT
    have hcap1 : (⟨insert u st.T, Function.update st.cap u (G.deg ⟨u, hu⟩), st.S⟩ : VSetState).cap u =
        deg.getD u 0 := by
      simp only [Function.update_self]; exact hdeg_val.symm
    sep_run
    · simp only [Function.update_self, ← hdeg_val]; push_cast; nlinarith
    · refine {
        deg_len := by simp [hdegL]
        T_sub := fun x hx => by
          dsimp only [vsetsFillAllState] at hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact ⟨hu, hdeg_pos⟩
          · exact hTI.T_sub x hx
        cap_eq := fun x hx hx_lt => by
          dsimp only [vsetsFillAllState] at hx ⊢
          by_cases hxu : x = u
          · subst hxu; simp [Function.update_self]
          · rw [Finset.mem_insert] at hx
            rw [Function.update_of_ne hxu]
            exact hTI.cap_eq x (hx.resolve_left hxu) hx_lt
        S_eq := fun x hx hx_lt => by
          dsimp only [vsetsFillAllState] at hx ⊢
          by_cases hxu : x = u
          · subst hxu; simp [Function.update_self]
          · rw [Finset.mem_insert] at hx
            rw [Function.update_of_ne hxu]
            exact hTI.S_eq x (hx.resolve_left hxu) hx_lt
        S_untouched := fun x hx => by
          dsimp only [vsetsFillAllState] at hx ⊢
          have hxu : x ≠ u := fun h => hx (h ▸ Finset.mem_insert_self u st.T)
          have hnot' : x ∉ st.T := fun h => hx (Finset.mem_insert_of_mem h)
          rw [Function.update_of_ne hxu]; exact hTI.S_untouched x hnot'
        deg_eq := fun x => by
          dsimp only [vsetsFillAllState]
          rw [puf_getD_set, hdegL]
          by_cases hxu : x.1 = u
          · subst hxu; simp [x.2]
          · simp only [hxu, false_and, ↓reduceIte, Finset.mem_insert, false_or]
            exact hTI.deg_eq x
      }
    · intro x hx; exact Finset.mem_insert_of_mem hx
    · intro _ _; exact Finset.mem_insert_self u st.T
    · exact remDegSum_set_zero hdegL ⟨u, hu⟩
  · -- `d = 0`: either `u ∈ st.T` or `G.deg u = 0`
    have hdu0 : deg.getD u 0 = 0 := by rw [← hdu_eq]; omega
    sep_run
    intro hu' hdeg_pos
    have := hTI.deg_eq ⟨u, hu'⟩
    dsimp only at this
    rw [hdu0] at this
    by_contra hnot
    simp [hnot] at this; omega

/-! ### Degree-counting pass (`bipBaseCountDegs`) and touch-and-fill pass (`bipBaseTouchAll`) -/

private theorem bipBase_wordFact_list_mul_lt {w a b : ℕ} {l₁ l₂ : List ℕ}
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

wram_def bipBaseCountDegs (uBase, vBase, degBase, m) {
  for e in 0 .. m {
    u := mem[uBase + e]
    v := mem[vBase + e]
    mem[degBase + u] := mem[degBase + u] + 1
    mem[degBase + v] := mem[degBase + v] + 1
  }
  return 0
}

def bipBaseCountDegsSpec :
    Spec (Σ n m : ℕ, EdgeGraph (Fin n) (Fin m) × List ℕ × List ℕ) where
  pre := fun ⟨n, m, G, uArr, vArr⟩ args => ⨆ (uBase : ℕ) (vBase : ℕ) (degBase : ℕ),
    ⌜args = [uBase, vBase, degBase, m] ∧ BipGraphRep G uArr vArr⌝ *
    Assn.list uBase uArr * Assn.list vBase vArr * Assn.free degBase n
  post := fun ⟨n, m, G, uArr, vArr⟩ args v => ⨆ (uBase : ℕ) (vBase : ℕ) (degBase : ℕ) (deg : List ℕ),
    ⌜args = [uBase, vBase, degBase, m] ∧ v = 0 ∧
      deg.length = n ∧ ∀ u : Fin n, deg.getD u.1 0 = G.deg u⌝ *
    Assn.list uBase uArr * Assn.list vBase vArr * Assn.list degBase deg

theorem bipBaseCountDegs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some bipBaseCountDegs) :
    Meets w p f (bipBaseCountDegsSpec.withCost fun x _ => 55 * x.2.1 + 30) := by
  sep_enter ⟨n, m, G, uArr, vArr⟩ with hrep
  sep_words
  have huL := hrep.uArr_len
  have hvL := hrep.vArr_len
  apply SE.words; intro _ hW
  have hm_lt_w : 0 < m → m < 2 ^ w := fun hpos => by
    have hwf := WordFact.mul_right (R := Assn.free degBase n)
      (bipBase_wordFact_list_mul_lt (w := w) (a := uBase) (b := vBase)
        (l₁ := uArr) (l₂ := vArr) (by omega) (by omega))
    have := hW _ (by simpa [List.prod_cons, mul_one, mul_assoc] using hwf)
    omega
  dsimp only [Assn.free]
  sep_for (fun e (s : List ℕ × ℕ × ℕ) =>
    ⟨[uBase, vBase, degBase, m, e, s.2.1, s.2.2],
     e ≤ m ∧ s.1.length = n ∧ (∀ u : Fin n, s.1.getD u.1 0 = partialDeg G e u),
     (m - e) * 45 + 15,
     [Assn.list uBase uArr, Assn.list vBase vArr, Assn.list degBase s.1]⟩)
    with ⟨degCur, u_cur, v_cur⟩
  · obtain ⟨hu_lt, hv_lt, hends⟩ := hrep.ends_eq ⟨e, hhi⟩
    have hu_eq : uArr[e]'(by wr_omega) = uArr.getD e 0 := (List.getD_eq_getElem uArr 0 (by wr_omega)).symm
    have hv_eq : vArr[e]'(by wr_omega) = vArr.getD e 0 := (List.getD_eq_getElem vArr 0 (by wr_omega)).symm
    have hu_lt' : uArr[e]'(by wr_omega) < n := by rw [hu_eq]; exact hu_lt
    have hv_lt' : vArr[e]'(by wr_omega) < n := by rw [hv_eq]; exact hv_lt
    have huv_ne : uArr[e]'(by wr_omega) ≠ vArr[e]'(by wr_omega) := fun heq =>
      G.ne_of_ends_eq (by rw [hrep.edges_univ]; exact Finset.mem_univ _) hends
        (Fin.ext (show uArr.getD e 0 = vArr.getD e 0 by rw [← hu_eq, ← hv_eq, heq]))
    have hdu_val : degCur[uArr[e]'(by wr_omega)]'(by wr_omega) = partialDeg G e ⟨uArr.getD e 0, hu_lt⟩ := by
      rw [← List.getD_eq_getElem degCur 0 (by wr_omega), hu_eq]; exact hinv_2 ⟨uArr.getD e 0, hu_lt⟩
    have hdv_val : degCur[vArr[e]'(by wr_omega)]'(by wr_omega) = partialDeg G e ⟨vArr.getD e 0, hv_lt⟩ := by
      rw [← List.getD_eq_getElem degCur 0 (by wr_omega), hv_eq]; exact hinv_2 ⟨vArr.getD e 0, hv_lt⟩
    have hmw : m < 2 ^ w := hm_lt_w (by omega)
    have hdu_lt_w : degCur[uArr[e]'(by wr_omega)]'(by wr_omega) + 1 < 2 ^ w := by
      have h2 : partialDeg G (e + 1) ⟨uArr.getD e 0, hu_lt⟩ ≤ m := by
        calc partialDeg G (e + 1) ⟨uArr.getD e 0, hu_lt⟩
            ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := by simp
      have h3 := partialDeg_succ G hrep.edges_univ hhi hends ⟨uArr.getD e 0, hu_lt⟩
      change partialDeg G (e + 1) ⟨uArr.getD e 0, hu_lt⟩ =
        partialDeg G e ⟨uArr.getD e 0, hu_lt⟩ +
          (if (⟨uArr.getD e 0, hu_lt⟩ : Fin n) = ⟨uArr.getD e 0, hu_lt⟩ then 1 else 0) +
          (if (⟨uArr.getD e 0, hu_lt⟩ : Fin n) = ⟨vArr.getD e 0, hv_lt⟩ then 1 else 0) at h3
      simp only [↓reduceIte] at h3
      split_ifs at h3 <;> omega
    have hdv_lt_w : (degCur.set (uArr[e]'(by wr_omega)) (degCur[uArr[e]'(by wr_omega)]'(by wr_omega) + 1))[vArr[e]'(by wr_omega)]'(by simp [hinv_1, hv_lt']) + 1 < 2 ^ w := by
      rw [List.getElem_set_ne huv_ne]
      have h2 : partialDeg G (e + 1) ⟨vArr.getD e 0, hv_lt⟩ ≤ m := by
        calc partialDeg G (e + 1) ⟨vArr.getD e 0, hv_lt⟩
            ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := by simp
      have h3 := partialDeg_succ G hrep.edges_univ hhi hends ⟨vArr.getD e 0, hv_lt⟩
      change partialDeg G (e + 1) ⟨vArr.getD e 0, hv_lt⟩ =
        partialDeg G e ⟨vArr.getD e 0, hv_lt⟩ +
          (if (⟨vArr.getD e 0, hv_lt⟩ : Fin n) = ⟨uArr.getD e 0, hu_lt⟩ then 1 else 0) +
          (if (⟨vArr.getD e 0, hv_lt⟩ : Fin n) = ⟨vArr.getD e 0, hv_lt⟩ then 1 else 0) at h3
      simp only [↓reduceIte] at h3
      split_ifs at h3 <;> omega
    sep_run
    intro z
    rw [puf_getD_set, partialDeg_succ G hrep.edges_univ hhi hends z]
    by_cases hzv : z.1 = vArr[e]'(by wr_omega)
    · have hzv' : z = ⟨vArr.getD e 0, hv_lt⟩ := Fin.ext (by rw [hzv, hv_eq])
      have hzu : z ≠ ⟨uArr.getD e 0, hu_lt⟩ := fun h => huv_ne (by rw [hu_eq, hv_eq]; exact (congrArg Fin.val h).symm.trans (by rw [hzv, hv_eq]))
      have hv_len : vArr[e]'(by wr_omega) < (degCur.set (uArr[e]'(by wr_omega)) (degCur[uArr[e]'(by wr_omega)]'(by wr_omega) + 1)).length := by
        simp [hinv_1, hv_lt']
      simp only [hzv, hv_len, and_self, ↓reduceIte]
      rw [List.getElem_set_ne huv_ne, hdv_val]
      rw [hzv'] at hzu
      simp only [hzv', hzu, ↓reduceIte, add_zero]
    · simp only [hzv, false_and, ↓reduceIte]
      rw [puf_getD_set]
      have hzv' : z ≠ ⟨vArr.getD e 0, hv_lt⟩ := fun h => hzv (by rw [hv_eq]; exact congrArg Fin.val h)
      by_cases hzu : z.1 = uArr[e]'(by wr_omega)
      · have hzu' : z = ⟨uArr.getD e 0, hu_lt⟩ := Fin.ext (by rw [hzu, hu_eq])
        have hu_len : uArr[e]'(by wr_omega) < degCur.length := by omega
        simp only [hzu, hu_len, and_self, ↓reduceIte]
        rw [hdu_val]
        rw [hzu'] at hzv'
        simp only [hzu', hzv', ↓reduceIte, add_zero]
      · have hzu' : z ≠ ⟨uArr.getD e 0, hu_lt⟩ := fun h => hzu (by rw [hu_eq]; exact congrArg Fin.val h)
        simp only [hzu, false_and, ↓reduceIte, hzu', hzv', add_zero]
        exact hinv_2 z
  · sep_run
    intro u; rw [hinv_2 u, partialDeg_full G hrep.edges_univ u]
  · intro u; simp [List.getD_eq_getElem?_getD, u.2, partialDeg_zero]

private theorem vsets_touchPass_le {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {uArr vArr : List ℕ} {stCur : VSetState} {deg2 : List ℕ}
    (hmax : G.maxDeg ≤ cfg.Δ) (hrep : BipGraphRep G uArr vArr)
    (hTI : TouchPassInv G stCur deg2)
    (heps : ∀ i, i < cfg.m → uArr.getD i 0 ∈ stCur.T ∧ vArr.getD i 0 ∈ stCur.T) :
    deg2 = List.replicate cfg.n 0 ∧
    vsets cfg.vsH cfg.vsCfg stCur ≤
      vsets cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ (fun _ => none)) := by
  have hT_eq : stCur.T = (bipBaseVSetState G cfg.Δ (fun _ => none)).T := by
    ext x
    simp only [bipBaseVSetState, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨hx_lt, hx_pos⟩ := hTI.T_sub x hx
      exact ⟨⟨x, hx_lt⟩, hx_pos, rfl⟩
    · rintro ⟨u, hu_pos, rfl⟩
      obtain ⟨e, he⟩ := Finset.card_pos.mp hu_pos
      have hu_mem := (mem_incident.mp he).2
      obtain ⟨_, _, hends⟩ := hrep.ends_eq e
      rw [hends, Sym2.mem_iff] at hu_mem
      obtain ⟨huT, hvT⟩ := heps e.1 e.2
      rcases hu_mem with h1 | h2
      · rw [congrArg Fin.val h1]; exact huT
      · rw [congrArg Fin.val h2]; exact hvT
  have hdeg2_zero : deg2 = List.replicate cfg.n 0 := by
    refine List.eq_replicate_iff.mpr ⟨hTI.deg_len, fun a ha => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem ha
    have hx' : x < cfg.n := by rwa [← hTI.deg_len]
    rw [← List.getD_eq_getElem deg2 0 hx, hTI.deg_eq ⟨x, hx'⟩]
    by_cases hxT : x ∈ stCur.T
    · simp [hxT]
    · simp only [hxT, ↓reduceIte]
      by_contra hpos
      have hx_in : x ∈ (bipBaseVSetState G cfg.Δ (fun _ => none)).T :=
        Finset.mem_image.mpr ⟨⟨x, hx'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
      rw [← hT_eq] at hx_in; exact hxT hx_in
  refine ⟨hdeg2_zero, fun g c hgc => ?_⟩
  rw [vsets_eq] at hgc ⊢
  simp only [Assn.iSup_apply] at hgc ⊢
  rcases hgc with ⟨ts, addr, touched, hgc⟩
  refine ⟨ts, addr, touched, ?_⟩
  have hI_vs : VSetInv cfg.vsCfg stCur ts addr touched := by
    rcases hgc with ⟨h1, _, _, _, _, _, _, h1, _⟩
    rcases h1 with ⟨h2, _, _, _, _, _, _, h2, _⟩
    rcases h2 with ⟨h3, _, _, _, _, _, _, h3, _⟩
    rcases h3 with ⟨h4, _, _, _, _, _, _, h4, _⟩
    rcases h4 with ⟨h5, _, _, _, _, _, _, h5, _⟩
    rcases h5 with ⟨h6, _, _, _, _, _, _, h6, _⟩
    rcases h6 with ⟨h7, _, _, _, _, _, _, h7, _⟩
    rcases h7 with ⟨h8, _, _, _, _, _, _, h8, _⟩
    rcases h8 with ⟨h9, _, _, _, _, _, _, h9, _⟩
    exact h9.1
  have hcap_ts : ∀ x ∈ ts, stCur.cap x = (bipBaseVSetState G cfg.Δ (fun _ => none)).cap x := fun x hx => by
    have hxT : x ∈ stCur.T := hI_vs.mem_ts_iff.mp hx
    have hx_lt : x < cfg.n := hI_vs.lt_n x hx
    simp only [bipBaseVSetState, hx_lt, ↓reduceDIte]
    exact hTI.cap_eq x hxT hx_lt
  have hS_ts : ∀ x ∈ ts, stCur.S x = (bipBaseVSetState G cfg.Δ (fun _ => none)).S x := fun x hx => by
    have hxT : x ∈ stCur.T := hI_vs.mem_ts_iff.mp hx
    have hx_lt : x < cfg.n := hI_vs.lt_n x hx
    simp only [bipBaseVSetState, hx_lt, ↓reduceDIte, hTI.S_eq x hxT hx_lt]
    ext c
    simp only [Finset.mem_inter, mem_miss, Finset.mem_Icc]
    have hdeg_le : G.deg ⟨x, hx_lt⟩ ≤ cfg.Δ := le_trans (G.deg_le_maxDeg _) hmax
    constructor
    · intro ⟨h1, h2⟩; exact ⟨⟨⟨h1, le_trans h2 hdeg_le⟩, fun _ _ _ hc => by simp at hc⟩, h1, h2⟩
    · intro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  have hI_vs' : VSetInv cfg.vsCfg (bipBaseVSetState G cfg.Δ (fun _ => none)) ts addr touched := {
    poolBase_pos := hI_vs.poolBase_pos
    nodup := hI_vs.nodup
    toFinset := hI_vs.toFinset.trans hT_eq
    lt_n := hI_vs.lt_n
    len_le := hI_vs.len_le
    span_le := by rw [← blockSpan_congr hcap_ts]; exact hI_vs.span_le
    subset_Icc := fun x hx c hc => by
      rw [← hS_ts x hx] at hc
      rw [← hcap_ts x hx]
      exact hI_vs.subset_Icc x hx c hc
    untouched_empty := fun x hx => by
      rw [← hT_eq] at hx
      by_cases hx_lt : x < cfg.n
      · simp only [bipBaseVSetState, hx_lt, ↓reduceDIte]
        have hdeg0 : G.deg ⟨x, hx_lt⟩ = 0 := by
          by_contra hpos
          apply hx; rw [hT_eq]
          exact Finset.mem_image.mpr ⟨⟨x, hx_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
        simp [hdeg0]
      · simp [bipBaseVSetState, hx_lt]
    addr_len := hI_vs.addr_len
    addr_zero := hI_vs.addr_zero
    addr_active := fun i hi => by
      rw [← blockSpan_congr (fun x hx => hcap_ts x (List.mem_of_mem_take hx))]
      exact hI_vs.addr_active i hi
    touched_len := hI_vs.touched_len
    touched_active := hI_vs.touched_active
    touched_zero := hI_vs.touched_zero
  }
  have hspan_eq : blockSpan stCur.cap ts = blockSpan (bipBaseVSetState G cfg.Δ (fun _ => none)).cap ts :=
    blockSpan_congr hcap_ts
  have hblks_eq : vsetsBlocks cfg.vsCfg.poolBase stCur.cap stCur.S ts =
      vsetsBlocks cfg.vsCfg.poolBase (bipBaseVSetState G cfg.Δ (fun _ => none)).cap
        (bipBaseVSetState G cfg.Δ (fun _ => none)).S ts :=
    vsetsBlocks_congr hcap_ts hS_ts
  rw [hspan_eq, hblks_eq] at hgc
  rcases hgc with ⟨g1, g2, c1, c2, d1, rfl, rfl, h1, hf⟩
  rcases h1 with ⟨g3, g4, c3, c4, d2, rfl, rfl, h2, hb⟩
  rcases h2 with ⟨g5, g6, c5, c6, d3, rfl, rfl, h3, ht⟩
  rcases h3 with ⟨g7, g8, c7, c8, d4, rfl, rfl, h4, ha⟩
  rcases h4 with ⟨g9, g10, c9, c10, d5, rfl, rfl, h5, hp4⟩
  rcases h5 with ⟨g11, g12, c11, c12, d6, rfl, rfl, h6, hp3⟩
  rcases h6 with ⟨g13, g14, c13, c14, d7, rfl, rfl, h7, hp2⟩
  rcases h7 with ⟨g15, g16, c15, c16, d8, rfl, rfl, h8, hp1⟩
  rcases h8 with ⟨g17, g18, c17, c18, d9, rfl, rfl, h9, hp0⟩
  exact ⟨_, g2, _, c2, d1, rfl, rfl, ⟨_, g4, _, c4, d2, rfl, rfl, ⟨_, g6, _, c6, d3, rfl, rfl,
    ⟨_, g8, _, c8, d4, rfl, rfl, ⟨_, g10, _, c10, d5, rfl, rfl, ⟨_, g12, _, c12, d6, rfl, rfl,
      ⟨_, g14, _, c14, d7, rfl, rfl, ⟨_, g16, _, c16, d8, rfl, rfl,
        ⟨g17, g18, c17, c18, d9, rfl, rfl, ⟨hI_vs', h9.2⟩, hp0⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩,
    ha⟩, ht⟩, hb⟩, hf⟩

wram_def bipBaseTouchAll (fTouchVert : ℕ) (vsH, uBase, vBase, degBase, m) {
  for e in 0 .. m {
    u := mem[uBase + e]
    v := mem[vBase + e]
    r := fTouchVert(vsH, degBase, u)
    r := fTouchVert(vsH, degBase, v)
  }
  return 0
}

def bipBaseTouchAllSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨cfg, G, uArr, vArr, deg⟩ args => ⨆ (degBase : ℕ),
    ⌜args = [cfg.vsH, cfg.uBase, cfg.vBase, degBase, cfg.m] ∧
      G.maxDeg ≤ cfg.Δ ∧ BipGraphRep G uArr vArr ∧
      deg.length = cfg.n ∧ ∀ u : Fin cfg.n, deg.getD u.1 0 = G.deg u⌝ *
    Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
    vsets cfg.vsH cfg.vsCfg VSetState.empty * Assn.list degBase deg
  post := fun ⟨cfg, G, uArr, vArr, _⟩ args v => ⨆ (degBase : ℕ),
    ⌜args = [cfg.vsH, cfg.uBase, cfg.vBase, degBase, cfg.m] ∧ v = 0⌝ *
    Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
    vsets cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ (fun _ => none)) *
    Assn.free degBase cfg.n

theorem bipBaseTouchAll_meets {w : ℕ} {p : Program} {f fTouchVert : ℕ} {KFill C0 : ℕ}
    (hp : p.procs[f]? = some (bipBaseTouchAll fTouchVert))
    (hTV : Meets w p fTouchVert (bipBaseTouchVertSpec.withCost fun x _ =>
      KFill * x.2.2.2.1.getD x.2.2.2.2 0 + C0)) :
    Meets w p f (bipBaseTouchAllSpec.withCost fun x _ =>
      (2 * KFill + 2 * C0 + 80) * x.1.m + 40) := by
  sep_enter ⟨cfg, G, uArr, vArr, deg⟩ with hmax hrep hdegL hdegEq
  sep_words
  have huL := hrep.uArr_len
  have hvL := hrep.vArr_len
  have huniv : G.edges = Finset.univ := hrep.edges_univ
  have hTI0 : TouchPassInv G VSetState.empty deg := {
    deg_len := hdegL
    T_sub := fun _ h => nomatch h
    cap_eq := fun _ h => nomatch h
    S_eq := fun _ h => nomatch h
    S_untouched := fun _ _ => rfl
    deg_eq := fun u => by simp only [VSetState.empty, Finset.notMem_empty, ↓reduceIte]; exact hdegEq u
  }
  have hsum0 : remDegSum cfg.n deg = 2 * cfg.m := by
    unfold remDegSum; simp_rw [hdegEq]; exact sum_deg_eq_two_mul_edges G huniv
  sep_for (fun e (s : VSetState × List ℕ × ℕ × ℕ × ℕ) =>
    ⟨[cfg.vsH, cfg.uBase, cfg.vBase, degBase, cfg.m, e, s.2.2.1, s.2.2.2.1, s.2.2.2.2],
     e ≤ cfg.m ∧ TouchPassInv G s.1 s.2.1 ∧
       (∀ i, i < e → uArr.getD i 0 ∈ s.1.T ∧ vArr.getD i 0 ∈ s.1.T),
     KFill * remDegSum cfg.n s.2.1 + (cfg.m - e) * (2 * C0 + 65) + 15,
     [Assn.list cfg.uBase uArr, Assn.list cfg.vBase vArr,
      vsets cfg.vsH cfg.vsCfg s.1, Assn.list degBase s.2.1]⟩)
    with ⟨stCur, deg2, u2, v2, r2⟩
  · obtain ⟨hu_lt, hv_lt, hends⟩ := hrep.ends_eq ⟨e, hhi⟩
    have hu_eq : uArr[e]'(by wr_omega) = uArr.getD e 0 := (List.getD_eq_getElem uArr 0 (by wr_omega)).symm
    have hv_eq : vArr[e]'(by wr_omega) = vArr.getD e 0 := (List.getD_eq_getElem vArr 0 (by wr_omega)).symm
    have hu_lt' : uArr[e]'(by wr_omega) < cfg.n := by rw [hu_eq]; exact hu_lt
    have hv_lt' : vArr[e]'(by wr_omega) < cfg.n := by rw [hv_eq]; exact hv_lt
    have hdegU : 0 < G.deg ⟨uArr[e]'(by wr_omega), hu_lt'⟩ := by
      have h1 : (⟨uArr[e]'(by wr_omega), hu_lt'⟩ : Fin cfg.n) = ⟨uArr.getD e 0, hu_lt⟩ := Fin.ext hu_eq
      rw [h1]
      exact Finset.card_pos.mpr ⟨⟨e, hhi⟩, mem_incident.mpr ⟨by rw [huniv]; exact Finset.mem_univ _,
        by rw [hends]; exact Sym2.mem_mk_left _ _⟩⟩
    have hdegV : 0 < G.deg ⟨vArr[e]'(by wr_omega), hv_lt'⟩ := by
      have h1 : (⟨vArr[e]'(by wr_omega), hv_lt'⟩ : Fin cfg.n) = ⟨vArr.getD e 0, hv_lt⟩ := Fin.ext hv_eq
      rw [h1]
      exact Finset.card_pos.mpr ⟨⟨e, hhi⟩, mem_incident.mpr ⟨by rw [huniv]; exact Finset.mem_univ _,
        by rw [hends]; exact Sym2.mem_mk_right _ _⟩⟩
    sep_step; sep_step
    sep_step from ⟨cfg, G, stCur, deg2, uArr[e]'(by wr_omega)⟩ with hTI1 hmono1 hmem1 hrem1
    sep_step from ⟨cfg, G, st', deg', vArr[e]'(by wr_omega)⟩
    · rw [← hrem1, ← h_4]; push_cast; linarith
    · intro i hi
      by_cases hie : i = e
      · subst hie
        refine ⟨h_2 _ (by rw [← hu_eq]; exact hmem1 hu_lt' hdegU), ?_⟩
        rw [← hv_eq]; exact h_3 hv_lt' hdegV
      · obtain ⟨h1, h2⟩ := hinv_2 i (by omega)
        exact ⟨h_2 _ (hmono1 _ h1), h_2 _ (hmono1 _ h2)⟩
  · obtain ⟨hdeg2_zero, hvs_le⟩ := vsets_touchPass_le hmax hrep hinv_1 hinv_2
    rw [hdeg2_zero]
    sep_apply hvs_le
    sep_run
    dsimp only [Assn.free]
    sep_entail
  · rw [hsum0]; simp only [Nat.sub_zero]; push_cast; linarith

/-! ### Full initialization (`bipBaseInit`) -/

wram_def bipBaseInit (fCCInitZero fVSInit fCountDegs fTouchAll : ℕ)
    (h, vsAddrBase, vsTouchedBase, vsPoolBase, degBase) {
  m := mem[h + 1]
  Δ := mem[h + 2]
  uBase := mem[h + 3]
  vBase := mem[h + 4]
  ccBase := mem[h + 7]
  vsH := mem[h + 11]
  r := fCCInitZero(ccBase, Δ, m)
  r := fVSInit(vsH, vsAddrBase, vsTouchedBase, vsPoolBase)
  r := fCountDegs(uBase, vBase, degBase, m)
  r := fTouchAll(vsH, uBase, vBase, degBase, m)
  return 0
}

/-- Specification of `bipBaseInit`: builds `bipBase h cfg G (fun _ => none)` from `Assn.free`
regions plus a reusable zeroed `degBase[0..cfg.n-1]` (returned zeroed!) in `O(m + Δ + 1)` steps,
without ever scanning `0 .. n - 1` or `n * Δ`. -/
def bipBaseInitSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × List ℕ × List ℕ) where
  pre := fun ⟨cfg, G, uArr, vArr⟩ args => ⨆ (h : ℕ) (degBase : ℕ),
    ⌜args = [h, cfg.vsAddrBase, cfg.vsTouchedBase, cfg.vsPoolBase, degBase] ∧
      1 ≤ cfg.Δ ∧ G.maxDeg ≤ cfg.Δ ∧ 0 < cfg.vsPoolBase ∧ BipGraphRep G uArr vArr⌝ *
    bipBaseHeader h cfg *
    Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
    Assn.free cfg.phiBase cfg.m * Assn.free cfg.incBase (cfg.n * cfg.Δ) *
    Assn.free cfg.ccBase (3 * cfg.Δ + cfg.m + 4) *
    Assn.free cfg.ccHeadBase (cfg.Δ + 1) * Assn.free cfg.ccPrevBase cfg.m *
    Assn.free cfg.ccNextBase cfg.m *
    Assn.free cfg.vsH 5 * Assn.free cfg.vsAddrBase cfg.n *
    Assn.free cfg.vsTouchedBase (2 * cfg.m) * Assn.free cfg.vsPoolBase (8 * cfg.m) *
    Assn.free degBase cfg.n
  post := fun ⟨cfg, G, _, _⟩ args v => ⨆ (h : ℕ) (degBase : ℕ),
    ⌜args = [h, cfg.vsAddrBase, cfg.vsTouchedBase, cfg.vsPoolBase, degBase] ∧ v = 0⌝ *
    bipBase h cfg G (fun _ => none) * Assn.free degBase cfg.n

theorem bipBaseInit_meets {w : ℕ} {p : Program} {f fCCInitZero fVSInit fCountDegs fTouchAll : ℕ}
    {FCC0 FVS0 FCount KTouch : ℕ}
    (hp : p.procs[f]? = some (bipBaseInit fCCInitZero fVSInit fCountDegs fTouchAll))
    (hCC0 : Meets w p fCCInitZero (colorCountInitZeroSpec.withCost fun x _ => FCC0 * (x.1 + 1)))
    (hVS0 : Meets w p fVSInit (vsetsInitSpec.withCost fun _ _ => FVS0))
    (hCnt : Meets w p fCountDegs (bipBaseCountDegsSpec.withCost fun x _ => FCount * (x.2.1 + 1)))
    (hTA : Meets w p fTouchAll (bipBaseTouchAllSpec.withCost fun x _ => KTouch * (x.1.m + 1))) :
    Meets w p f (bipBaseInitSpec.withCost fun x _ =>
      FCC0 * (x.1.Δ + 1) + FVS0 + (FCount + KTouch) * (x.1.m + 1) + 90) := by
  sep_enter ⟨cfg, G, uArr, vArr⟩ with hΔ hmax hpool hrep
  unfold bipBaseHeader
  sep_words
  have hcc_zero : (fun _ : ℕ => (0 : ℕ)) = bipBaseCCFun G (fun _ => none) := by
    funext c; unfold bipBaseCCFun EdgeGraph.colorCount EdgeGraph.colorClass; simp
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step
  have hvs_free : Assn.free cfg.vsAddrBase cfg.n * Assn.free cfg.vsTouchedBase (2 * cfg.m) *
      Assn.free cfg.vsPoolBase (8 * cfg.m) =
      Assn.free cfg.vsCfg.addrBase cfg.vsCfg.n * Assn.free cfg.vsCfg.touchedBase cfg.vsCfg.maxT *
      Assn.free cfg.vsCfg.poolBase cfg.vsCfg.poolCap := rfl
  have hpool_vs : 0 < cfg.vsCfg.poolBase := hpool
  sep_apply hvs_free
  sep_step from cfg.vsCfg
  sep_step from ⟨cfg.n, cfg.m, G, uArr, vArr⟩ with hdegL hdegEq
  sep_step from ⟨cfg, G, uArr, vArr, deg⟩
  rw [hcc_zero]
  dsimp only [Assn.free]
  sep_apply bipBase_intro (bipBaseInv_empty hΔ hmax hrep)
  sep_run

theorem bipBaseCountDegs_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some bipBaseCountDegs) :
    MeetsO w p f bipBaseCountDegsSpec fun x _ => x.2.1 + 1 :=
  MeetsO.of_meets (bipBaseCountDegs_meets hw hp) ⟨55, fun _ => by dsimp only; wr_omega⟩

theorem bipBaseTouchAll_meetsO {w : ℕ} {p : Program} {f fTouchVert : ℕ}
    (hp : p.procs[f]? = some (bipBaseTouchAll fTouchVert))
    (hTV : ∃ KFill C0, Meets w p fTouchVert (bipBaseTouchVertSpec.withCost fun x _ =>
      KFill * x.2.2.2.1.getD x.2.2.2.2 0 + C0)) :
    MeetsO w p f bipBaseTouchAllSpec fun x _ => x.1.m + 1 := by
  obtain ⟨KFill, C0, hKTV⟩ := hTV
  exact MeetsO.of_meets (bipBaseTouchAll_meets hp hKTV)
    ⟨2 * KFill + 2 * C0 + 80, fun _ => by dsimp only; wr_nlinarith⟩

theorem bipBaseInit_meetsO {w : ℕ} {p : Program} {f fCCInitZero fVSInit fCountDegs fTouchAll : ℕ}
    (hp : p.procs[f]? = some (bipBaseInit fCCInitZero fVSInit fCountDegs fTouchAll))
    (hCC0 : MeetsO w p fCCInitZero colorCountInitZeroSpec fun x _ => x.1 + 1)
    (hVS0 : MeetsO w p fVSInit vsetsInitSpec fun _ _ => 1)
    (hCnt : MeetsO w p fCountDegs bipBaseCountDegsSpec fun x _ => x.2.1 + 1)
    (hTA : MeetsO w p fTouchAll bipBaseTouchAllSpec fun x _ => x.1.m + 1) :
    MeetsO w p f bipBaseInitSpec fun x _ => x.1.m + x.1.Δ + 1 := by
  obtain ⟨K1, hK1⟩ := hCC0
  obtain ⟨K2, hK2⟩ := hVS0
  obtain ⟨K3, hK3⟩ := hCnt
  obtain ⟨K4, hK4⟩ := hTA
  exact MeetsO.of_meets
    (bipBaseInit_meets (FCC0 := K1) (FVS0 := K2 * 1) (FCount := K3) (KTouch := K4) hp hK1 hK2 hK3 hK4)
    ⟨K1 + K2 + K3 + K4 + 90, fun _ => by dsimp only; wr_nlinarith⟩

/-! ### Full teardown (`bipBaseClear`) -/

wram_def bipBaseClear (fUncolor fCCClear fVSClear : ℕ) (h) {
  m := mem[h + 1]
  for e in 0 .. m {
    r := fUncolor(h, e)
  }
  ccBase := mem[h + 7]
  vsH := mem[h + 11]
  r := fCCClear(ccBase)
  r := fVSClear(vsH)
  mem[h] := 0
  mem[h + 1] := 0
  mem[h + 2] := 0
  mem[h + 3] := 0
  mem[h + 4] := 0
  mem[h + 5] := 0
  mem[h + 6] := 0
  mem[h + 7] := 0
  mem[h + 8] := 0
  mem[h + 9] := 0
  mem[h + 10] := 0
  mem[h + 11] := 0
  return 0
}

/-- Specification of `bipBaseClear`: clears all 11 owned regions of `bipBase` completely back to
`Assn.free` in `O(m + Δ + 1)` steps (never scanning `0 .. n - 1` or `n * Δ`), leaving the read-only
endpoint arrays `uArr, vArr` intact. -/
def bipBaseClearSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ)) where
  pre := fun ⟨cfg, G, χ⟩ args => ⨆ (h : ℕ),
    ⌜args = [h]⌝ * bipBase h cfg G χ
  post := fun ⟨cfg, G, _⟩ args v => ⨆ (h : ℕ) (uArr : List ℕ) (vArr : List ℕ),
    ⌜args = [h] ∧ v = 0 ∧ BipGraphRep G uArr vArr⌝ *
    Assn.list cfg.uBase uArr * Assn.list cfg.vBase vArr *
    Assn.free h 12 * Assn.free cfg.phiBase cfg.m * Assn.free cfg.incBase (cfg.n * cfg.Δ) *
    Assn.free cfg.ccBase (3 * cfg.Δ + cfg.m + 4) *
    Assn.free cfg.ccHeadBase (cfg.Δ + 1) * Assn.free cfg.ccPrevBase cfg.m *
    Assn.free cfg.ccNextBase cfg.m *
    Assn.free cfg.vsH 5 * Assn.free cfg.vsAddrBase cfg.n *
    Assn.free cfg.vsTouchedBase (2 * cfg.m) * Assn.free cfg.vsPoolBase (8 * cfg.m)

theorem bipBaseClear_meets {w : ℕ} {p : Program} {f fUncolor fCCClear fVSClear : ℕ}
    {FUn KCC KVS : ℕ}
    (hp : p.procs[f]? = some (bipBaseClear fUncolor fCCClear fVSClear))
    (hUn : Meets w p fUncolor (bipBaseUncolorSpec.withCost fun _ _ => FUn))
    (hCC : Meets w p fCCClear (colorCountClearSpec.withCost fun x _ =>
      KCC * (x.1 + totalCount x.1 x.2.2 + 1)))
    (hVS : Meets w p fVSClear (vsetsClearSpec.withCost fun x _ =>
      KVS * (x.2.totalCard + x.2.T.card + 1))) :
    Meets w p f (bipBaseClearSpec.withCost fun x _ =>
      (FUn + 4 * KVS + 35) * x.1.m + KCC * (x.1.Δ + 1) + KVS + 130) := by
  sep_enter ⟨cfg, G, χ⟩
  sep_words
  -- Read `m := mem[h + 1]` by peeking into `bipBase` once, then re-folding for the `for` loop!
  sep_apply bipBase_eq h cfg G χ
  sep_step
  sep_apply bipBase_intro h_1
  sep_for (fun e (r_cur : ℕ) =>
    ⟨[h, cfg.m, e, r_cur, 0, 0],
     e ≤ cfg.m,
     (cfg.m - e) * (FUn + 20) + KCC * (cfg.Δ + 1) + KVS * (4 * cfg.m + 1) + 95,
     [bipBase h cfg G (clearPrefixColoring χ e)]⟩)
    with r_cur
  · sep_step from ⟨cfg, G, clearPrefixColoring χ e⟩
    rw [h_3 hhi, clearPrefixColoring_succ χ hhi]
  · rw [clearPrefixColoring_full]
    sep_apply bipBase_eq h cfg G (fun _ => none)
    have ⟨hphi0, hinc0, hhd0, hpv0, hnx0⟩ := h_2.arrays_zero_of_empty
    have hcc_tot : totalCount cfg.Δ (bipBaseCCFun G (fun _ => none)) = 0 := by
      unfold totalCount bipBaseCCFun EdgeGraph.colorCount EdgeGraph.colorClass; simp
    have hvs_card : (bipBaseVSetState G cfg.Δ (fun _ => none)).T.card ≤ 2 * cfg.m :=
      bipBaseVSetState_card_le G h_2.graphRep.edges_univ (fun _ => none)
    have hvs_tot : (bipBaseVSetState G cfg.Δ (fun _ => none)).totalCard ≤ 2 * cfg.m := by
      unfold VSetState.totalCard bipBaseVSetState
      dsimp only
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
      calc ∑ u ∈ Finset.univ.filter fun u : Fin cfg.n => 0 < G.deg u,
            (if hu : u.1 < cfg.n then G.miss cfg.Δ (fun _ => none) ⟨u.1, hu⟩ ∩
              Finset.Icc 1 (G.deg ⟨u.1, hu⟩) else ∅).card
          ≤ ∑ u ∈ Finset.univ.filter fun u : Fin cfg.n => 0 < G.deg u, G.deg u := by
            refine Finset.sum_le_sum fun u _ => ?_
            simp only [u.2, ↓reduceDIte, Fin.eta]
            calc (G.miss cfg.Δ (fun _ => none) u ∩ Finset.Icc 1 (G.deg u)).card
                ≤ (Finset.Icc 1 (G.deg u)).card := Finset.card_le_card Finset.inter_subset_right
              _ = G.deg u := by rw [Nat.card_Icc]; omega
        _ ≤ ∑ u : Fin cfg.n, G.deg u := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 2 * cfg.m := sum_deg_eq_two_mul_edges G h_2.graphRep.edges_univ
    rw [hphi0, hinc0, hhd0, hpv0, hnx0]
    sep_run
    · rw [free_split_bipBaseHeader h]
      dsimp only [Assn.free, BipBaseCfg.vsCfg]
      sep_entail
      rw [hcc_tot]; push_cast; nlinarith
    · exact h_2.graphRep

theorem bipBaseClear_meetsO {w : ℕ} {p : Program} {f fUncolor fCCClear fVSClear : ℕ}
    (hp : p.procs[f]? = some (bipBaseClear fUncolor fCCClear fVSClear))
    (hUn : MeetsO w p fUncolor bipBaseUncolorSpec fun _ _ => 1)
    (hCC : MeetsO w p fCCClear colorCountClearSpec fun x _ => x.1 + totalCount x.1 x.2.2 + 1)
    (hVS : MeetsO w p fVSClear vsetsClearSpec fun x _ => x.2.totalCard + x.2.T.card + 1) :
    MeetsO w p f bipBaseClearSpec fun x _ => x.1.m + x.1.Δ + 1 := by
  obtain ⟨K1, hK1⟩ := hUn
  obtain ⟨K2, hK2⟩ := hCC
  obtain ⟨K3, hK3⟩ := hVS
  exact MeetsO.of_meets
    (bipBaseClear_meets (FUn := K1 * 1) (KCC := K2) (KVS := K3) hp hK1 hK2 hK3)
    ⟨K1 + K2 + 4 * K3 + 165, fun _ => by dsimp only; wr_nlinarith⟩

end Sec3

end Vizing
