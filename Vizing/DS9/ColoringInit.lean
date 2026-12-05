module

public import Vizing.DS9.ColoringInitParts
public import Vizing.DS9.ColoringClearDict
public import Vizing.DS.VertexSets

/-!
# Section 9 coloring data structure: `O(m' + κ)` initialization and zeroed teardown

Completes the `O(m' + κ)` initialization and `O(m' + κ)` zeroed teardown of `ColoringDS`
(`ds.tex`, Section 9) without ever scanning `V`:

* `colInitVSet`: populates any empty `VertexSets` instance (`missSet` in `colInit` or `cbarSet` in
  `uInit`) to `missVSetState cfg G χ` in `O(m')` time (`MeetsPriv`).
* `colInit`: composes `colInitEdges`, `colInitColors`, `colInitDict`, and `colInitVSet` to build
  `coloringDS` in `O(m' + κ)` oracle time.
* `colClear`: tears down `coloringDS` in `O(m' + κ)` oracle time, returning every memory region
  (including the `O(n)` arrays `degArr` and `addrMiss`) completely zeroed (`Assn.free`) without
  scanning `V`.
* `ColoringCfg.ofScratch` and `free_split_coloring`: contiguous `22 * m' + 4 * κ + 26`-word
  scratch layout for `ColoringDS`.

Departure from the paper: Section 9 (`ds.tex`) describes initializing vertex-indexed structures by
scanning all of `V`, which takes `O(n + m')` time and would cost `O(n Δ)` across the subproblems of
Lemma 10.4. Instead, `colInit` starts from zeroed vertex arrays (`degArr`, `addrMiss`) and scans
only the endpoints of the `m'` subgraph edges (with `colClear` zeroing back only touched entries),
keeping initialization and teardown in `O(m' + κ)` time. See `corrections/paper.md`, "Section 9,
initialization and isolated vertices".
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### `vsets` congruence on `T` -/

/-- Two `VSetState`s with the same touched set `T`, the same capacities on `T`, and the same color
sets everywhere have identical `vsets` assertions. -/
theorem vsets_congr_on_T {h : ℕ} {cfg : VSetCfg} {st₁ st₂ : VSetState}
    (hT : st₁.T = st₂.T) (hcap : ∀ u ∈ st₁.T, st₁.cap u = st₂.cap u) (hS : st₁.S = st₂.S) :
    vsets h cfg st₁ = vsets h cfg st₂ := by
  have hspan : ∀ ts : List ℕ, (∀ u ∈ ts, u ∈ st₁.T) → blockSpan st₁.cap ts = blockSpan st₂.cap ts := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons u us ih =>
      simp only [blockSpan_cons, hcap u (hts u (List.mem_cons_self ..)),
        ih (fun v hv => hts v (List.mem_cons_of_mem u hv))]
  unfold vsets
  congr 1; funext ts; congr 1; funext addr; congr 1; funext touched
  have hiff : VSetInv cfg st₁ ts addr touched ↔ VSetInv cfg st₂ ts addr touched := by
    constructor <;> intro hI
    · have htsT : ∀ u ∈ ts, u ∈ st₁.T := fun u hu => hI.mem_ts_iff.mp hu
      exact {
        poolBase_pos := hI.poolBase_pos, nodup := hI.nodup, toFinset := hI.toFinset.trans hT,
        lt_n := hI.lt_n, len_le := hI.len_le,
        span_le := by rw [← hspan ts htsT]; exact hI.span_le,
        subset_Icc := fun u hu c hc => by
          rw [← hcap u (htsT u hu)]; exact hI.subset_Icc u hu c (hS ▸ hc),
        untouched_empty := fun u hu => by rw [← hS]; exact hI.untouched_empty u (hT ▸ hu),
        addr_len := hI.addr_len, addr_zero := hI.addr_zero,
        addr_active := fun i hi => by
          rw [← hspan (ts.take i) (fun u hu => htsT u (List.mem_of_mem_take hu))]
          exact hI.addr_active i hi,
        touched_len := hI.touched_len, touched_active := hI.touched_active,
        touched_zero := hI.touched_zero }
    · have htsT : ∀ u ∈ ts, u ∈ st₁.T := fun u hu => hT ▸ (hI.mem_ts_iff.mp hu)
      exact {
        poolBase_pos := hI.poolBase_pos, nodup := hI.nodup, toFinset := hI.toFinset.trans hT.symm,
        lt_n := hI.lt_n, len_le := hI.len_le,
        span_le := by rw [hspan ts htsT]; exact hI.span_le,
        subset_Icc := fun u hu c hc => by
          rw [hcap u (htsT u hu)]; exact hI.subset_Icc u hu c (hS.symm ▸ hc),
        untouched_empty := fun u hu => by rw [hS]; exact hI.untouched_empty u (hT.symm ▸ hu),
        addr_len := hI.addr_len, addr_zero := hI.addr_zero,
        addr_active := fun i hi => by
          rw [hspan (ts.take i) (fun u hu => htsT u (List.mem_of_mem_take hu))]
          exact hI.addr_active i hi,
        touched_len := hI.touched_len, touched_active := hI.touched_active,
        touched_zero := hI.touched_zero }
  by_cases hI : VSetInv cfg st₁ ts addr touched
  · have hI₂ : VSetInv cfg st₂ ts addr touched := hiff.mp hI
    have htsT : ∀ u ∈ ts, u ∈ st₁.T := fun u hu => hI.mem_ts_iff.mp hu
    simp only [hI, hI₂, hspan ts htsT,
      vsetsBlocks_congr (fun u hu => hcap u (htsT u hu)) (fun u _ => congrFun hS u)]
  · have hI₂ : ¬ VSetInv cfg st₂ ts addr touched := fun h => hI (hiff.mpr h)
    simp only [hI, hI₂, mul_assoc]
    rw [Assn.pure_false_mul, Assn.pure_false_mul]

/-! ### `colInitVSet`: populate a `VertexSets` instance to `missVSetState cfg G χ` in `O(m')` time -/

/-- Populate an empty `VertexSets` instance `vsH` with `miss_χ(u) ∩ [cap(u)]` for all active
vertices `u` in `O(m')` time, never scanning `V`. Reused by both `colInit` (for `missSet`) and
`uInit` (for `cbarSet`). -/
wram_def colInitVSet (fTouch fFillAll fDel : ℕ) (cH, vsH) {
  m := mem[cH + 1]
  κ := mem[cH + 2]
  mode := mem[cH + 3]
  actLen := mem[cH + 4]
  uArr := mem[cH + 5]
  vArr := mem[cH + 6]
  degArr := mem[cH + 7]
  activeArr := mem[cH + 8]
  phiArr := mem[cH + 9]
  for i in 0 .. actLen {
    u := mem[activeArr + i]
    d := mem[degArr + u]
    if mode == 0 {
      cap := d + 1
    } else {
      cap := 2 * d
      if κ < cap {
        cap := κ
      }
    }
    r := fTouch(vsH, u, cap)
    r := fFillAll(vsH, u)
  }
  for j in 0 .. m {
    c := mem[phiArr + j]
    if 0 < c {
      u := mem[uArr + j]
      v := mem[vArr + j]
      r := fDel(vsH, u, c)
      r := fDel(vsH, v, c)
    }
  }
  return 0
}

/-- Specification of `colInitVSet`: populates `vsets vsH vsCfg VSetState.empty` into
`vsets vsH vsCfg (missVSetState cfg G χ)` in `O(m')` time. -/
def colInitVSetSpec (w : ℕ) :
    Spec (ColoringCfg × VSetCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (cfg, vsCfg, G, χ, uL, vL, degL, activeL, phiL, actLen) args => ⨆ (cH : ℕ) (vsH : ℕ),
    ⌜args = [cH, vsH] ∧
      vsCfg.n = cfg.n ∧ vsCfg.maxT = 2 * cfg.m ∧ vsCfg.poolCap = 12 * cfg.m ∧
      ColoringGraphInv cfg G uL vL degL activeL actLen ∧
      G.IsPartialColoring cfg.κ χ ∧ phiL.length = cfg.m ∧
      (∀ e < cfg.m, phiL.getD e 0 = (χ e).getD 0) ∧
      (∀ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤ cfg.κ) ∧
      ColoringWordOk w cfg⌝ *
    Assn.list cH (cfg.header actLen) *
    Assn.list cfg.uArr uL * Assn.list cfg.vArr vL *
    Assn.list cfg.degArr degL * Assn.list cfg.activeArr activeL *
    Assn.list cfg.phiArr phiL *
    vsets vsH vsCfg VSetState.empty
  post := fun (cfg, vsCfg, G, χ, uL, vL, degL, activeL, phiL, actLen) args v => ⨆ (cH : ℕ) (vsH : ℕ),
    ⌜args = [cH, vsH] ∧ v = 0⌝ *
    Assn.list cH (cfg.header actLen) *
    Assn.list cfg.uArr uL * Assn.list cfg.vArr vL *
    Assn.list cfg.degArr degL * Assn.list cfg.activeArr activeL *
    Assn.list cfg.phiArr phiL *
    vsets vsH vsCfg (missVSetState cfg G χ)

private def vsetFillPrefix (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (activeL : List ℕ) (i : ℕ) : VSetState where
  T := (activeL.take i).toFinset
  cap := fun u => if u ∈ (activeL.take i).toFinset then cfg.mode.cap cfg.κ (G.deg u) else 0
  S := fun u => if u ∈ (activeL.take i).toFinset then Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg u)) else ∅

private def vsetDelPrefix (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ)
    (j : ℕ) : VSetState where
  T := activeVerts G cfg.n
  cap := fun u => cfg.mode.cap cfg.κ (G.deg u)
  S := fun u => if u ∈ activeVerts G cfg.n then
    (Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg u))).filter fun c =>
      ∀ e < j, e ∈ G.edges → u ∈ G.ends e → χ e ≠ some c
    else ∅

private theorem vsetFillPrefix_zero (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (activeL : List ℕ) :
    vsetFillPrefix cfg G activeL 0 = VSetState.empty := by
  simp [vsetFillPrefix, VSetState.empty]

private theorem vsetFillPrefix_step {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {activeL : List ℕ} {actLen i : ℕ}
    (hnd : (activeL.take actLen).Nodup) (hi : i < actLen) (hlen : actLen ≤ activeL.length) :
    let u := activeL[i]'(by omega)
    vsetsFillAllState (vsetsTouchState (vsetFillPrefix cfg G activeL i) u (cfg.mode.cap cfg.κ (G.deg u))) u =
      vsetFillPrefix cfg G activeL (i + 1) := by
  intro u
  have htake : activeL.take (i + 1) = activeL.take i ++ [u] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
  have hnot_mem : u ∉ (activeL.take i).toFinset := by
    rw [List.mem_toFinset]
    have hnd' : (activeL.take (i + 1)).Nodup := by
      have : activeL.take (i + 1) = (activeL.take actLen).take (i + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [this]; exact hnd.take
    rw [htake, List.nodup_append] at hnd'
    intro hm
    exact hnd'.2.2 u hm u (List.mem_singleton_self u) rfl
  have hT_eq : insert u (activeL.take i).toFinset = (activeL.take (i + 1)).toFinset := by
    rw [htake, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
    ext x; simp [or_comm]
  simp only [vsetsTouchState, vsetsFillAllState, vsetFillPrefix, hnot_mem, ↓reduceIte, hT_eq]
  congr 1
  · funext x
    rw [← hT_eq]
    by_cases hxu : x = u
    · subst hxu; simp
    · simp [hxu]
  · funext x
    rw [← hT_eq]
    by_cases hxu : x = u
    · subst hxu; simp
    · simp [hxu]

private theorem vsetDelPrefix_step {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {j u v c : ℕ} (hE : G.edges = Finset.range cfg.m) (hj : j < cfg.m)
    (hu : u < cfg.n) (hv : v < cfg.n) (hend : G.ends j = s(u, v)) (hchi : χ j = some c) :
    vsetsDeleteState (vsetsDeleteState (vsetDelPrefix cfg G χ j) u c) v c =
      vsetDelPrefix cfg G χ (j + 1) := by
  have hjE : j ∈ G.edges := hE ▸ Finset.mem_range.mpr hj
  have huA : u ∈ activeVerts G cfg.n := mem_activeVerts_of_edge hjE (hend ▸ Sym2.mem_mk_left u v) hu
  have hvA : v ∈ activeVerts G cfg.n := mem_activeVerts_of_edge hjE (hend ▸ Sym2.mem_mk_right u v) hv
  unfold vsetsDeleteState vsetDelPrefix
  dsimp only
  simp only [huA, ↓reduceIte]
  congr 1; funext x
  by_cases hxA : x ∈ activeVerts G cfg.n
  · by_cases hxv : x = v
    · rcases hxv with rfl
      simp only [Function.update_self]
      have hvu : x ≠ u := (G.ne_of_ends_eq hjE hend).symm
      rw [Function.update_of_ne hvu]
      simp only [hxA, ↓reduceIte]
      ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hkc, hIcc, hprev⟩
        refine ⟨hIcc, fun e he heE hxe hce => ?_⟩
        by_cases hej : e = j
        · subst hej; exact hkc (Option.some.inj (hce.symm.trans hchi))
        · exact hprev e (by omega) heE hxe hce
      · rintro ⟨hIcc, hall⟩
        refine ⟨fun hkc => hall j (by omega) hjE (hend ▸ Sym2.mem_mk_right u x) (hkc ▸ hchi),
          hIcc, fun e he heE hxe hce => hall e (by omega) heE hxe hce⟩
    · rw [Function.update_of_ne hxv]
      by_cases hxu : x = u
      · rcases hxu with rfl
        simp only [Function.update_self, hxA, ↓reduceIte]
        ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hkc, hIcc, hprev⟩
          refine ⟨hIcc, fun e he heE hxe hce => ?_⟩
          by_cases hej : e = j
          · subst hej; exact hkc (Option.some.inj (hce.symm.trans hchi))
          · exact hprev e (by omega) heE hxe hce
        · rintro ⟨hIcc, hall⟩
          refine ⟨fun hkc => hall j (by omega) hjE (hend ▸ Sym2.mem_mk_left x v) (hkc ▸ hchi),
            hIcc, fun e he heE hxe hce => hall e (by omega) heE hxe hce⟩
      · rw [Function.update_of_ne hxu]
        simp only [hxA, ↓reduceIte]
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hIcc, hprev⟩
          refine ⟨hIcc, fun e he heE hxe hce => ?_⟩
          by_cases hej : e = j
          · subst hej; rw [hend, Sym2.mem_iff] at hxe
            rcases hxe with rfl | rfl <;> contradiction
          · exact hprev e (by omega) heE hxe hce
        · rintro ⟨hIcc, hall⟩
          exact ⟨hIcc, fun e he heE hxe hce => hall e (by omega) heE hxe hce⟩
  · have hxu : x ≠ u := fun h => hxA (h ▸ huA)
    have hxv : x ≠ v := fun h => hxA (h ▸ hvA)
    rw [Function.update_of_ne hxv, Function.update_of_ne hxu]
    simp only [hxA, ↓reduceIte]

private theorem vsetDelPrefix_step_none {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {j : ℕ} (hchi : χ j = none) :
    vsetDelPrefix cfg G χ j = vsetDelPrefix cfg G χ (j + 1) := by
  unfold vsetDelPrefix; congr 1; funext u
  by_cases hu : u ∈ activeVerts G cfg.n
  · simp only [hu, ↓reduceIte]
    ext c; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hIcc, hprev⟩
      refine ⟨hIcc, fun e he heE hue hce => ?_⟩
      by_cases hej : e = j
      · subst hej; rw [hchi] at hce; cases hce
      · exact hprev e (by omega) heE hue hce
    · rintro ⟨hIcc, hall⟩
      exact ⟨hIcc, fun e he heE hue hce => hall e (by omega) heE hue hce⟩
  · simp only [hu, ↓reduceIte]

private theorem vsetDelPrefix_full {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    (hE : G.edges = Finset.range cfg.m)
    (hcap_le : ∀ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤ cfg.κ) :
    vsetDelPrefix cfg G χ cfg.m = missVSetState cfg G χ := by
  unfold vsetDelPrefix missVSetState
  congr 1; funext u
  by_cases hu : u ∈ activeVerts G cfg.n
  · simp only [hu, ↓reduceIte]
    ext c
    simp only [Finset.mem_filter, Finset.mem_inter, EdgeGraph.mem_miss, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hc1, hc2⟩, hfree⟩
      refine ⟨⟨⟨hc1, le_trans hc2 (hcap_le u hu)⟩, fun e heE hue => ?_⟩, hc1, hc2⟩
      exact hfree e (Finset.mem_range.mp (hE ▸ heE)) heE hue
    · rintro ⟨⟨_, hmiss⟩, hc1, hc2⟩
      exact ⟨⟨hc1, hc2⟩, fun e _ heE hue => hmiss e heE hue⟩
  · simp only [hu, ↓reduceIte]

private def fillRemCost (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (activeL : List ℕ) (actLen i : ℕ) : ℕ :=
  ∑ u ∈ ((activeL.take actLen).drop i).toFinset, (45 * cfg.mode.cap cfg.κ (G.deg u) + 235)

theorem colInitVSet_meetsPriv {w : ℕ} {p : Program} {f fTouch fFillAll fDel : ℕ}
    (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some (colInitVSet fTouch fFillAll fDel))
    (hTouch : MeetsPriv w p fTouch (vsetsTouchSpec.withCost fun _ _ => 115))
    (hFillAll : MeetsPriv w p fFillAll (vsetsFillAllSpec.withCost fun x _ => 45 * x.2.1.cap x.2.2 + 65))
    (hDel : MeetsPriv w p fDel (vsetsDeleteSpec.withCost fun _ _ => 160)) :
    MeetsPriv w p f ((colInitVSetSpec w).withCost fun x _ => 1150 * x.1.m + 140) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hTouch' := hTouch isPriv
  have hFillAll' := hFillAll isPriv
  have hDel' := hDel isPriv
  sep_enter ⟨cfg, vsCfg, G, χ, uL, vL, degL, activeL, phiL, actLen0⟩ with
    hvn hvm hvp hG hproper hpl hpe hcap_le hW
  sep_words
  have hsum_pool : ∑ u ∈ activeVerts G cfg.n, (2 * cfg.mode.cap cfg.κ (G.deg u) + 2) ≤ 12 * cfg.m := by
    have := sum_missPool_le (G := G) (n := cfg.n) (mode := cfg.mode) (κ := cfg.κ)
      (fun e he v hv => by
        have he_lt := Finset.mem_range.mp (hG.edges_eq ▸ he)
        obtain ⟨hu, hv', hend⟩ := hG.ends_eq e he_lt
        rw [hend, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> assumption)
    rwa [hG.edges_eq, Finset.card_range] at this
  have hsum_cap : ∑ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤ 6 * cfg.m := by
    have h2 : 2 * ∑ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤
        ∑ u ∈ activeVerts G cfg.n, (2 * cfg.mode.cap cfg.κ (G.deg u) + 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
    omega
  have hcard_act : (activeVerts G cfg.n).card ≤ 2 * cfg.m := hG.actLen_eq ▸ hG.actLen_le
  have hfill0_le : fillRemCost cfg G activeL actLen0 0 ≤ 740 * cfg.m := by
    unfold fillRemCost
    rw [List.drop_zero, hG.active_toFinset, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul]
    omega
  sep_step; dsimp [ColoringCfg.header] at hm; subst hm
  sep_step; dsimp [ColoringCfg.header] at hκ; subst hκ
  sep_step; dsimp [ColoringCfg.header] at hmode; subst hmode
  sep_step; dsimp [ColoringCfg.header] at hactLen; subst hactLen
  sep_step; dsimp [ColoringCfg.header] at huArr; subst huArr
  sep_step; dsimp [ColoringCfg.header] at hvArr; subst hvArr
  sep_step; dsimp [ColoringCfg.header] at hdegArr; subst hdegArr
  sep_step; dsimp [ColoringCfg.header] at hactiveArr; subst hactiveArr
  sep_step; dsimp [ColoringCfg.header] at hphiArr; subst hphiArr
  rw [← vsetFillPrefix_zero cfg G activeL]
  have hal := hG.activeL_len; have hdl := hG.degL_len
  have hul := hG.uL_len; have hvl := hG.vL_len; have hle := hG.actLen_le
  -- Loop 1: touch & fillAll for each active vertex
  sep_for (fun i (s : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[cH, vsH, cfg.m, cfg.κ, cfg.mode.toNat, actLen, cfg.uArr, cfg.vArr, cfg.degArr,
        cfg.activeArr, cfg.phiArr, i, s.1, s.2.1, s.2.2.1, s.2.2.2, 0, 0, 0],
      (), i ≤ actLen,
      fillRemCost cfg G activeL actLen i + 390 * cfg.m + 40,
      [Assn.list cH (cfg.header actLen),
        Assn.list cfg.uArr uL, Assn.list cfg.vArr vL,
        Assn.list cfg.degArr degL, Assn.list cfg.activeArr activeL,
        Assn.list cfg.phiArr phiL,
        vsets vsH vsCfg (vsetFillPrefix cfg G activeL i)]⟩)
    with ⟨utmp, dtmp, captmp, rtmp⟩
  · -- Loop 1 body: vertex `u = activeL[i]`
    have hi_len : i < activeL.length := by wr_omega
    set u := activeL[i]'hi_len with hu_def
    have hu_mem_take : u ∈ activeL.take actLen := by
      have : u = (activeL.take actLen)[i]'(by simp [hal]; wr_omega) := by simp [hu_def]
      rw [this]; exact List.getElem_mem _
    have huA : u ∈ activeVerts G cfg.n := hG.active_toFinset ▸ List.mem_toFinset.mpr hu_mem_take
    have hu_lt : u < cfg.n := (mem_activeVerts.mp huA).1
    have hdu : degL[u]'(by wr_omega) = G.deg u := by
      have := hG.degL_eq u hu_lt; rwa [List.getD_eq_getElem degL 0 (by wr_omega)] at this
    have hdeg_le_m : G.deg u ≤ cfg.m := by
      calc G.deg u ≤ G.edges.card := Finset.card_filter_le _ _
        _ = cfg.m := by rw [hG.edges_eq, Finset.card_range]
    have hdrop : (activeL.take actLen).drop i = u :: (activeL.take actLen).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hal]; wr_omega)]; simp [hu_def]
    have hnot_tail : u ∉ (activeL.take actLen).drop (i + 1) := by
      have hnd' := hG.active_nodup.drop (i := i); rw [hdrop] at hnd'
      exact fun hm => (List.pairwise_cons.mp hnd').1 _ hm rfl
    have hrem_step : fillRemCost cfg G activeL actLen i =
        (45 * cfg.mode.cap cfg.κ (G.deg u) + 235) + fillRemCost cfg G activeL actLen (i + 1) := by
      unfold fillRemCost
      rw [hdrop, List.toFinset_cons, Finset.sum_insert (by rwa [List.mem_toFinset])]
    have hnot_pref : u ∉ (activeL.take i).toFinset := by
      rw [List.mem_toFinset]
      have hnd' : (activeL.take (i + 1)).Nodup := by
        have : activeL.take (i + 1) = (activeL.take actLen).take (i + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this]; exact hG.active_nodup.take
      have htake1 : activeL.take (i + 1) = activeL.take i ++ [u] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi_len]; rfl
      rw [htake1, List.nodup_append] at hnd'
      exact fun hm => hnd'.2.2 u hm u (List.mem_singleton_self u) rfl
    have hsub_act : insert u (activeL.take i).toFinset ⊆ activeVerts G cfg.n := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact huA
      · rw [← hG.active_toFinset, List.mem_toFinset]
        have hx' := List.mem_toFinset.mp hx
        have : activeL.take i = (activeL.take actLen).take i := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this] at hx'; exact List.mem_of_mem_take hx'
    have hcard_lt : (vsetFillPrefix cfg G activeL i).T.card < vsCfg.maxT := by
      dsimp only [vsetFillPrefix]
      have hss : (activeL.take i).toFinset ⊂ activeVerts G cfg.n :=
        Finset.ssubset_iff_of_subset (fun x hx => hsub_act (Finset.mem_insert_of_mem hx)) |>.mpr
          ⟨u, huA, hnot_pref⟩
      have := Finset.card_lt_card hss; rw [hvm]; omega
    have hpool_le : (vsetFillPrefix cfg G activeL i).poolUsed +
        (2 * cfg.mode.cap cfg.κ (G.deg u) + 2) ≤ vsCfg.poolCap := by
      rw [VSetState.poolUsed, hvp]
      have hcongr : ∑ x ∈ (activeL.take i).toFinset, (2 * (vsetFillPrefix cfg G activeL i).cap x + 2) =
          ∑ x ∈ (activeL.take i).toFinset, (2 * cfg.mode.cap cfg.κ (G.deg x) + 2) :=
        Finset.sum_congr rfl fun x hx => by simp only [vsetFillPrefix, hx, ↓reduceIte]
      calc (∑ x ∈ (activeL.take i).toFinset, (2 * (vsetFillPrefix cfg G activeL i).cap x + 2)) +
              (2 * cfg.mode.cap cfg.κ (G.deg u) + 2)
          = ∑ x ∈ insert u (activeL.take i).toFinset, (2 * cfg.mode.cap cfg.κ (G.deg x) + 2) := by
            rw [hcongr, Finset.sum_insert hnot_pref, add_comm]
        _ ≤ ∑ x ∈ activeVerts G cfg.n, (2 * cfg.mode.cap cfg.κ (G.deg x) + 2) :=
            Finset.sum_le_sum_of_subset hsub_act
        _ ≤ 12 * cfg.m := hsum_pool
    have htouch_cap : (vsetsTouchState (vsetFillPrefix cfg G activeL i) u (cfg.mode.cap cfg.κ (G.deg u))).cap u =
        cfg.mode.cap cfg.κ (G.deg u) := by
      simp only [vsetsTouchState, vsetFillPrefix, hnot_pref, ↓reduceIte, Function.update_self]
    have htouch_mem : u ∈ (vsetsTouchState (vsetFillPrefix cfg G activeL i) u (cfg.mode.cap cfg.κ (G.deg u))).T := by
      simp only [vsetsTouchState, vsetFillPrefix, hnot_pref, ↓reduceIte, Finset.mem_insert, true_or]
    have htouch_emp : (vsetsTouchState (vsetFillPrefix cfg G activeL i) u (cfg.mode.cap cfg.κ (G.deg u))).S u = ∅ := by
      simp only [vsetsTouchState, vsetFillPrefix, hnot_pref, ↓reduceIte]
    have hstep_eq := vsetFillPrefix_step (cfg := cfg) (G := G) hG.active_nodup hhi (by omega)
    have hdeg_lt_w : G.deg u + 1 < 2 ^ w := by have := hW.m_lt; wr_omega
    have h2deg_lt_w : 2 * G.deg u < 2 ^ w := by have := hW.m_lt; wr_omega
    sep_step; sep_step
    rw [hdu] at hd; subst hd
    sep_step
    · -- `mode == 0` (`.simple`)
      have hmode_s : cfg.mode = .simple := by cases h : cfg.mode <;> simp [h, PaletteMode.toNat] at hcond ⊢
      have hcap_eq : G.deg u + 1 = cfg.mode.cap cfg.κ (G.deg u) := by simp [hmode_s, PaletteMode.cap]
      sep_step; rw [hcap_eq] at hcap; subst hcap
      sep_step from (vsCfg, vsetFillPrefix cfg G activeL i)
      sep_step from (vsCfg, vsetsTouchState (vsetFillPrefix cfg G activeL i) u (cfg.mode.cap cfg.κ (G.deg u)), u)
    · -- `mode ≠ 0` (`.multi`)
      have hmode_m : cfg.mode = .multi := by cases h : cfg.mode <;> simp [h, PaletteMode.toNat] at hcond ⊢
      sep_step; sep_step; subst hcap
      sep_step
      · -- `κ < 2 * deg u`
        have hcap_eq : cfg.κ = cfg.mode.cap cfg.κ (G.deg u) := by
          simp only [hmode_m, PaletteMode.cap]; omega
        sep_step; rw [hcap_eq]
        sep_step from (vsCfg, vsetFillPrefix cfg G activeL i)
        sep_step from (vsCfg, vsetsTouchState (vsetFillPrefix cfg G activeL i) u (cfg.mode.cap cfg.κ (G.deg u)), u)
      · -- `2 * deg u ≤ κ`
        have hcap_eq : 2 * G.deg u = cfg.mode.cap cfg.κ (G.deg u) := by
          simp only [hmode_m, PaletteMode.cap]; omega
        sep_step; rw [hcap_eq]
        sep_step from (vsCfg, vsetFillPrefix cfg G activeL i)
        sep_step from (vsCfg, vsetsTouchState (vsetFillPrefix cfg G activeL i) u (cfg.mode.cap cfg.κ (G.deg u)), u)
  · -- Between Loop 1 and Loop 2: rewrite `vsetFillPrefix actLen` to `vsetDelPrefix 0`
    have hbridge : vsets vsH vsCfg (vsetFillPrefix cfg G activeL actLen) =
        vsets vsH vsCfg (vsetDelPrefix cfg G χ 0) := by
      refine vsets_congr_on_T hG.active_toFinset (fun u hu => ?_) ?_
      · dsimp only [vsetFillPrefix] at hu
        simp only [vsetFillPrefix, vsetDelPrefix, hu, ↓reduceIte]
      · funext u
        simp only [vsetFillPrefix, vsetDelPrefix, hG.active_toFinset]
        by_cases hu : u ∈ activeVerts G cfg.n
        · simp only [hu, ↓reduceIte]; ext c; simp
        · simp only [hu, ↓reduceIte]
    rw [hbridge]
    -- Loop 2: delete colored edge colors for `j = 0 .. m - 1`
    sep_for (fun j (s : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[cH, vsH, cfg.m, cfg.κ, cfg.mode.toNat, actLen, cfg.uArr, cfg.vArr, cfg.degArr,
          cfg.activeArr, cfg.phiArr, actLen, s.1, dtmp, captmp, s.2.1, j, s.2.2.1, s.2.2.2],
        (), j ≤ cfg.m,
        375 * (cfg.m - j) + 12,
        [Assn.list cH (cfg.header actLen),
          Assn.list cfg.uArr uL, Assn.list cfg.vArr vL,
          Assn.list cfg.degArr degL, Assn.list cfg.activeArr activeL,
          Assn.list cfg.phiArr phiL,
          vsets vsH vsCfg (vsetDelPrefix cfg G χ j)]⟩)
      with ⟨u2, r2, c2, v2⟩
    · -- Loop 2 body: edge `j`
      have hcj : phiL[j]'(by wr_omega) = (χ j).getD 0 := by
        have := hpe j hhi; rwa [List.getD_eq_getElem phiL 0 (by wr_omega)] at this
      sep_step; rw [hcj]
      sep_step
      · -- `0 < (χ j).getD 0`
        set cj := (χ j).getD 0 with hcj_def
        have hchi : χ j = some cj := by
          rcases Option.eq_none_or_eq_some (χ j) with h0 | ⟨c, hc⟩
          · simp [hcj_def, h0] at hcond
          · simp [hcj_def, hc]
        obtain ⟨hu_lt, hv_lt, hend_j⟩ := hG.ends_eq j hhi
        have hue : ∀ h, uL[j]'h = uL.getD j 0 := fun h => (List.getD_eq_getElem uL 0 h).symm
        have hve : ∀ h, vL[j]'h = vL.getD j 0 := fun h => (List.getD_eq_getElem vL 0 h).symm
        sep_step; sep_step
        simp only [hue, hve]
        sep_step from (vsCfg, vsetDelPrefix cfg G χ j)
        sep_step from (vsCfg, vsetsDeleteState (vsetDelPrefix cfg G χ j) (uL.getD j 0) cj)
        rw [vsetDelPrefix_step hG.edges_eq hhi hu_lt hv_lt hend_j hchi]
      · -- `(χ j).getD 0 = 0`
        have hchi_none : χ j = none := by
          rcases Option.eq_none_or_eq_some (χ j) with h0 | ⟨c, hc⟩
          · exact h0
          · have := (hproper.color_bounds (hG.edges_eq ▸ Finset.mem_range.mpr hhi) hc).1
            simp [hc] at hcond; omega
        rw [vsetDelPrefix_step_none (cfg := cfg) (G := G) hchi_none]
        sep_run
    · -- After Loop 2
      rw [vsetDelPrefix_full hG.edges_eq hcap_le]
      sep_run

/-! ### `colInit`: full `O(m' + κ)` `ColoringDS` initialization -/

/-- Initialize `ColoringDS` in `O(m' + κ)` oracle time from zeroed arrays (never scanning `V`)
using an already-open shared dictionary at `cfg.dictH` with no live tag-0 keys.
Assumes the 16-word header `cfg.header 0` is already written at `cH` and `cfg.missH` is already
initialized as an empty `VertexSets` (`vsetsInit`). -/
wram_def colInit (fInitEdges fInitColors fInitDict fInitVSet : ℕ)
    (cH, globalU, globalV, sub, colIn, cntBuf) {
  actLen := fInitEdges(cH, globalU, globalV, sub)
  r := fInitColors(cH, colIn, cntBuf)
  r := fInitDict(cH)
  missH := mem[cH + 14]
  r := fInitVSet(cH, missH)
  return 0
}

/-- Specification of `colInit`: builds `coloringDS w cH cfg G χ ds'` preserving all non-tag-0
entries (`DictPreservesNonPhi ds ds'`) and returns `cntBuf` zeroed (`Assn.free`), in `O(m' + κ)`
oracle time. Requires the shared dictionary to be in `colReadyState cfg.mode cfg.dictH cfg.dictK ds`
(implied by `dictCleanState cfg.dictH cfg.dictK ds`) with `16 * cfg.m ≤ cfg.dictK`. -/
def colInitSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cfg, G, χ, gU, gV, subL, colInL) args ds =>
    ⨆ (cH : ℕ) (globalU : ℕ) (globalV : ℕ) (sub : ℕ)
      (colIn : ℕ) (cntBuf : ℕ),
      ⌜args = [cH, globalU, globalV, sub, colIn, cntBuf] ∧
        1 ≤ cfg.m ∧ 1 ≤ cfg.κ ∧ G.edges = Finset.range cfg.m ∧
        G.IsPartialColoring cfg.κ χ ∧
        subL.length = cfg.m ∧ gU.length = gV.length ∧ colInL.length = cfg.m ∧
        (∀ e < cfg.m, subL.getD e 0 < gU.length ∧
          gU.getD (subL.getD e 0) 0 < cfg.n ∧
          gV.getD (subL.getD e 0) 0 < cfg.n ∧
          G.ends e = s(gU.getD (subL.getD e 0) 0, gV.getD (subL.getD e 0) 0) ∧
          colInL.getD e 0 = (χ e).getD 0) ∧
        (∀ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤ cfg.κ) ∧
        ColoringWordOk w cfg ∧
        16 * cfg.m ≤ cfg.dictK ∧
        colReadyState cfg.mode cfg.dictH cfg.dictK ds ∧
        DictColorsFit cfg.mode cfg.κ ds ∧
        DictKeysFit cfg.mode cfg.n ds⌝ *
      Assn.list cH (cfg.header 0) *
      Assn.free cfg.uArr cfg.m * Assn.free cfg.vArr cfg.m *
      Assn.free cfg.degArr cfg.n * Assn.free cfg.activeArr (2 * cfg.m) *
      Assn.free cfg.phiArr cfg.m *
      Assn.free cfg.ccHead (cfg.κ + 1) * Assn.free cfg.ccPrev cfg.m * Assn.free cfg.ccNext cfg.m *
      Assn.free cfg.ccBase (3 * cfg.κ + cfg.m + 4) *
      vsets cfg.missH cfg.missVSetCfg VSetState.empty *
      Assn.free cntBuf cfg.κ *
      Assn.list globalU gU * Assn.list globalV gV * Assn.list sub subL * Assn.list colIn colInL
  post := fun (cfg, G, χ, gU, gV, subL, colInL) args ds v ds' =>
    ⨆ (cH : ℕ) (globalU : ℕ) (globalV : ℕ) (sub : ℕ)
      (colIn : ℕ) (cntBuf : ℕ),
      ⌜args = [cH, globalU, globalV, sub, colIn, cntBuf] ∧ v = 0 ∧
        DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cfg G χ ds' *
      Assn.free cntBuf cfg.κ *
      Assn.list globalU gU * Assn.list globalV gV * Assn.list sub subL * Assn.list colIn colInL

/-- `O(m' + κ)` initialization of `ColoringDS` under the dictionary oracle (`ds.tex`, Section 9).

Departure from the paper: Starts from zeroed vertex arrays (`degArr`, `addrMiss`) and scans only
the active endpoints of the `m'` subgraph edges instead of scanning all of `V`, avoiding an
`O(n Δ)` overhead across the subproblems of Lemma 10.4. See `corrections/paper.md`, "Section 9,
initialization and isolated vertices". -/
theorem colInit_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fInitEdges fInitColors fInitDict fInitVSet : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colInit fInitEdges fInitColors fInitDict fInitVSet))
    (isPriv : ℕ → Bool)
    (hEdges : OMeets (rdictOracle w dp isPriv) w p fInitEdges
      (((colInitEdgesSpec w).withCost fun x _ => 170 * x.1.m + 60).toOSpec DictState))
    (hColors : OMeets (rdictOracle w dp isPriv) w p fInitColors
      (((colInitColorsSpec w).withCost fun x _ => 210 * x.1.m + 185 * x.1.κ + 350).toOSpec DictState))
    (hDict : OMeets (rdictOracle w dp isPriv) w p fInitDict
      ((colInitDictSpec w).withCost fun x _ => 65 * x.1.m + 55))
    (hVSet : OMeets (rdictOracle w dp isPriv) w p fInitVSet
      (((colInitVSetSpec w).withCost fun x _ => 1150 * x.1.m + 140).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colInitSpec w).withCost fun x _ => 1600 * x.1.m + 190 * x.1.κ + 660) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, gU, gV, subL, colInL⟩ with
    hm1 hκ1 hE hproper hsubL hgUV hcolL hends hcap_le hW hKm hready hfit hkfit
  obtain ⟨hopen, hK0, hempty0, htag2_0⟩ := hready
  sep_words
  have h2m_lt : 2 * cfg.m + 1 < 2 ^ w := by
    have := hW.pool_pos
    dsimp [ColoringCfg.missVSetCfg] at *
    wr_omega
  have hn_lt : cfg.n < 2 ^ w := by have := hW.key_lt; wr_omega
  have hends_edges : ∀ e < cfg.m, subL.getD e 0 < gU.length ∧
      gU.getD (subL.getD e 0) 0 < cfg.n ∧ gV.getD (subL.getD e 0) 0 < cfg.n ∧
      G.ends e = s(gU.getD (subL.getD e 0) 0, gV.getD (subL.getD e 0) 0) :=
    fun e he => ⟨(hends e he).1, (hends e he).2.1, (hends e he).2.2.1, (hends e he).2.2.2.1⟩
  have hcol_eq : ∀ e < cfg.m, colInL.getD e 0 = (χ e).getD 0 := fun e he => (hends e he).2.2.2.2
  sep_step from (cfg, G, gU, gV, subL)
  sep_step from (cfg, G, χ, colInL, actLen)
  have hG_inv : ColoringGraphInv cfg G uL vL degL activeL actLen := by assumption
  have hphi_len : phiL.length = cfg.m := by assumption
  have hphi_eq : ∀ e < cfg.m, phiL.getD e 0 = (χ e).getD 0 := by assumption
  have hends_dict : ∀ e < cfg.m, uL.getD e 0 < cfg.n ∧ vL.getD e 0 < cfg.n ∧
      G.ends e = s(uL.getD e 0, vL.getD e 0) ∧ phiL.getD e 0 = (χ e).getD 0 :=
    fun e he => ⟨(hG_inv.ends_eq e he).1, (hG_inv.ends_eq e he).2.1,
      (hG_inv.ends_eq e he).2.2, hphi_eq e he⟩
  have hul : uL.length = cfg.m := hG_inv.uL_len
  have hvl : vL.length = cfg.m := hG_inv.vL_len
  sep_step from (cfg, G, χ, uL, vL, phiL, actLen)
  have hphi_inv : PhiDictInv G χ ds_1 := by assumption
  have hpres_dict : DictPreservesNonPhi ds ds_1 := by assumption
  have hopen_1 : ds_1 (3, 0) = some cfg.dictH := hpres_dict.eq_dictHandle.trans hopen
  have hcap_1 : ds_1 (3, 1) = some cfg.dictK := hpres_dict.eq_dictCap.trans hK0
  have htag2_1 : cfg.mode = .simple → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds_1 k = none :=
    hpres_dict.preserves_tag2_empty htag2_0
  have hfit_1 : DictColorsFit cfg.mode cfg.κ ds_1 :=
    hpres_dict.preserves_dictColorsFit hfit
  have hkfit_1 : DictKeysFit cfg.mode cfg.n ds_1 :=
    hpres_dict.preserves_dictKeysFit hkfit
  sep_step; dsimp [ColoringCfg.header] at hmissH; subst hmissH
  sep_step from (cfg, cfg.missVSetCfg, G, χ, uL, vL, degL, activeL, phiL, actLen)
  sep_apply coloringDS_intro (w := w) (cH := cH) (ds := ds_1) hG_inv
    ⟨hproper, hphi_len, hphi_eq, hphi_inv, hopen_1, hcap_1, hKm, htag2_1, hfit_1, hkfit_1⟩ hW
  sep_run

/-! ### `colClear`: full `O(m' + κ)` zeroed teardown -/

/-- Tear down `ColoringDS` in `O(m' + κ)` oracle time, deleting all tag-0 (`φ'`) keys from the
shared dictionary (preserving tags `1`, `2`, and `3`) and returning every memory region (including
`degArr` and `addrMiss`) completely zeroed (`Assn.free`) without ever scanning `V`. -/
wram_def colClear (fVSetClear fDictDel fCCClear fZero fClearDeg : ℕ) (cH) {
  m := mem[cH + 1]
  uArr := mem[cH + 5]
  vArr := mem[cH + 6]
  phiArr := mem[cH + 9]
  D := mem[cH + 15]
  for j in 0 .. m {
    c := mem[phiArr + j]
    if 0 < c {
      u := mem[uArr + j]
      v := mem[vArr + j]
      ku := 4 * u
      kv := 4 * v
      r := fDictDel(D, ku, c)
      r := fDictDel(D, kv, c)
    }
  }
  κ := mem[cH + 2]
  ccHead := mem[cH + 10]
  ccPrev := mem[cH + 11]
  ccNext := mem[cH + 12]
  ccBase := mem[cH + 13]
  missH := mem[cH + 14]
  r := fVSetClear(missH)
  r := fCCClear(ccBase)
  r := fZero(ccHead, κ + 1)
  r := fZero(ccPrev, m)
  r := fZero(ccNext, m)
  r := fZero(phiArr, m)
  r := fZero(uArr, m)
  r := fZero(vArr, m)
  r := fClearDeg(cH)
  r := fZero(cH, 16)
  return 0
}

/-- Specification of `colClear`: returns every memory region owned by `coloringDS` completely
zeroed (`Assn.free`), removes all tag-0 keys from the shared dictionary, preserves all non-tag-0
keys (`DictPreservesNonPhi ds ds'`), and leaves the dictionary in
`colReadyState cfg.mode cfg.dictH cfg.dictK ds'`, in `O(m' + κ)` oracle time. -/
def colClearSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds => ⨆ (cH : ℕ),
    ⌜args = [cH]⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, _, _) args ds v ds' => ⨆ (cH : ℕ),
    ⌜args = [cH] ∧ v = 0 ∧
      DictPreservesNonPhi ds ds' ∧ colReadyState cfg.mode cfg.dictH cfg.dictK ds'⌝ *
    Assn.free cH 16 *
    Assn.free cfg.uArr cfg.m * Assn.free cfg.vArr cfg.m *
    Assn.free cfg.degArr cfg.n * Assn.free cfg.activeArr (2 * cfg.m) *
    Assn.free cfg.phiArr cfg.m *
    Assn.free cfg.ccHead (cfg.κ + 1) * Assn.free cfg.ccPrev cfg.m * Assn.free cfg.ccNext cfg.m *
    Assn.free cfg.ccBase (3 * cfg.κ + cfg.m + 4) *
    Assn.free cfg.missH 5 * Assn.free cfg.addrMiss cfg.n *
    Assn.free cfg.touchedMiss (2 * cfg.m) * Assn.free cfg.poolMiss (12 * cfg.m)

theorem colClear_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fVSetClear fCCClear fZero fClearDeg : ℕ}
    (hw : 16 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colClear fVSetClear dp.fDelete fCCClear fZero fClearDeg))
    (isPriv : ℕ → Bool)
    (hVSetClear : OMeets (rdictOracle w dp isPriv) w p fVSetClear
      ((vsetsClearSpec.withCost fun x _ => 55 * x.2.totalCard + 115 * x.2.T.card + 100).toOSpec DictState))
    (hCCClear : OMeets (rdictOracle w dp isPriv) w p fCCClear
      ((colorCountClearSpec.withCost fun x _ => 60 * x.1 + 30 * maxCount x.1 x.2.2 + 115).toOSpec DictState))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState))
    (hClearDeg : OMeets (rdictOracle w dp isPriv) w p fClearDeg
      ((colClearDegSpec.withCost fun x _ => 65 * x.1.m + 40).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colClearSpec w).withCost fun x _ => 865 * x.1.m + 100 * x.1.κ + 870) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ⟩
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hG : ColoringGraphInv cfg G uL vL degL activeL actLen := h
  have hS : ColoringStateInv cfg G χ phiL ds := h_1
  have hW : ColoringWordOk w cfg := h_2
  -- Bound `vsetsClear` and `colorCountClear` costs by `O(m' + κ)`:
  have hsum_pool : ∑ u ∈ activeVerts G cfg.n, (2 * cfg.mode.cap cfg.κ (G.deg u) + 2) ≤ 12 * cfg.m := by
    have := sum_missPool_le (G := G) (n := cfg.n) (mode := cfg.mode) (κ := cfg.κ)
      (fun e he v hv => by
        have he_lt := Finset.mem_range.mp (hG.edges_eq ▸ he)
        obtain ⟨hu, hv', hend⟩ := hG.ends_eq e he_lt
        rw [hend, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> assumption)
    rwa [hG.edges_eq, Finset.card_range] at this
  have htotal_le : (missVSetState cfg G χ).totalCard ≤ 6 * cfg.m := by
    unfold VSetState.totalCard missVSetState
    have h1 : ∀ u ∈ activeVerts G cfg.n,
        (if u ∈ activeVerts G cfg.n then
          G.miss cfg.κ χ u ∩ Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg u)) else ∅).card ≤
        cfg.mode.cap cfg.κ (G.deg u) := by
      intro u hu; simp only [hu, ↓reduceIte]
      calc (G.miss cfg.κ χ u ∩ Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg u))).card
          ≤ (Finset.Icc 1 (cfg.mode.cap cfg.κ (G.deg u))).card :=
            Finset.card_le_card Finset.inter_subset_right
        _ = cfg.mode.cap cfg.κ (G.deg u) := by simp
    have h2 : ∑ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤ 6 * cfg.m := by
      have : 2 * ∑ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤
          ∑ u ∈ activeVerts G cfg.n, (2 * cfg.mode.cap cfg.κ (G.deg u) + 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => by omega
      omega
    exact le_trans (Finset.sum_le_sum h1) h2
  have hT_le : (missVSetState cfg G χ).T.card ≤ 2 * cfg.m := by
    change (activeVerts G cfg.n).card ≤ 2 * cfg.m
    rw [← hG.actLen_eq]; exact hG.actLen_le
  have hmaxC_le : maxCount cfg.κ (colCountFn G χ) ≤ cfg.m := by
    refine maxCount_le_of_forall fun c _ => ?_
    simp only [colCountFn, EdgeGraph.colorCount]
    calc (G.colorClass χ (c + 1)).card ≤ G.edges.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = cfg.m := by rw [hG.edges_eq, Finset.card_range]
  have hul := hG.uL_len; have hvl := hG.vL_len; have hpl := hS.phiL_len
  have hκ1_lt : cfg.κ + 1 < 2 ^ w := hW.κ_lt
  sep_step; dsimp [ColoringCfg.header] at hm; subst hm
  sep_step; dsimp [ColoringCfg.header] at huArr; subst huArr
  sep_step; dsimp [ColoringCfg.header] at hvArr; subst hvArr
  sep_step; dsimp [ColoringCfg.header] at hphiArr; subst hphiArr
  sep_step; dsimp [ColoringCfg.header] at hD; subst hD
  have hds0 : ds = phiDictSuffix ds 0 := (phiDictSuffix_zero ds).symm
  sep_for (fun j (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[cH, cfg.m, cfg.uArr, cfg.vArr, cfg.phiArr, cfg.dictH,
        j, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, 0, 0, 0, 0, 0, 0],
      phiDictSuffix ds j, j ≤ cfg.m,
      50 * (cfg.m - j) + 800 * cfg.m + 100 * cfg.κ + 820,
      [Assn.list cH (cfg.header actLen),
        Assn.list cfg.uArr uL, Assn.list cfg.vArr vL,
        Assn.list cfg.degArr degL, Assn.list cfg.activeArr activeL,
        Assn.list cfg.phiArr phiL,
        dllBuckets cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ),
        colorCount cfg.ccBase cfg.κ cfg.m (colCountFn G χ),
        vsets cfg.missH cfg.missVSetCfg (missVSetState cfg G χ)]⟩)
    with ⟨c0, u0, v0, ku0, kv0, r0⟩
  · have hcj : phiL[j]'(by wr_omega) = (χ j).getD 0 := by
      have := hS.phiL_eq j hhi; rwa [List.getD_eq_getElem phiL 0 (by wr_omega)] at this
    sep_step; rw [hcj]
    sep_step
    · set cj := (χ j).getD 0 with hcj_def
      have hchi : χ j = some cj := by
        rcases Option.eq_none_or_eq_some (χ j) with h0 | ⟨c, hc⟩
        · simp [hcj_def, h0] at hcond
        · simp [hcj_def, hc]
      have hjE : j ∈ G.edges := hG.edges_eq ▸ Finset.mem_range.mpr hhi
      have hcj_le : cj ≤ cfg.κ := (hS.proper.color_bounds hjE hchi).2
      have hcj_lt : cj < 2 ^ w := by have := hW.κ_lt; wr_omega
      obtain ⟨hu_lt, hv_lt, hend_j⟩ := hG.ends_eq j hhi
      have hue : ∀ h, uL[j]'h = uL.getD j 0 := fun h => (List.getD_eq_getElem uL 0 h).symm
      have hve : ∀ h, vL[j]'h = vL.getD j 0 := fun h => (List.getD_eq_getElem vL 0 h).symm
      have h4u_lt : 4 * uL.getD j 0 < 2 ^ w := by have := hW.key_lt; wr_omega
      have h4v_lt : 4 * vL.getD j 0 < 2 ^ w := by have := hW.key_lt; wr_omega
      have hopen_j : phiDictSuffix ds j (3, 0) = some cfg.dictH := by
        rw [(phiDictSuffix_preserves ds j).eq_dictHandle]; exact hS.dictOpen
      have hopen_j' : Function.update (phiDictSuffix ds j) (keyPhi (uL.getD j 0) cj) none (3, 0) =
          some cfg.dictH := by
        rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp [keyPhi] at this; omega)]
        exact hopen_j
      sep_step; sep_step
      simp only [hue, hve]
      sep_step; sep_step
      sep_step from (cfg.dictH, 4 * uL.getD j 0, cj)
      sep_step from (cfg.dictH, 4 * vL.getD j 0, cj)
      have hstep := phiDictSuffix_step_some hS.proper hS.phiDict hjE hend_j hchi
      change Function.update (Function.update (phiDictSuffix ds j) (4 * uL.getD j 0, cj) none)
        (4 * vL.getD j 0, cj) none = phiDictSuffix ds (j + 1) at hstep
      exact h_4.trans hstep
    · have hchi_none : χ j = none := by
        rcases Option.eq_none_or_eq_some (χ j) with h0 | ⟨c, hc⟩
        · exact h0
        · have := (hS.proper.color_bounds (hG.edges_eq ▸ Finset.mem_range.mpr hhi) hc).1
          simp [hc] at hcond; omega
      rw [phiDictSuffix_step_none hS.phiDict hchi_none]
      sep_run
  · have hpres := phiDictSuffix_preserves ds cfg.m
    have hnone := phiDictSuffix_full hG.edges_eq hS.phiDict
    have hready' : colReadyState cfg.mode cfg.dictH cfg.dictK (phiDictSuffix ds cfg.m) :=
      ⟨hpres.eq_dictHandle.trans hS.dictOpen,
       hpres.eq_dictCap.trans hS.dictCap,
       hnone,
       hpres.preserves_tag2_empty hS.tag2_empty⟩
    -- Unpack `dllBuckets` into its three raw lists so `arrZero` can zero them:
    sep_apply dllBuckets_eq cfg.ccHead cfg.ccPrev cfg.ccNext (cfg.κ + 1) cfg.m (colBucket cfg.m χ)
    have hhl := h_3.head_len; have hpl_dll := h_3.prev_len; have hnl_dll := h_3.next_len
    sep_step; dsimp [ColoringCfg.header] at hκ; subst hκ
    sep_step; dsimp [ColoringCfg.header] at hccHead; subst hccHead
    sep_step; dsimp [ColoringCfg.header] at hccPrev; subst hccPrev
    sep_step; dsimp [ColoringCfg.header] at hccNext; subst hccNext
    sep_step; dsimp [ColoringCfg.header] at hccBase; subst hccBase
    sep_step; dsimp [ColoringCfg.header] at hmissH; subst hmissH
    sep_step from (cfg.missVSetCfg, missVSetState cfg G χ)
    sep_step from (cfg.κ, cfg.m, colCountFn G χ)
    sep_step from head
    sep_step from prev
    sep_step from next
    sep_step from phiL
    sep_step from uL
    sep_step from vL
    sep_step from (cfg, G, uL, vL, degL, activeL, actLen)
    sep_step from (cfg.header actLen)
    rw [hhl, hpl_dll, hnl_dll, hpl, hul, hvl, ColoringCfg.header_length]
    dsimp only [ColoringCfg.missVSetCfg]
    sep_run

/-! ### Contiguous linear-space scratch layout for `ColoringDS` -/

/-- Total scratch words (excluding the two reusable `O(n)` zeroed arrays `degArr` and `addrMiss`
and the dictionary `D`) needed by `ColoringDS`: `22 * m + 4 * κ + 26`. -/
def coloringScratchWords (m κ : ℕ) : ℕ := 22 * m + 4 * κ + 26

/-- Standard contiguous layout of `ColoringCfg` starting at `base` (with `cH = base`), taking
`coloringScratchWords m κ` words plus reusable `degArr` and `addrMiss`. -/
def ColoringCfg.ofScratch (base n m κ : ℕ) (mode : PaletteMode)
    (degArr addrMiss dictH dictK : ℕ) : ColoringCfg where
  n := n
  m := m
  κ := κ
  mode := mode
  uArr := base + 16
  vArr := base + 16 + m
  degArr := degArr
  activeArr := base + 16 + 2 * m
  phiArr := base + 16 + 4 * m
  ccHead := base + 16 + 5 * m
  ccPrev := base + 17 + 5 * m + κ
  ccNext := base + 17 + 6 * m + κ
  ccBase := base + 17 + 7 * m + κ
  missH := base + 21 + 8 * m + 4 * κ
  addrMiss := addrMiss
  touchedMiss := base + 26 + 8 * m + 4 * κ
  poolMiss := base + 26 + 10 * m + 4 * κ
  dictH := dictH
  dictK := dictK

/-- Split a contiguous zeroed block of `coloringScratchWords m κ` words at `base` into the exact
`Assn.free` regions of `ColoringCfg.ofScratch`. -/
theorem free_split_coloring (base n m κ : ℕ) (mode : PaletteMode)
    (degArr addrMiss dictH dictK : ℕ) :
    let cfg := ColoringCfg.ofScratch base n m κ mode degArr addrMiss dictH dictK
    Assn.free base (coloringScratchWords m κ) =
      Assn.free base 16 *
      Assn.free cfg.uArr m * Assn.free cfg.vArr m *
      Assn.free cfg.activeArr (2 * m) * Assn.free cfg.phiArr m *
      Assn.free cfg.ccHead (κ + 1) * Assn.free cfg.ccPrev m * Assn.free cfg.ccNext m *
      Assn.free cfg.ccBase (3 * κ + m + 4) *
      Assn.free cfg.missH 5 * Assn.free cfg.touchedMiss (2 * m) * Assn.free cfg.poolMiss (12 * m) := by
  intro cfg
  dsimp only [cfg, ColoringCfg.ofScratch, coloringScratchWords]
  have h1 : 22 * m + 4 * κ + 26 =
      16 + (m + (m + (2 * m + (m + ((κ + 1) + (m + (m + ((3 * κ + m + 4) +
      (5 + (2 * m + 12 * m)))))))))) := by omega
  rw [h1]
  repeat rw [Assn.free_add']
  simp only [mul_assoc]
  have ha1 : base + 16 + m + m = base + 16 + 2 * m := by omega
  have ha2 : base + 16 + 2 * m + 2 * m = base + 16 + 4 * m := by omega
  have ha3 : base + 16 + 4 * m + m = base + 16 + 5 * m := by omega
  have ha4 : base + 16 + 5 * m + (κ + 1) = base + 17 + 5 * m + κ := by omega
  have ha5 : base + 17 + 5 * m + κ + m = base + 17 + 6 * m + κ := by omega
  have ha6 : base + 17 + 6 * m + κ + m = base + 17 + 7 * m + κ := by omega
  have ha7 : base + 17 + 7 * m + κ + (3 * κ + m + 4) = base + 21 + 8 * m + 4 * κ := by omega
  have ha8 : base + 21 + 8 * m + 4 * κ + 5 = base + 26 + 8 * m + 4 * κ := by omega
  have ha9 : base + 26 + 8 * m + 4 * κ + 2 * m = base + 26 + 10 * m + 4 * κ := by omega
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9]

end Vizing.DS9