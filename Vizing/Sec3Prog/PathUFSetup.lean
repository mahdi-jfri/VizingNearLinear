module

public import Vizing.Sec3Prog.PathUFForStep

/-!
# `PathUF` setup and teardown: dense vertex mapping, `act`/`inc` init, and scratch clearing

Provides the linear-time setup and teardown procedures for the `for` loop of Algorithm 1
(Section 3) without ever scanning `0 .. n - 1`:

* `pathUFMapOneVert` and `pathUFMapVerts`: map the `K` global endpoint pairs `(eu[i], ev[i])` to
  dense local vertex IDs `0 .. V - 1` (`V ≤ min (2 * K) n`) using a reusable zeroed `vNode[0..n-1]`
  array in `O(K + 1)` steps, producing a `PathUFMap n m`.
* `pathUFUnmapVerts`: restores `vNode[0..n-1]` and `actVert[0..2K-1]` (plus `lu[0..K-1]`,
  `lv[0..K-1]`) to `Assn.free` in `O(V + K + 1)` steps.
* `pathUFInitActInc`: initializes `act[0..kPhi-1]` to `1` and `inc[0..V-1]` to the 1-based matching
  edge index for each vertex in `O(kPhi + 1)` steps.
* `pathUFForClear`: clears `pathUF`, `eb`, `act`, and `inc` back to `Assn.free` in
  `O(V + K + kPhi + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Reusable dense vertex-ID table (`VNodeInv`) -/

/-- Invariant for the reusable `vNode[0..n-1]` table and `actBuf[0..cap-1]` active-vertex buffer
with `V ≤ cap` active vertices. -/
structure VNodeInv (n cap V : ℕ) (vNode actBuf : List ℕ) : Prop where
  v_le_cap : V ≤ cap
  vNode_len : vNode.length = n
  actBuf_len : actBuf.length = cap
  nodup : (actBuf.take V).Nodup
  lt_n : ∀ u ∈ actBuf.take V, u < n
  vNode_active : ∀ x < V, vNode.getD (actBuf.getD x 0) 0 = x + 1
  vNode_zero : ∀ u < n, u ∉ actBuf.take V → vNode.getD u 0 = 0
  actBuf_tail_zero : ∀ x, V ≤ x → x < cap → actBuf.getD x 0 = 0

theorem VNodeInv.init (n cap : ℕ) :
    VNodeInv n cap 0 (List.replicate n 0) (List.replicate cap 0) where
  v_le_cap := Nat.zero_le _
  vNode_len := List.length_replicate
  actBuf_len := List.length_replicate
  nodup := by simp
  lt_n _ h := by simp at h
  vNode_active _ hx := absurd hx (Nat.not_lt_zero _)
  vNode_zero u hu _ := by simp [List.getD_eq_getElem?_getD, hu]
  actBuf_tail_zero x _ hx := by simp [List.getD_eq_getElem?_getD, hx]

theorem VNodeInv.take_length {n cap V : ℕ} {vNode actBuf : List ℕ}
    (hI : VNodeInv n cap V vNode actBuf) : (actBuf.take V).length = V := by
  rw [List.length_take, hI.actBuf_len]; exact Nat.min_eq_left hI.v_le_cap

theorem VNodeInv.v_le_n {n cap V : ℕ} {vNode actBuf : List ℕ}
    (hI : VNodeInv n cap V vNode actBuf) : V ≤ n := by
  have hsub : (actBuf.take V).toFinset ⊆ Finset.range n := fun u hu =>
    Finset.mem_range.mpr (hI.lt_n u (List.mem_toFinset.mp hu))
  calc V = (actBuf.take V).length := hI.take_length.symm
    _ = (actBuf.take V).toFinset.card := (List.toFinset_card_of_nodup hI.nodup).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

theorem VNodeInv.vNode_zero_iff {n cap V : ℕ} {vNode actBuf : List ℕ}
    (hI : VNodeInv n cap V vNode actBuf) {u : ℕ} (hu : u < n) :
    vNode.getD u 0 = 0 ↔ u ∉ actBuf.take V := by
  constructor
  · intro h0 hmem
    obtain ⟨x, hx, hux⟩ := List.getElem_of_mem hmem
    have hxV : x < V := by rw [hI.take_length] at hx; exact hx
    have hact_eq : actBuf.getD x 0 = u := by
      rw [List.getD_eq_getElem _ _ (by have := hI.actBuf_len; have := hI.v_le_cap; omega)]
      simpa [List.getElem_take] using hux
    have hpos := hI.vNode_active x hxV
    rw [hact_eq] at hpos; omega
  · exact hI.vNode_zero u hu

theorem VNodeInv.lookup_spec {n cap V : ℕ} {vNode actBuf : List ℕ}
    (hI : VNodeInv n cap V vNode actBuf) {u : ℕ} (hu : u < n) (hpos : 0 < vNode.getD u 0) :
    vNode.getD u 0 - 1 < V ∧ actBuf.getD (vNode.getD u 0 - 1) 0 = u := by
  have hmem : u ∈ actBuf.take V := by
    by_contra hnot
    have := hI.vNode_zero u hu hnot; omega
  obtain ⟨x, hx, hux⟩ := List.getElem_of_mem hmem
  have hxV : x < V := by rw [hI.take_length] at hx; exact hx
  have hact_eq : actBuf.getD x 0 = u := by
    rw [List.getD_eq_getElem _ _ (by have := hI.actBuf_len; have := hI.v_le_cap; omega)]
    simpa [List.getElem_take] using hux
  have hvn := hI.vNode_active x hxV
  rw [hact_eq] at hvn
  refine ⟨by omega, ?_⟩
  rw [show vNode.getD u 0 - 1 = x by omega]; exact hact_eq

theorem VNodeInv.insert_new {n cap V : ℕ} {vNode actBuf : List ℕ}
    (hI : VNodeInv n cap V vNode actBuf) {u : ℕ} (hu : u < n) (hnot : u ∉ actBuf.take V)
    (hVlt : V < cap) :
    VNodeInv n cap (V + 1) (vNode.set u (V + 1)) (actBuf.set V u) := by
  have htake : (actBuf.set V u).take (V + 1) = actBuf.take V ++ [u] := by
    refine List.ext_getElem (by
      rw [List.length_take, List.length_set, hI.actBuf_len, List.length_append, hI.take_length]
      simp; omega) fun i hi₁ hi₂ => ?_
    rw [List.length_take, List.length_set, hI.actBuf_len] at hi₁
    have hiV1 : i < V + 1 := by omega
    rw [List.getElem_take, List.getElem_set]
    by_cases hVi : V = i
    · subst hVi
      simp only [↓reduceIte, List.getElem_append_right (by rw [hI.take_length]),
        hI.take_length, Nat.sub_self, List.getElem_singleton]
    · have hiV : i < V := by omega
      simp only [hVi, ↓reduceIte, List.getElem_append_left (by rw [hI.take_length]; exact hiV),
        List.getElem_take]
  refine {
    v_le_cap := by omega
    vNode_len := by rw [List.length_set, hI.vNode_len]
    actBuf_len := by rw [List.length_set, hI.actBuf_len]
    nodup := by rw [htake, List.nodup_append]; exact ⟨hI.nodup, List.nodup_singleton u, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun heq => hnot (heq ▸ ha)⟩
    lt_n := fun w hw => by
      rw [htake, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hI.lt_n w hw
      · exact hu
    vNode_active := fun x hx => by
      rw [puf_getD_set, hI.vNode_len, puf_getD_set, hI.actBuf_len]
      by_cases hxV : x = V
      · subst hxV
        simp only [hVlt, and_self, ↓reduceIte, hu]
      · simp only [hxV, false_and, ↓reduceIte]
        have hxlt : x < V := by omega
        have hax_mem : actBuf.getD x 0 ∈ actBuf.take V := by
          rw [List.getD_eq_getElem _ _ (by have := hI.actBuf_len; omega)]
          have : (actBuf.take V)[x]'(by rw [hI.take_length]; exact hxlt) = actBuf[x]'(by have := hI.actBuf_len; omega) :=
            List.getElem_take
          rw [← this]; exact List.getElem_mem _
        have hne : actBuf.getD x 0 ≠ u := fun h => hnot (h ▸ hax_mem)
        simp only [hne, false_and, ↓reduceIte]
        exact hI.vNode_active x hxlt
    vNode_zero := fun w hw hnot' => by
      rw [htake, List.mem_append, List.mem_singleton, not_or] at hnot'
      rw [puf_getD_set, hI.vNode_len]
      simp only [hnot'.2, false_and, ↓reduceIte]
      exact hI.vNode_zero w hw hnot'.1
    actBuf_tail_zero := fun x hx1 hx2 => by
      rw [puf_getD_set, hI.actBuf_len]
      have hne : x ≠ V := by omega
      simp only [hne, false_and, ↓reduceIte]
      exact hI.actBuf_tail_zero x (by omega) hx2
  }

/-! ### Map one vertex (`pathUFMapOneVert`) and map all `K` edges (`pathUFMapVerts`) -/

wram_def pathUFMapOneVert (vNodeBase, actVertBase, V, u) {
  id := mem[vNodeBase + u]
  if id == 0 {
    mem[vNodeBase + u] := V + 1
    mem[actVertBase + V] := u
    return V + 1
  }
  return V
}

/-- Specification of `pathUFMapOneVert`: assigns `u` the next dense ID `V` if unseen, in `O(1)`
steps, maintaining `VNodeInv` and leaving `vNode[u] > 0`. -/
def pathUFMapOneVertSpec : Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (n, cap, V, u, vNode, actBuf) args =>
    ⨆ (vNodeBase : ℕ) (actVertBase : ℕ),
      ⌜args = [vNodeBase, actVertBase, V, u] ∧
        VNodeInv n cap V vNode actBuf ∧ u < n ∧ V < cap⌝ *
      Assn.list vNodeBase vNode * Assn.list actVertBase actBuf
  post := fun (n, cap, V, u, vNode, actBuf) args V' =>
    ⨆ (vNodeBase : ℕ) (actVertBase : ℕ) (vNode' : List ℕ) (actBuf' : List ℕ),
      ⌜args = [vNodeBase, actVertBase, V, u] ∧
        VNodeInv n cap V' vNode' actBuf' ∧
        V ≤ V' ∧ V' ≤ V + 1 ∧
        0 < vNode'.getD u 0 ∧
        (∀ x < V, actBuf'.getD x 0 = actBuf.getD x 0) ∧
        (∀ w < n, 0 < vNode.getD w 0 → vNode'.getD w 0 = vNode.getD w 0)⌝ *
      Assn.list vNodeBase vNode' * Assn.list actVertBase actBuf'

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

theorem pathUFMapOneVert_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pathUFMapOneVert) :
    Meets w p f (pathUFMapOneVertSpec.withCost fun _ _ => 35) := by
  sep_enter ⟨n, cap, V, u, vNode, actBuf⟩ with hInv hu hVlt
  sep_words
  have hvnL : vNode.length = n := hInv.vNode_len
  have habL : actBuf.length = cap := hInv.actBuf_len
  apply SE.words; intro _ hW
  have hV_lt_w : V + 1 < 2 ^ w := by
    have hwf := wordFact_list_mul_lt (w := w) (a := vNodeBase) (b := actVertBase)
      (l₁ := vNode) (l₂ := actBuf) (by omega) (by omega)
    have hcap_lt : actBuf.length < 2 ^ w :=
      hW _ (by simpa [List.prod_cons, mul_one] using hwf)
    omega
  sep_run
  · -- `vNode[u] = 0`: insert new vertex `u` at `V`
    have hu0 : vNode.getD u 0 = 0 := by rwa [List.getD_eq_getElem _ _ (by wr_omega)]
    have hnot : u ∉ actBuf.take V := (hInv.vNode_zero_iff hu).mp hu0
    exact hInv.insert_new hu hnot hVlt
  · rw [puf_getD_set, hvnL]; simp [hu]
  · intro z hz hpos
    have hu0 : vNode.getD u 0 = 0 := by rwa [List.getD_eq_getElem _ _ (by wr_omega)]
    rw [puf_getD_set, hvnL]
    have hne : z ≠ u := fun h => by subst h; omega
    simp [hne]

theorem pathUFMapOneVert_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pathUFMapOneVert) :
    MeetsO w p f pathUFMapOneVertSpec fun _ _ => 1 :=
  MeetsO.of_meets (pathUFMapOneVert_meets hp) ⟨35, fun _ => by simp⟩

wram_def pathUFMapVerts (fMapOne : ℕ) (euBase, evBase, K, vNodeBase, actVertBase, luBase, lvBase) {
  V := 0
  for i in 0 .. K {
    u := mem[euBase + i]
    V := fMapOne(vNodeBase, actVertBase, V, u)
    idU := mem[vNodeBase + u]
    mem[luBase + i] := idU - 1
    v := mem[evBase + i]
    V := fMapOne(vNodeBase, actVertBase, V, v)
    idV := mem[vNodeBase + v]
    mem[lvBase + i] := idV - 1
  }
  return V
}

/-- Specification of `pathUFMapVerts`: maps `K` endpoint pairs `(eu[i], ev[i])` (`< n`) to dense
local IDs `0 .. V - 1` (`V ≤ 2 * K`) in `O(K + 1)` steps without scanning `0 .. n - 1`. -/
def pathUFMapVertsSpec : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (n, K, eu, ev) args =>
    ⨆ (euBase : ℕ) (evBase : ℕ) (vNodeBase : ℕ) (actVertBase : ℕ) (luBase : ℕ) (lvBase : ℕ),
      ⌜args = [euBase, evBase, K, vNodeBase, actVertBase, luBase, lvBase] ∧
        eu.length = K ∧ ev.length = K ∧
        (∀ i < K, eu.getD i 0 < n ∧ ev.getD i 0 < n)⌝ *
      Assn.list euBase eu * Assn.list evBase ev *
      Assn.free vNodeBase n * Assn.free actVertBase (2 * K) *
      Assn.free luBase K * Assn.free lvBase K
  post := fun (n, K, eu, ev) args V =>
    ⨆ (euBase : ℕ) (evBase : ℕ) (vNodeBase : ℕ) (actVertBase : ℕ) (luBase : ℕ) (lvBase : ℕ)
      (vNode : List ℕ) (actBuf : List ℕ) (lu : List ℕ) (lv : List ℕ),
      ⌜args = [euBase, evBase, K, vNodeBase, actVertBase, luBase, lvBase] ∧
        VNodeInv n (2 * K) V vNode actBuf ∧
        lu.length = K ∧ lv.length = K ∧
        (∀ i < K, lu.getD i 0 < V ∧ lv.getD i 0 < V ∧
          actBuf.getD (lu.getD i 0) 0 = eu.getD i 0 ∧
          actBuf.getD (lv.getD i 0) 0 = ev.getD i 0)⌝ *
      Assn.list euBase eu * Assn.list evBase ev *
      Assn.list vNodeBase vNode * Assn.list actVertBase actBuf *
      Assn.list luBase lu * Assn.list lvBase lv

theorem pathUFMapVerts_meets {w : ℕ} {p : Program} {f fMapOne : ℕ} {FOne : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFMapVerts fMapOne))
    (hOne : Meets w p fMapOne (pathUFMapOneVertSpec.withCost fun _ _ => FOne)) :
    Meets w p f (pathUFMapVertsSpec.withCost fun x _ => x.2.1 * (2 * FOne + 70) + 35) := by
  sep_enter ⟨n, K, eu, ev⟩ with heuL hevL hlt
  sep_words
  sep_step
  dsimp only [Assn.free]
  sep_for (fun i (s : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[euBase, evBase, K, vNodeBase, actVertBase, luBase, lvBase, s.1, i,
      s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2],
     i ≤ K ∧ s.1 ≤ 2 * i ∧ VNodeInv n (2 * K) s.1 s.2.1 s.2.2.1 ∧
       s.2.2.2.1.length = K ∧ s.2.2.2.2.1.length = K ∧
       (∀ j < i, s.2.2.2.1.getD j 0 < s.1 ∧ s.2.2.2.2.1.getD j 0 < s.1 ∧
         s.2.2.1.getD (s.2.2.2.1.getD j 0) 0 = eu.getD j 0 ∧
         s.2.2.1.getD (s.2.2.2.2.1.getD j 0) 0 = ev.getD j 0),
     (K - i) * (2 * FOne + 60) + 10,
     [Assn.list euBase eu, Assn.list evBase ev,
      Assn.list vNodeBase s.2.1, Assn.list actVertBase s.2.2.1,
      Assn.list luBase s.2.2.2.1, Assn.list lvBase s.2.2.2.2.1]⟩)
    with ⟨V, vNode, actBuf, lu, lv, u_cur, idU_cur, v_cur, idV_cur⟩
  · have hu_eq : eu[i]'(by wr_omega) = eu.getD i 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hv_eq : ev[i]'(by wr_omega) = ev.getD i 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hu_lt : eu[i]'(by wr_omega) < n := by rw [hu_eq]; exact (hlt i hhi).1
    have hv_lt : ev[i]'(by wr_omega) < n := by rw [hv_eq]; exact (hlt i hhi).2
    have hvnL : vNode.length = n := hinv_2.vNode_len
    sep_step; sep_step with hVN1 hV1lo hV1hi hposU hact1 hvn1
    have hvnL1 : vNode'.length = n := hVN1.vNode_len
    sep_step; sep_step; sep_step; sep_step with hVN2 hV2lo hV2hi hposV hact2 hvn2
    have hvnL2 : vNode'_1.length = n := hVN2.vNode_len
    sep_run
    · intro j hj
      rw [puf_getD_set, hinv_3, puf_getD_set, hinv_4]
      by_cases hji : j = i
      · subst j
        simp only [hhi, and_self, ↓reduceIte]
        have hspecU := hVN1.lookup_spec hu_lt hposU
        have hspecV := hVN2.lookup_spec hv_lt hposV
        rw [List.getD_eq_getElem vNode' 0 (by wr_omega)] at hspecU
        rw [List.getD_eq_getElem vNode'_1 0 (by wr_omega)] at hspecV
        refine ⟨by omega, by rw [hidV]; exact hspecV.1, ?_, ?_⟩
        · rw [hidU, hact2 _ hspecU.1, hspecU.2, hu_eq]
        · rw [hidV, hspecV.2, hv_eq]
      · simp only [hji, false_and, ↓reduceIte]
        have hjlt : j < i := by omega
        obtain ⟨h1, h2, h3, h4⟩ := hinv_5 j hjlt
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [hact2 _ (by omega), hact1 _ h1, h3]
        · rw [hact2 _ (by omega), hact1 _ h2, h4]
  · sep_run
  · exact VNodeInv.init n (2 * K)

theorem pathUFMapVerts_meetsO {w : ℕ} {p : Program} {f fMapOne : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFMapVerts fMapOne))
    (hOne : MeetsO w p fMapOne pathUFMapOneVertSpec fun _ _ => 1) :
    MeetsO w p f pathUFMapVertsSpec fun x _ => x.2.1 + 1 := by
  obtain ⟨K₁, hK₁⟩ := hOne
  exact MeetsO.of_meets (pathUFMapVerts_meets (FOne := K₁ * 1) hw hp hK₁)
    ⟨2 * K₁ + 105, fun _ => by dsimp only; wr_nlinarith⟩

/-- Build a `PathUFMap n m` directly from the postcondition of `pathUFMapVerts` whenever the
endpoint lists `(eu, ev)` come from `K` distinct edges `edgeId` of `G`. -/
def pathUFMapOfMapped {n m K V : ℕ} (edgeId : List ℕ) (actBuf lu lv : List ℕ)
    {vNode : List ℕ} (hVN : VNodeInv n (2 * K) V vNode actBuf)
    (heIdL : edgeId.length = K) (heIdLt : ∀ e ∈ edgeId, e < m) (heIdNd : edgeId.Nodup)
    (hluL : lu.length = K) (hlvL : lv.length = K)
    (hluLt : ∀ i < K, lu.getD i 0 < V) (hlvLt : ∀ i < K, lv.getD i 0 < V) :
    PathUFMap n m where
  V := V
  K := K
  actVert := actBuf.take V
  actVert_len := hVN.take_length
  actVert_lt := hVN.lt_n
  actVert_nodup := hVN.nodup
  edgeId := edgeId
  edgeId_len := heIdL
  edgeId_lt := heIdLt
  edgeId_nodup := heIdNd
  edgeLU := lu
  edgeLV := lv
  edgeLU_len := hluL
  edgeLV_len := hlvL
  edgeLU_lt := hluLt
  edgeLV_lt := hlvLt

/-! ### Restore `vNode`, `actBuf`, `lu`, `lv` to `Assn.free` (`pathUFUnmapVerts`) -/

wram_def pathUFUnmapVerts (vNodeBase, actVertBase, luBase, lvBase, V, K) {
  for x in 0 .. V {
    u := mem[actVertBase + x]
    mem[vNodeBase + u] := 0
    mem[actVertBase + x] := 0
  }
  for i in 0 .. K {
    mem[luBase + i] := 0
    mem[lvBase + i] := 0
  }
  return 0
}

/-- Specification of `pathUFUnmapVerts`: returns `vNode`, `actBuf`, `lu`, `lv` completely zeroed
(`Assn.free`) in `O(V + K + 1)` steps without scanning `0 .. n - 1`. -/
def pathUFUnmapVertsSpec : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, V, K, vNode, actBuf, lu, lv) args =>
    ⨆ (vNodeBase : ℕ) (actVertBase : ℕ) (luBase : ℕ) (lvBase : ℕ),
      ⌜args = [vNodeBase, actVertBase, luBase, lvBase, V, K] ∧
        VNodeInv n (2 * K) V vNode actBuf ∧ lu.length = K ∧ lv.length = K⌝ *
      Assn.list vNodeBase vNode * Assn.list actVertBase actBuf *
      Assn.list luBase lu * Assn.list lvBase lv
  post := fun (n, V, K, _, _, _, _) args v =>
    ⨆ (vNodeBase : ℕ) (actVertBase : ℕ) (luBase : ℕ) (lvBase : ℕ),
      ⌜args = [vNodeBase, actVertBase, luBase, lvBase, V, K] ∧ v = 0⌝ *
      Assn.free vNodeBase n * Assn.free actVertBase (2 * K) *
      Assn.free luBase K * Assn.free lvBase K

theorem pathUFUnmapVerts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFUnmapVerts) :
    Meets w p f (pathUFUnmapVertsSpec.withCost fun x _ => 40 * x.2.1 + 35 * x.2.2.1 + 60) := by
  sep_enter ⟨n, V, K, vNode, actBuf, lu, lv⟩ with hInv hluL hlvL
  sep_words
  have hVcap : V ≤ 2 * K := hInv.v_le_cap
  have hvnL : vNode.length = n := hInv.vNode_len
  have habL : actBuf.length = 2 * K := hInv.actBuf_len
  sep_for (fun x (s : List ℕ × List ℕ × ℕ) =>
    ⟨[vNodeBase, actVertBase, luBase, lvBase, V, K, x, s.2.2, 0],
     x ≤ V ∧ s.1.length = n ∧ s.2.1.length = 2 * K ∧
       (∀ j < 2 * K, (j < x ∨ V ≤ j) → s.2.1.getD j 0 = 0) ∧
       (∀ j, x ≤ j → j < V → s.2.1.getD j 0 = actBuf.getD j 0) ∧
       (∀ u < n, (∀ j, x ≤ j → j < V → actBuf.getD j 0 ≠ u) → s.1.getD u 0 = 0),
     (V - x) * 30 + 35 * K + 45,
     [Assn.list vNodeBase s.1, Assn.list actVertBase s.2.1,
      Assn.list luBase lu, Assn.list lvBase lv]⟩)
    with ⟨vnCur, abCur, u_cur⟩
  · have hu_eq : abCur[x]'(by wr_omega) = actBuf.getD x 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hinv_4 x le_rfl hhi
    have hu_mem : actBuf.getD x 0 ∈ actBuf.take V := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have h1 : (actBuf.take V)[x]'(by rw [hInv.take_length]; exact hhi) = actBuf[x]'(by wr_omega) :=
        List.getElem_take
      rw [← h1]; exact List.getElem_mem _
    have hu_lt : abCur[x]'(by wr_omega) < n := by rw [hu_eq]; exact hInv.lt_n _ hu_mem
    sep_run
    · intro j hj hrange
      rw [puf_getD_set, hinv_2]
      by_cases hjx : j = x
      · subst j; simp [show x < 2 * K by omega]
      · simp only [hjx, false_and, ↓reduceIte]
        exact hinv_3 j hj (by omega)
    · intro j hj1 hj2
      rw [puf_getD_set, hinv_2]
      simp only [show j ≠ x by omega, false_and, ↓reduceIte]
      exact hinv_4 j (by omega) hj2
    · intro u hu hnot
      rw [puf_getD_set, hinv_1]
      by_cases hux : u = abCur[x]'(by wr_omega)
      · subst hux; simp [hu_lt]
      · simp only [hux, false_and, ↓reduceIte]
        refine hinv_5 u hu fun j hj1 hj2 => ?_
        by_cases hjx : j = x
        · subst hjx; rw [← hu_eq]; exact Ne.symm hux
        · exact hnot j (by omega) hj2
  · have hvn_zero : vnCur = List.replicate n 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_1, fun a ha => by
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hu]
        exact hinv_5 u (by omega) (fun j hj1 hj2 => by omega)⟩
    have hab_zero : abCur = List.replicate (2 * K) 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_2, fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ hj]
        exact hinv_3 j (by omega) (by omega)⟩
    sep_for (fun i (s : List ℕ × List ℕ) =>
      ⟨[vNodeBase, actVertBase, luBase, lvBase, V, K, V, u_cur, i],
       i ≤ K ∧ s.1.length = K ∧ s.2.length = K ∧
         (∀ j < i, s.1.getD j 0 = 0 ∧ s.2.getD j 0 = 0),
       (K - i) * 25 + 15,
       [Assn.list vNodeBase vnCur, Assn.list actVertBase abCur,
        Assn.list luBase s.1, Assn.list lvBase s.2]⟩)
      with ⟨luCur, lvCur⟩
    · sep_run
      intro j hj
      rw [puf_getD_set, hinv_6_1, puf_getD_set, hinv_6_2]
      by_cases hji : j = i
      · subst j; simp [hhi]
      · simp only [hji, false_and, ↓reduceIte]; exact hinv_6_3 j (by omega)
    · have hlu_zero : luCur = List.replicate K 0 :=
        List.eq_replicate_iff.mpr ⟨hinv_6_1, fun a ha => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
          rw [← List.getD_eq_getElem _ _ hj]; exact (hinv_6_3 j (by omega)).1⟩
      have hlv_zero : lvCur = List.replicate K 0 :=
        List.eq_replicate_iff.mpr ⟨hinv_6_2, fun a ha => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
          rw [← List.getD_eq_getElem _ _ hj]; exact (hinv_6_3 j (by omega)).2⟩
      rw [hvn_zero, hab_zero, hlu_zero, hlv_zero]
      dsimp only [Assn.free]
      sep_run
  · intro j hj hrange; exact hInv.actBuf_tail_zero j (by omega) hj
  · intro u hu hnot
    refine hInv.vNode_zero u hu fun hmem => ?_
    obtain ⟨j, hj, huj⟩ := List.getElem_of_mem hmem
    have hjV : j < V := by rw [hInv.take_length] at hj; exact hj
    have hact_eq : actBuf.getD j 0 = u := by
      rw [List.getD_eq_getElem _ _ (by omega)]; simpa [List.getElem_take] using huj
    exact hnot j (Nat.zero_le _) hjV hact_eq

theorem pathUFUnmapVerts_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFUnmapVerts) :
    MeetsO w p f pathUFUnmapVertsSpec fun x _ => x.2.1 + x.2.2.1 + 1 :=
  MeetsO.of_meets (pathUFUnmapVerts_meets hw hp) ⟨60, fun _ => by dsimp only; wr_omega⟩

/-! ### Initialize `act` and `inc` for the `for` loop (`pathUFInitActInc`) -/

wram_def pathUFInitActInc (luBase, lvBase, actBase, incBase, kAB, kPhi) {
  for j in 0 .. kPhi {
    mem[actBase + j] := 1
    lu := mem[luBase + (kAB + j)]
    lv := mem[lvBase + (kAB + j)]
    mem[incBase + lu] := j + 1
    mem[incBase + lv] := j + 1
  }
  return 0
}

/-- Specification of `pathUFInitActInc`: initializes `act[0..kPhi-1]` to `1` and `inc[0..V-1]`
to the 1-based matching edge index in `O(kPhi + 1)` steps. -/
def pathUFInitActIncSpec {n m : ℕ} :
    Spec (PathUFMap n m × EdgeGraph (Fin n) (Fin m) × Finset (Fin m) × ℕ × ℕ) where
  pre := fun (M, G, Φ₀, kAB, kPhi) args =>
    ⨆ (luBase : ℕ) (lvBase : ℕ) (actBase : ℕ) (incBase : ℕ),
      ⌜args = [luBase, lvBase, actBase, incBase, kAB, kPhi] ∧
        M.MatchesGraph G ∧ G.IsMatching Φ₀ ∧ kAB + kPhi = M.K ∧
        (∀ j < kPhi, ∀ hK : kAB + j < M.K, M.globE (kAB + j) hK ∈ Φ₀)⌝ *
      Assn.list luBase M.edgeLU * Assn.list lvBase M.edgeLV *
      Assn.free actBase kPhi * Assn.free incBase M.V
  post := fun (M, G, _, kAB, kPhi) args v =>
    ⨆ (luBase : ℕ) (lvBase : ℕ) (actBase : ℕ) (incBase : ℕ) (inc : List ℕ),
      ⌜args = [luBase, lvBase, actBase, incBase, kAB, kPhi] ∧ v = 0 ∧
        inc.length = M.V ∧
        (∀ x (hx : x < M.V),
          (inc.getD x 0 = 0 → ∀ j < kPhi, ∀ hK : kAB + j < M.K,
            M.globV x hx ∉ G.ends (M.globE (kAB + j) hK)) ∧
          (∀ b, inc.getD x 0 = b + 1 →
            b < kPhi ∧ ∀ hK : kAB + b < M.K, M.globV x hx ∈ G.ends (M.globE (kAB + b) hK)))⌝ *
      Assn.list luBase M.edgeLU * Assn.list lvBase M.edgeLV *
      Assn.list actBase (List.replicate kPhi 1) * Assn.list incBase inc

theorem pathUFInitActInc_meets {n m : ℕ} {w : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFInitActInc) :
    Meets w p f (pathUFInitActIncSpec (n := n) (m := m) |>.withCost fun x _ =>
      55 * x.2.2.2.2 + 30) := by
  sep_enter ⟨M, G, Φ₀, kAB, kPhi⟩ with hMG hmatch hsum hphiMem
  sep_words
  have hlul : M.edgeLU.length = M.K := M.edgeLU_len
  have hlvl : M.edgeLV.length = M.K := M.edgeLV_len
  dsimp only [Assn.free]
  sep_for (fun j (s : List ℕ × List ℕ × ℕ × ℕ) =>
    ⟨[luBase, lvBase, actBase, incBase, kAB, kPhi, j, s.2.2.1, s.2.2.2],
     j ≤ kPhi ∧ s.1.length = kPhi ∧ s.2.1.length = M.V ∧
       (∀ t < j, s.1.getD t 0 = 1) ∧
       (∀ x (hx : x < M.V),
         (s.2.1.getD x 0 = 0 → ∀ t < j, ∀ hK : kAB + t < M.K,
           M.globV x hx ∉ G.ends (M.globE (kAB + t) hK)) ∧
         (∀ b, s.2.1.getD x 0 = b + 1 →
           b < j ∧ ∀ hK : kAB + b < M.K, M.globV x hx ∈ G.ends (M.globE (kAB + b) hK))),
     (kPhi - j) * 45 + 15,
     [Assn.list luBase M.edgeLU, Assn.list lvBase M.edgeLV,
      Assn.list actBase s.1, Assn.list incBase s.2.1]⟩)
    with ⟨actCur, incCur, lu_cur, lv_cur⟩
  · have hK : kAB + j < M.K := by wr_omega
    have hlu_eq : M.edgeLU[kAB + j]'(by wr_omega) = M.edgeLU.getD (kAB + j) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hlv_eq : M.edgeLV[kAB + j]'(by wr_omega) = M.edgeLV.getD (kAB + j) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hlu_lt : M.edgeLU[kAB + j]'(by wr_omega) < M.V := by rw [hlu_eq]; exact M.edgeLU_lt _ hK
    have hlv_lt : M.edgeLV[kAB + j]'(by wr_omega) < M.V := by rw [hlv_eq]; exact M.edgeLV_lt _ hK
    have h1_lt_w : 1 < 2 ^ w := by omega
    have hj1_lt_w : j + 1 < 2 ^ w := by wr_omega
    sep_run
    · intro t ht
      rw [puf_getD_set, hinv_1]
      by_cases htj : t = j
      · subst htj; simp [hhi]
      · simp only [htj, false_and, ↓reduceIte]; exact hinv_3 t (by omega)
    · intro x hx
      have hends_j := (hMG (kAB + j) hK).2
      have hlu_mem : M.globV (M.edgeLU[kAB + j]'(by wr_omega)) hlu_lt ∈ G.ends (M.globE (kAB + j) hK) := by
        rw [hends_j]; have : M.globV (M.edgeLU[kAB + j]'(by wr_omega)) hlu_lt = M.globV (M.edgeLU.getD (kAB + j) 0) (M.edgeLU_lt _ hK) := by congr 1
        rw [this]; exact Sym2.mem_mk_left _ _
      have hlv_mem : M.globV (M.edgeLV[kAB + j]'(by wr_omega)) hlv_lt ∈ G.ends (M.globE (kAB + j) hK) := by
        rw [hends_j]; have : M.globV (M.edgeLV[kAB + j]'(by wr_omega)) hlv_lt = M.globV (M.edgeLV.getD (kAB + j) 0) (M.edgeLV_lt _ hK) := by congr 1
        rw [this]; exact Sym2.mem_mk_right _ _
      simp only [hlu, hlv, puf_getD_set, List.length_set, hinv_2]
      by_cases hxv : x = M.edgeLV[kAB + j]'(by wr_omega)
      · subst x
        simp only [hlv_lt, and_self, ↓reduceIte]
        exact ⟨fun h => by omega, fun b hb => ⟨by omega, fun _ => by
          have : b = j := by omega
          subst this; exact hlv_mem⟩⟩
      · simp only [hxv, false_and, ↓reduceIte]
        by_cases hxu : x = M.edgeLU[kAB + j]'(by wr_omega)
        · subst x
          simp only [hlu_lt, and_self, ↓reduceIte]
          exact ⟨fun h => by omega, fun b hb => ⟨by omega, fun _ => by
            have : b = j := by omega
            subst this; exact hlu_mem⟩⟩
        · simp only [hxu, false_and, ↓reduceIte]
          refine ⟨fun h0 t ht _ => ?_, fun b hb => ?_⟩
          · by_cases htj : t = j
            · subst t
              rw [hends_j, Sym2.mem_iff]
              rintro (h1 | h2)
              · exact hxu (by have := M.globV_inj hx (M.edgeLU_lt _ hK) h1; rw [hlu_eq]; exact this)
              · exact hxv (by have := M.globV_inj hx (M.edgeLV_lt _ hK) h2; rw [hlv_eq]; exact this)
            · exact (hinv_4 x hx).1 h0 t (by omega) (by omega)
          · obtain ⟨hb_lt, hmem⟩ := (hinv_4 x hx).2 b hb
            exact ⟨by omega, fun hKb => hmem hKb⟩
  · have hact_ones : actCur = List.replicate kPhi 1 :=
      List.eq_replicate_iff.mpr ⟨hinv_1, fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ ht]; exact hinv_3 t (by omega)⟩
    rw [hact_ones]
    sep_run

theorem pathUFInitActInc_meetsO {n m : ℕ} {w : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFInitActInc) :
    MeetsO w p f (pathUFInitActIncSpec (n := n) (m := m)) fun x _ => x.2.2.2.2 + 1 :=
  MeetsO.of_meets (pathUFInitActInc_meets hw hp) ⟨55, fun _ => by dsimp only; wr_omega⟩

/-! ### Clear internal `for`-loop scratch (`pathUFForClear`) -/

wram_def pathUFForClear (fUFClear : ℕ) (ufA, V, ebBase, actBase, incBase, K, kPhi) {
  r := fUFClear(ufA, V)
  for i in 0 .. K {
    mem[ebBase + i] := 0
  }
  for j in 0 .. kPhi {
    mem[actBase + j] := 0
  }
  for x in 0 .. V {
    mem[incBase + x] := 0
  }
  return 0
}

/-- Specification of `pathUFForClear`: clears `pathUF`, `eb`, `act`, and `inc` back to `Assn.free`
in `O(V + K + kPhi + 1)` steps. -/
def pathUFForClearSpec : Spec (ℕ × ℕ × ℕ × PathUFState × List ℕ × List ℕ × List ℕ) where
  pre := fun (V, K, kPhi, st, eb, act, inc) args =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (actBase : ℕ) (incBase : ℕ),
      ⌜args = [ufA, V, ebBase, actBase, incBase, K, kPhi] ∧
        eb.length = K ∧ act.length = kPhi ∧ inc.length = V⌝ *
      pathUF ufA V st * Assn.list ebBase eb * Assn.list actBase act * Assn.list incBase inc
  post := fun (V, K, kPhi, _, _, _, _) args v =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (actBase : ℕ) (incBase : ℕ),
      ⌜args = [ufA, V, ebBase, actBase, incBase, K, kPhi] ∧ v = 0⌝ *
      Assn.free ufA (7 * V) * Assn.free ebBase K * Assn.free actBase kPhi * Assn.free incBase V

theorem pathUFForClear_meets {w : ℕ} {p : Program} {f fUFClear : ℕ} {FClear : ℕ → ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFForClear fUFClear))
    (hClear : Meets w p fUFClear (pathUFClearSpec.withCost fun x _ => FClear x.1)) :
    Meets w p f (pathUFForClearSpec.withCost fun x _ =>
      FClear x.1 + 35 * x.2.1 + 35 * x.2.2.1 + 35 * x.1 + 75) := by
  sep_enter ⟨V, K, kPhi, st, eb, act, inc⟩ with hebL hactL hincL
  sep_words
  sep_step
  sep_for (fun i (ebCur : List ℕ) =>
    ⟨[ufA, V, ebBase, actBase, incBase, K, kPhi, 0, i, 0, 0],
     i ≤ K ∧ ebCur.length = K ∧ (∀ t < i, ebCur.getD t 0 = 0),
     (K - i) * 20 + 35 * kPhi + 35 * V + 55,
     [Assn.free ufA (7 * V), Assn.list ebBase ebCur, Assn.list actBase act, Assn.list incBase inc]⟩)
    with ebCur
  · sep_run
    intro t ht
    rw [puf_getD_set, hinv_1]
    by_cases hti : t = i
    · subst hti; simp [hhi]
    · simp only [hti, false_and, ↓reduceIte]; exact hinv_2 t (by omega)
  · have heb0 : ebCur = List.replicate K 0 :=
      List.eq_replicate_iff.mpr ⟨hinv_1, fun a ha => by
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
        rw [← List.getD_eq_getElem _ _ ht]; exact hinv_2 t (by omega)⟩
    sep_for (fun j (actCur : List ℕ) =>
      ⟨[ufA, V, ebBase, actBase, incBase, K, kPhi, 0, K, j, 0],
       j ≤ kPhi ∧ actCur.length = kPhi ∧ (∀ t < j, actCur.getD t 0 = 0),
       (kPhi - j) * 20 + 35 * V + 35,
       [Assn.free ufA (7 * V), Assn.list ebBase ebCur, Assn.list actBase actCur, Assn.list incBase inc]⟩)
      with actCur
    · sep_run
      intro t ht
      rw [puf_getD_set, hinv_3_1]
      by_cases htj : t = j
      · subst t; simp [hhi]
      · simp only [htj, false_and, ↓reduceIte]; exact hinv_3_2 t (by omega)
    · have hact0 : actCur = List.replicate kPhi 0 :=
        List.eq_replicate_iff.mpr ⟨hinv_3_1, fun a ha => by
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
          rw [← List.getD_eq_getElem _ _ ht]; exact hinv_3_2 t (by omega)⟩
      sep_for (fun x (incCur : List ℕ) =>
        ⟨[ufA, V, ebBase, actBase, incBase, K, kPhi, 0, K, kPhi, x],
         x ≤ V ∧ incCur.length = V ∧ (∀ t < x, incCur.getD t 0 = 0),
         (V - x) * 20 + 15,
         [Assn.free ufA (7 * V), Assn.list ebBase ebCur, Assn.list actBase actCur, Assn.list incBase incCur]⟩)
        with incCur
      · sep_run
        intro t ht
        rw [puf_getD_set, hinv_4_1]
        by_cases htx : t = x
        · subst t; simp [hhi]
        · simp only [htx, false_and, ↓reduceIte]; exact hinv_4_2 t (by omega)
      · have hinc0 : incCur = List.replicate V 0 :=
          List.eq_replicate_iff.mpr ⟨hinv_4_1, fun a ha => by
            obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
            rw [← List.getD_eq_getElem _ _ ht]; exact hinv_4_2 t (by omega)⟩
        rw [heb0, hact0, hinc0]
        dsimp only [Assn.free]
        sep_run

theorem pathUFForClear_meetsO {w : ℕ} {p : Program} {f fUFClear : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFForClear fUFClear))
    (hClear : MeetsO w p fUFClear pathUFClearSpec fun x _ => x.1 + 1) :
    MeetsO w p f pathUFForClearSpec fun x _ => x.1 + x.2.1 + x.2.2.1 + 1 := by
  obtain ⟨K₁, hK₁⟩ := hClear
  exact MeetsO.of_meets (pathUFForClear_meets (FClear := fun V => K₁ * (V + 1)) hw hp hK₁)
    ⟨K₁ + 75, fun _ => by dsimp only; wr_nlinarith⟩

end Sec3

end Vizing
