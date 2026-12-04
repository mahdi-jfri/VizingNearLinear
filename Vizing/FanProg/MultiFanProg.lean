module

public import Vizing.FanProg.MultiMissing
public import Vizing.FanProg.MultiFanBasic
public import Vizing.FanProg.MultiFanHelpers
public import Vizing.DS9.ColoringOps
public import WordRAM.Syntax

/-!
# Multigraph Vizing fan construction (`multiVizingFanProg`, Lemma A.3)

Implements and verifies Lemma A.3 (`vizing-for-multi.tex`, lines 41–46; `EdgeGraph.multiVizingFan`
in `Vizing/Multi/MultiVizingFanBuild.lean`) on `ColoringDS`:

* `multiFanAddLeafProg`: appends leaf `(vNext, eNext, pCur)` to `(vBuf, eBuf, pBuf)`, marks
  `seenVertex[vNext] := 1`, fetches `mu` distinct missing colors at `vNext` via
  `colMultiMissingColors` into `cBuf[off .. off + mu - 1]`, checks the stopping condition via
  `multiCheckLeafColorsProg`, and either returns `0` (stop) or enqueues all `mu` colors via
  `multiEnqueueColorsProg` and returns `qTail + mu` (`OMeets`, `350 * mu + 310` steps).
* `multiFanStepProg`: pops one queue entry `(cCur, pCur)`, looks up the `cCur`-colored edge
  `eNext` incident to `u` and its other endpoint `vNext`, and if `vNext` is unseen calls
  `multiFanAddLeafProg`, refunding `350 * mu + 345` credits on skip (`O(1)` amortized skip).
* `multiVizingFanLoopProg`: runs the queue-driven expansion loop from an initialized first leaf
  via `multiFanStepProg` until stopping (`done = 1`) and returns `k` (`900 * G.deg u + 500` steps).
* `multiVizingFanProg`: combines initial leaf creation (`fAddLeaf`), `multiVizingFanLoopProg`, and
  `multiFanCleanupProg` to build an `α`-primed multigraph Vizing fan `F` with `mu` missing colors
  per leaf in `990 * G.deg u + 350 * mu + 960` oracle steps.
* `lemma_A_3_prog`: Lemma A.3 packaged at `O(Δ)` oracle time (`990 * vCap + 350 * mu + 960` steps
  for any capacity `vCap ≥ G.deg u`).

Note on color-enqueue order: the proof of Lemma A.3 (`vizing-for-multi.tex`, line 44) picks "some
edge" at each step, and while the pure model fixes one choice by sorting `C'`, `multiVizingFanProg`
enqueues each leaf's colors in the order returned by `colMultiMissingColors` (avoiding a sort that
would break `O(Δ)`) and proves the properties callers use (`IsMultiVizingFan` and the size bound
`(k - 1) * mu ≤ G.deg u - 1`); this is a choice the paper leaves open, not a departure.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### Shared pure lemmas for `MultiFanProg` and `MultiUAvoidFanProg` -/

/-- Under `MultiFanBuildInv`, every color in the queue `qColL` belongs to `G.usedColors χ u`. -/
theorem multiFanBuildInv_q_used {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} {u v e : ℕ} {acc : List (MultiFanLeaf ℕ ℕ)}
    {qHead qTail done : ℕ} {qColL qParL seenVL seenCL : List ℕ}
    (hinv : MultiFanBuildInv cCfg G μ χ u v e acc qHead qTail qColL qParL seenVL seenCL done) :
    ∀ c ∈ qColL, c ∈ G.usedColors χ u := by
  intro c hc
  obtain ⟨i, hi, hci⟩ := (hinv.q_mem_iff c).mp hc
  have hi_acc : i < acc.length := by split_ifs at hi <;> omega
  have hcmiss_v : c ∈ G.miss cCfg.κ χ acc[i].vertex :=
    hinv.colors_miss acc[i] (List.getElem_mem hi_acc) hci
  have hc_Icc : c ∈ Finset.Icc 1 cCfg.κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hcmiss_v).1
  have hnot : c ∉ G.miss cCfg.κ χ u :=
    Finset.disjoint_left.mp (hinv.init_disjoint_miss i hi) hci
  rw [EdgeGraph.miss_eq_sdiff_usedColors, Finset.mem_sdiff] at hnot
  push Not at hnot
  exact hnot hc_Icc

/-- Before enqueuing `outL` (all distinct, disjoint from `qColL`, and absent from `miss_χ(u)`),
the total queue size `qColL.length + outL.length` is at most `G.deg u - 1`. -/
theorem qTail_add_mu_le_deg_sub_one {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e : ℕ} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    {qColL outL : List ℕ}
    (hq_nd : qColL.Nodup)
    (hq_used : ∀ c ∈ qColL, c ∈ G.usedColors χ u)
    (hout_nd : outL.Nodup)
    (hout_disj_q : ∀ c ∈ outL, c ∉ qColL)
    (hout_Icc : ∀ c ∈ outL, c ∈ Finset.Icc 1 cCfg.κ)
    (hout_not_miss : ∀ c ∈ outL, c ∉ G.miss cCfg.κ χ u) :
    qColL.length + outL.length ≤ G.deg u - 1 := by
  have hnd : (qColL ++ outL).Nodup :=
    List.nodup_append.mpr ⟨hq_nd, hout_nd, fun a ha b hb hab => by
      subst hab; exact hout_disj_q a hb ha⟩
  have hsub : (qColL ++ outL).toFinset ⊆ G.usedColors χ u := by
    intro c hc
    rw [List.mem_toFinset, List.mem_append] at hc
    rcases hc with hcq | hco
    · exact hq_used c hcq
    · have hnot := hout_not_miss c hco
      rw [EdgeGraph.miss_eq_sdiff_usedColors, Finset.mem_sdiff] at hnot
      push Not at hnot
      exact hnot (hout_Icc c hco)
  have h1 : qColL.length + outL.length ≤ (G.coloredIncident χ u).card := by
    calc qColL.length + outL.length
        = (qColL ++ outL).length := (List.length_append ..).symm
      _ = (qColL ++ outL).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (G.usedColors χ u).card := Finset.card_le_card hsub
      _ = (G.coloredIncident χ u).card := EdgeGraph.card_usedColors hχ u
  have h2 := EdgeGraph.card_coloredIncident_add_uncoloredIncident G χ u
  have hu0 : e ∈ G.uncoloredIncident χ u :=
    EdgeGraph.mem_uncoloredIncident.mpr ⟨he, by rw [hends]; exact Sym2.mem_mk_left _ _, hnone⟩
  have hunc : 1 ≤ (G.uncoloredIncident χ u).card := Finset.card_pos.mpr ⟨_, hu0⟩
  omega

/-- Updating a prefix-aligned leaf buffer at index `acc.length` preserves alignment for `acc ++ [leaf']`. -/
theorem set_prefix_prop {α : Type*} {xs : List ℕ} {acc : List α} {leaf' : α} {f : α → ℕ}
    (hlen : acc.length < xs.length)
    (hprev : ∀ (i : ℕ) (hi : i < acc.length), xs.getD i 0 = f acc[i]) :
    ∀ (i : ℕ) (hi : i < (acc ++ [leaf']).length),
      (xs.set acc.length (f leaf')).getD i 0 = f (acc ++ [leaf'])[i] := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  by_cases hlt : i < acc.length
  · rw [List.getElem_set_ne (by omega), List.getElem_append_left hlt,
      ← List.getD_eq_getElem xs 0 (by omega)]
    exact hprev i hlt
  · have hieq : i = acc.length := by omega
    subst hieq
    simp

/-- Appending `outL` (of length `mu` with `outL.toFinset = leaf'.colors`) to `csUsed` preserves
block-wise color alignment for `acc ++ [leaf']`. -/
theorem csUsed_append_prop {μ : ℕ} {csUsed outL : List ℕ}
    {acc : List (MultiFanLeaf ℕ ℕ)} {leaf' : MultiFanLeaf ℕ ℕ}
    (hcs_len : csUsed.length = acc.length * μ)
    (hout_len : outL.length = μ)
    (hout_eq : outL.toFinset = leaf'.colors)
    (hprev : ∀ (i : ℕ) (hi : i < acc.length),
      ((csUsed.drop (i * μ)).take μ).toFinset = acc[i].colors) :
    ∀ (i : ℕ) (hi : i < (acc ++ [leaf']).length),
      (((csUsed ++ outL).drop (i * μ)).take μ).toFinset = (acc ++ [leaf'])[i].colors := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < acc.length
  · have hmul_le : (i + 1) * μ ≤ acc.length * μ := Nat.mul_le_mul_right μ (by omega)
    have hmul_add : i * μ + μ = (i + 1) * μ := by rw [Nat.add_mul, Nat.one_mul]
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp [hcs_len]; omega),
      List.getElem_append_left hlt]
    exact hprev i hlt
  · have hieq : i = acc.length := by omega
    subst hieq
    rw [List.drop_append_of_le_length (by omega), ← hcs_len, List.drop_length, List.nil_append,
      List.take_of_length_le (by omega)]
    simpa using hout_eq

/-- Build `MultiFanBufs` from prefix-aligned `(vL, eL, pL)` and split flat buffer `csUsed ++ cRem`. -/
theorem multiFanBufs_of_prefix {u α μ : ℕ} {acc : List (MultiFanLeaf ℕ ℕ)}
    {vL eL pL csUsed cRem : List ℕ}
    (hv_len : acc.length ≤ vL.length) (he_len : acc.length ≤ eL.length)
    (hp_len : acc.length ≤ pL.length) (hcs_len : csUsed.length = acc.length * μ)
    (hv : ∀ (i : ℕ) (hi : i < acc.length), vL.getD i 0 = acc[i].vertex)
    (he : ∀ (i : ℕ) (hi : i < acc.length), eL.getD i 0 = acc[i].edge)
    (hp : ∀ (i : ℕ) (hi : i < acc.length), pL.getD i 0 = acc[i].parent)
    (hcs : ∀ (i : ℕ) (hi : i < acc.length),
      ((csUsed.drop (i * μ)).take μ).toFinset = acc[i].colors) :
    MultiFanBufs ⟨u, α, acc⟩ μ vL eL pL (csUsed ++ cRem) := by
  refine ⟨hv_len, he_len, hp_len, by simp [hcs_len], hv, he, hp, ?_⟩
  intro i hi
  dsimp only at hi
  have hmul_le : (i + 1) * μ ≤ acc.length * μ := Nat.mul_le_mul_right μ (by omega)
  have hmul_add : i * μ + μ = (i + 1) * μ := by rw [Nat.add_mul, Nat.one_mul]
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp [hcs_len]; omega)]
  exact hcs i hi

/-- Bundled loop state for `multiVizingFanLoopProg` and `uAvoidingMultiVizingFanLoopProg`. -/
structure MultiFanLoopSt where
  acc : List (MultiFanLeaf ℕ ℕ)
  qHead : ℕ
  qTail : ℕ
  done : ℕ
  vL : List ℕ
  eL : List ℕ
  pL : List ℕ
  csUsed : List ℕ
  cRem : List ℕ
  seenVL : List ℕ
  seenCL : List ℕ
  qColUsed : List ℕ
  qParUsed : List ℕ

/-- Bundled pure loop invariant for `MultiFanLoopSt`. Packing all 11 conjuncts into one structure
keeps separation-logic steps fast and well under heartbeat limits. -/
structure MultiFanLoopInv (cCfg : ColoringCfg) (G : EdgeGraph ℕ ℕ) (μ : ℕ)
    (χ : ℕ → Option ℕ) (u v e vCap cCap : ℕ) (st : MultiFanLoopSt) : Prop where
  build : MultiFanBuildInv cCfg G μ χ u v e st.acc st.qHead st.qTail
    st.qColUsed st.qParUsed st.seenVL st.seenCL st.done
  verts_lt : ∀ l ∈ st.acc, l.vertex < cCfg.n
  vL_len : st.vL.length = vCap
  eL_len : st.eL.length = vCap
  pL_len : st.pL.length = vCap
  cs_len : st.csUsed.length = st.acc.length * μ
  cs_rem : st.csUsed.length + st.cRem.length = cCap
  v_eq : ∀ (i : ℕ) (hi : i < st.acc.length), st.vL.getD i 0 = st.acc[i].vertex
  e_eq : ∀ (i : ℕ) (hi : i < st.acc.length), st.eL.getD i 0 = st.acc[i].edge
  p_eq : ∀ (i : ℕ) (hi : i < st.acc.length), st.pL.getD i 0 = st.acc[i].parent
  cs_eq : ∀ (i : ℕ) (hi : i < st.acc.length),
    ((st.csUsed.drop (i * μ)).take μ).toFinset = st.acc[i].colors

theorem MultiFanLoopInv.step_skip {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e vCap cCap : ℕ} {st : MultiFanLoopSt}
    (hL : MultiFanLoopInv cCfg G μ χ u v e vCap cCap st)
    (hdone0 : st.done = 0)
    (hqHead_lt : st.qHead < st.qTail)
    {eNext vNext : ℕ}
    (heN_mem : eNext ∈ G.edges) (heN_ends : G.ends eNext = s(u, vNext))
    (hceN : χ eNext = some (st.qColUsed.getD st.qHead 0))
    (hvN_mem : vNext ∈ st.acc.map (·.vertex)) :
    MultiFanLoopInv cCfg G μ χ u v e vCap cCap
      ⟨st.acc, st.qHead + 1, st.qTail, 0, st.vL, st.eL, st.pL, st.csUsed, st.cRem,
        st.seenVL, st.seenCL, st.qColUsed, st.qParUsed⟩ := by
  have hinv0 := hdone0 ▸ hL.build
  exact ⟨hinv0.step_skip hχ hqHead_lt heN_mem heN_ends hceN hvN_mem,
    hL.verts_lt, hL.vL_len, hL.eL_len, hL.pL_len, hL.cs_len, hL.cs_rem,
    hL.v_eq, hL.e_eq, hL.p_eq, hL.cs_eq⟩

theorem MultiFanLoopInv.step_stop {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e vCap cCap : ℕ} {st : MultiFanLoopSt}
    (hL : MultiFanLoopInv cCfg G μ χ u v e vCap cCap st)
    (hdone0 : st.done = 0)
    (hqHead_lt : st.qHead < st.qTail)
    (hk_lt : st.acc.length < vCap)
    (hmu_rem : μ ≤ st.cRem.length)
    {eNext vNext : ℕ} {outL seenCL' : List ℕ}
    (heN_mem : eNext ∈ G.edges) (heN_ends : G.ends eNext = s(u, vNext))
    (hceN : χ eNext = some (st.qColUsed.getD st.qHead 0))
    (hvN_lt : vNext < cCfg.n)
    (hvN_not_mem : vNext ∉ st.acc.map (·.vertex))
    (hout_len : outL.length = μ) (hout_nd : outL.Nodup)
    (hout_sub : outL.toFinset ⊆ G.miss cCfg.κ χ vNext)
    (hseen_eq : seenCL' = st.seenCL)
    (hex_hit : ∃ c ∈ outL, 0 < st.seenCL.getD c 0 ∨ c ∈ G.miss cCfg.κ χ u) :
    let leaf' : MultiFanLeaf ℕ ℕ := ⟨vNext, eNext, outL.toFinset, st.qParUsed.getD st.qHead 0⟩
    MultiFanLoopInv cCfg G μ χ u v e vCap cCap
      ⟨st.acc ++ [leaf'], st.qHead + 1, st.qTail, 1,
        st.vL.set st.acc.length vNext, st.eL.set st.acc.length eNext,
        st.pL.set st.acc.length (st.qParUsed.getD st.qHead 0),
        st.csUsed ++ outL, st.cRem.drop μ, st.seenVL.set vNext 1, seenCL',
        st.qColUsed, st.qParUsed⟩ := by
  have hinv0 := hdone0 ▸ hL.build
  obtain ⟨c_hit, hc_hit_mem, hc_hit_or⟩ := hex_hit
  have hstop : (outL.toFinset ∩ G.miss cCfg.κ χ u).Nonempty ∨
      ∃ c ∈ outL.toFinset, c ∈ st.qColUsed := by
    rcases hc_hit_or with hpos | hm
    · have hc_le : c_hit ≤ cCfg.κ :=
        (EdgeGraph.mem_miss.mp (hout_sub (List.mem_toFinset.mpr hc_hit_mem))).1.2
      exact Or.inr ⟨c_hit, List.mem_toFinset.mpr hc_hit_mem, (hinv0.seenCL_pos_iff c_hit hc_le).mp hpos⟩
    · exact Or.inl ⟨c_hit, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hc_hit_mem, hm⟩⟩
  have hinv_stop := hseen_eq ▸
    hinv0.step_stop hχ hqHead_lt hvN_lt heN_mem heN_ends hceN hvN_not_mem
      hout_len hout_nd hout_sub hstop
  have hmul_succ : st.acc.length * μ + μ = (st.acc.length + 1) * μ := by
    rw [Nat.add_mul, Nat.one_mul]
  refine ⟨hinv_stop, ?_, by simp [hL.vL_len], by simp [hL.eL_len], by simp [hL.pL_len],
    by simp [hL.cs_len, hout_len, hmul_succ],
    by simp only [List.length_append, List.length_drop, hout_len]
       have := hL.cs_rem; omega,
    set_prefix_prop (f := fun l : MultiFanLeaf ℕ ℕ => l.vertex) (by rw [hL.vL_len]; exact hk_lt) hL.v_eq,
    set_prefix_prop (f := fun l : MultiFanLeaf ℕ ℕ => l.edge) (by rw [hL.eL_len]; exact hk_lt) hL.e_eq,
    set_prefix_prop (f := fun l : MultiFanLeaf ℕ ℕ => l.parent) (by rw [hL.pL_len]; exact hk_lt) hL.p_eq,
    csUsed_append_prop hL.cs_len hout_len rfl hL.cs_eq⟩
  intro l hl
  rw [List.mem_append, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · exact hL.verts_lt l hl
  · exact hvN_lt

theorem MultiFanLoopInv.step_continue {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e vCap cCap : ℕ} {st : MultiFanLoopSt}
    (hL : MultiFanLoopInv cCfg G μ χ u v e vCap cCap st)
    (hdone0 : st.done = 0)
    (hqHead_lt : st.qHead < st.qTail)
    (hk_lt : st.acc.length < vCap)
    (hmu_rem : μ ≤ st.cRem.length)
    {eNext vNext : ℕ} {outL seenCL' : List ℕ}
    (heN_mem : eNext ∈ G.edges) (heN_ends : G.ends eNext = s(u, vNext))
    (hceN : χ eNext = some (st.qColUsed.getD st.qHead 0))
    (hvN_lt : vNext < cCfg.n)
    (hvN_not_mem : vNext ∉ st.acc.map (·.vertex))
    (hout_len : outL.length = μ) (hout_nd : outL.Nodup)
    (hout_sub : outL.toFinset ⊆ G.miss cCfg.κ χ vNext)
    (hall_ok : ∀ c ∈ outL, st.seenCL.getD c 0 = 0 ∧ c ∉ G.miss cCfg.κ χ u)
    (hseen'_len : seenCL'.length = st.seenCL.length)
    (hseen'_iff : ∀ col < st.seenCL.length,
      0 < seenCL'.getD col 0 ↔ (0 < st.seenCL.getD col 0 ∨ col ∈ outL)) :
    let leaf' : MultiFanLeaf ℕ ℕ := ⟨vNext, eNext, outL.toFinset, st.qParUsed.getD st.qHead 0⟩
    MultiFanLoopInv cCfg G μ χ u v e vCap cCap
      ⟨st.acc ++ [leaf'], st.qHead + 1, st.qTail + μ, 0,
        st.vL.set st.acc.length vNext, st.eL.set st.acc.length eNext,
        st.pL.set st.acc.length (st.qParUsed.getD st.qHead 0),
        st.csUsed ++ outL, st.cRem.drop μ, st.seenVL.set vNext 1, seenCL',
        st.qColUsed ++ outL, st.qParUsed ++ List.replicate μ st.acc.length⟩ := by
  have hinv0 := hdone0 ▸ hL.build
  have hdisj_u : Disjoint outL.toFinset (G.miss cCfg.κ χ u) :=
    Finset.disjoint_left.mpr fun c hc => (hall_ok c (List.mem_toFinset.mp hc)).2
  have hdisj_q : ∀ c ∈ outL, c ∉ st.qColUsed := fun c hc hmem => by
    have hc_le : c ≤ cCfg.κ := (EdgeGraph.mem_miss.mp (hout_sub (List.mem_toFinset.mpr hc))).1.2
    have hpos := (hinv0.seenCL_pos_iff c hc_le).mpr hmem
    have := (hall_ok c hc).1; omega
  have hseen'_q : ∀ c ≤ cCfg.κ, 0 < seenCL'.getD c 0 ↔ c ∈ st.qColUsed ++ outL := by
    intro c hc
    rw [hseen'_iff c (by rw [hinv0.seenCL_len]; omega), hinv0.seenCL_pos_iff c hc, List.mem_append]
  have hinv_cont := hinv0.step_continue hχ hqHead_lt hvN_lt heN_mem heN_ends hceN
    hvN_not_mem hout_len hout_nd hout_sub hdisj_u hdisj_q
    (by rw [hseen'_len, hinv0.seenCL_len]) hseen'_q
  have hmul_succ : st.acc.length * μ + μ = (st.acc.length + 1) * μ := by
    rw [Nat.add_mul, Nat.one_mul]
  refine ⟨hinv_cont, ?_, by simp [hL.vL_len], by simp [hL.eL_len], by simp [hL.pL_len],
    by simp [hL.cs_len, hout_len, hmul_succ],
    by simp only [List.length_append, List.length_drop, hout_len]
       have := hL.cs_rem; omega,
    set_prefix_prop (f := fun l : MultiFanLeaf ℕ ℕ => l.vertex) (by rw [hL.vL_len]; exact hk_lt) hL.v_eq,
    set_prefix_prop (f := fun l : MultiFanLeaf ℕ ℕ => l.edge) (by rw [hL.eL_len]; exact hk_lt) hL.e_eq,
    set_prefix_prop (f := fun l : MultiFanLeaf ℕ ℕ => l.parent) (by rw [hL.pL_len]; exact hk_lt) hL.p_eq,
    csUsed_append_prop hL.cs_len hout_len rfl hL.cs_eq⟩
  intro l hl
  rw [List.mem_append, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · exact hL.verts_lt l hl
  · exact hvN_lt

theorem MultiFanLoopInv.cap_step {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ w : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e vCap cCap qCap : ℕ} {st : MultiFanLoopSt}
    (hL : MultiFanLoopInv cCfg G μ χ u v e vCap cCap st)
    (hdone0 : st.done = 0)
    (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    (hqCap : G.deg u ≤ qCap) (hdeg_u_lt_w : G.deg u + μ < 2 ^ w)
    {vNext : ℕ} :
    ∀ outL : List ℕ, outL.length = μ → outL.Nodup →
      outL.toFinset ⊆ G.miss cCfg.κ χ vNext →
      (∀ c ∈ outL, st.seenCL.getD c 0 = 0 ∧ c ∉ G.miss cCfg.κ χ u) →
      st.qTail + μ ≤ qCap ∧ st.qTail + μ < 2 ^ w := by
  have hinv0 := hdone0 ▸ hL.build
  have hqCol_len : st.qColUsed.length = st.qTail := hinv0.qCol_len
  intro outL hlen hnd hsub hall
  have hdisj_q : ∀ c ∈ outL, c ∉ st.qColUsed := fun c hc hmem => by
    have hc_le : c ≤ cCfg.κ := (EdgeGraph.mem_miss.mp (hsub (List.mem_toFinset.mpr hc))).1.2
    have hpos : 0 < st.seenCL.getD c 0 := (hinv0.seenCL_pos_iff c hc_le).mpr hmem
    have h0 : st.seenCL.getD c 0 = 0 := (hall c hc).1
    omega
  have hle := qTail_add_mu_le_deg_sub_one hχ he hends hnone hinv0.q_nodup
    (multiFanBuildInv_q_used hinv0) hnd hdisj_q
    (fun c hc => Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp (hsub (List.mem_toFinset.mpr hc))).1)
    (fun c hc => (hall c hc).2)
  rw [hqCol_len, hlen] at hle; omega

theorem MultiFanLoopInv.to_post {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring cCfg.κ χ)
    {u v e α vCap cCap : ℕ} {st : MultiFanLoopSt}
    (hL : MultiFanLoopInv cCfg G μ χ u v e vCap cCap st)
    (hdone1 : st.done = 1)
    (hmu_pos : 1 ≤ μ) (he : e ∈ G.edges) (hends : G.ends e = s(u, v))
    (hnone : χ e = none) (hα : α ∈ G.miss cCfg.κ χ u) (hvCap : G.deg u ≤ vCap) :
    let F : MultiVizingFan ℕ ℕ := ⟨u, α, st.acc⟩
    let qFin := (st.acc.length - 1) * μ
    st.qTail = qFin ∧
    st.qHead ≤ qFin ∧
    qFin ≤ G.deg u - 1 ∧
    G.IsMultiVizingFan cCfg.κ μ χ F ∧
    (∀ h, F.firstVertex h = v ∧ F.firstEdge h = e) ∧
    (st.csUsed ++ st.cRem).length = cCap ∧
    MultiFanBufs F μ st.vL st.eL st.pL (st.csUsed ++ st.cRem) ∧
    st.seenVL.length = cCfg.n ∧ st.seenCL.length = cCfg.κ + 1 ∧
    st.qColUsed.length = qFin ∧ st.qParUsed.length = qFin ∧
    (∀ i < st.acc.length, st.vL.getD i 0 < st.seenVL.length) ∧
    (∀ x < st.seenVL.length, 0 < st.seenVL.getD x 0 → ∃ i < st.acc.length, st.vL.getD i 0 = x) ∧
    (∀ j < qFin, st.qColUsed.getD j 0 < st.seenCL.length) ∧
    (∀ col < st.seenCL.length, 0 < st.seenCL.getD col 0 → ∃ j < qFin, st.qColUsed.getD j 0 = col) := by
  have hinv1 := hdone1 ▸ hL.build
  have hqTail_deg : st.qTail ≤ G.deg u - 1 := hinv1.mul_le_deg_sub_one hχ he hends hnone
  have hqTail_mul : st.qTail = (st.acc.length - 1) * μ := by simpa using hinv1.qTail_eq
  have hk_le_deg : st.acc.length ≤ G.deg u := by
    have hdeg_u_pos : 1 ≤ G.deg u :=
      Finset.card_pos.mpr ⟨e, EdgeGraph.mem_incident.mpr ⟨he, by rw [hends]; exact Sym2.mem_mk_left _ _⟩⟩
    have : st.acc.length - 1 ≤ (st.acc.length - 1) * μ := Nat.le_mul_of_pos_right _ hmu_pos
    have hk_pos : 0 < st.acc.length := List.length_pos_iff.mpr hinv1.nonempty
    omega
  refine ⟨hqTail_mul, hqTail_mul ▸ hinv1.qHead_le, hqTail_mul ▸ hqTail_deg,
    hinv1.isMultiVizingFan hnone hα, fun _ => ⟨hinv1.head_v, hinv1.head_e⟩,
    by simp [hL.cs_rem],
    multiFanBufs_of_prefix (by rw [hL.vL_len]; omega) (by rw [hL.eL_len]; omega)
      (by rw [hL.pL_len]; omega) hL.cs_len hL.v_eq hL.e_eq hL.p_eq hL.cs_eq,
    hinv1.seenVL_len, hinv1.seenCL_len, hqTail_mul ▸ hinv1.qCol_len, hqTail_mul ▸ hinv1.qPar_len,
    ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hL.v_eq i hi, hinv1.seenVL_len]; exact hL.verts_lt _ (List.getElem_mem hi)
  · intro x hx hpos
    rw [hinv1.seenVL_len] at hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((hinv1.seenVL_pos_iff x hx).mp hpos)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    exact ⟨i, hi, hL.v_eq i hi⟩
  · intro j hj
    obtain ⟨hp_lt, hcp⟩ := hinv1.q_valid j (hqTail_mul.symm ▸ hj)
    simp only [one_ne_zero, ↓reduceIte] at hp_lt
    have hle : st.qColUsed.getD j 0 ≤ cCfg.κ :=
      (EdgeGraph.mem_miss.mp (hinv1.colors_miss _ (List.getElem_mem (by omega)) hcp)).1.2
    rw [hinv1.seenCL_len]; exact Nat.lt_succ_of_le hle
  · intro col hcol hpos
    rw [hinv1.seenCL_len] at hcol
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hinv1.seenCL_pos_iff col (by omega)).mp hpos)
    have hj' : j < st.qColUsed.length := hj
    exact ⟨j, by rw [← hqTail_mul, ← hinv1.qCol_len]; exact hj', List.getD_eq_getElem _ 0 hj'⟩

/-! ### `multiFanAddLeafProg`: add one leaf, fetch `mu` missing colors, test stop, enqueue -/

/-- Context bundled for `multiFanAddLeafSpec`. -/
structure MultiAddLeafCtx where
  cCfg : ColoringCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  u : ℕ
  vNext : ℕ
  eNext : ℕ
  pCur : ℕ
  k : ℕ
  off : ℕ
  mu : ℕ
  qTail : ℕ
  vCap : ℕ
  cCap : ℕ
  qCap : ℕ
  vL : List ℕ
  eL : List ℕ
  pL : List ℕ
  csUsed : List ℕ
  cRem : List ℕ
  seenVL : List ℕ
  seenCL : List ℕ
  qColUsed : List ℕ
  qParUsed : List ℕ

/-- Write `(vNext, eNext, pCur)` at index `k`, mark `seenVertex[vNext] := 1`, fetch `mu` distinct
missing colors at `vNext` into `cBuf[off .. off + mu - 1]`, check whether any is already in
`seenColor` or missing at `u`, and either return `0` (stop) or enqueue all `mu` colors and
return `qTail + mu`. -/
wram_def multiFanAddLeafProg (fColMultiMiss fCheckLeaf fEnqueue : ℕ)
    (cH, u, vNext, eNext, pCur, k, off, mu,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qTail) {
  mem[vBuf + k] := vNext
  mem[eBuf + k] := eNext
  mem[pBuf + k] := pCur
  mem[seenVertex + vNext] := 1
  cDst := cBuf + off
  rMiss := fColMultiMiss(cH, vNext, mu, cDst)
  hit := fCheckLeaf(cH, u, cBuf, off, mu, seenColor)
  if hit == 1 {
    return 0
  } else {
    qNew := fEnqueue(cBuf, off, mu, k, seenColor, qCol, qPar, qTail)
    return qNew
  }
}

/-- Specification of `multiFanAddLeafProg`. -/
def multiFanAddLeafSpec (w : ℕ) : OSpec DictState MultiAddLeafCtx where
  pre := fun ctx args ds =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ),
      ⌜args = [cH, ctx.u, ctx.vNext, ctx.eNext, ctx.pCur, ctx.k, ctx.off, ctx.mu,
          vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, ctx.qTail] ∧
        ctx.cCfg.mode = .multi ∧
        ctx.u < ctx.cCfg.n ∧ ctx.vNext < ctx.cCfg.n ∧
        0 < ctx.mu ∧ ctx.G.deg ctx.vNext + ctx.mu ≤ ctx.cCfg.κ ∧
        ctx.k < ctx.vCap ∧ ctx.vL.length = ctx.vCap ∧ ctx.eL.length = ctx.vCap ∧
        ctx.pL.length = ctx.vCap ∧
        ctx.csUsed.length = ctx.off ∧ ctx.off + ctx.mu ≤ ctx.cCap ∧
        ctx.csUsed.length + ctx.cRem.length = ctx.cCap ∧
        ctx.seenVL.length = ctx.cCfg.n ∧ ctx.seenCL.length = ctx.cCfg.κ + 1 ∧
        ctx.qColUsed.length = ctx.qTail ∧ ctx.qParUsed.length = ctx.qTail ∧
        ctx.qTail ≤ ctx.qCap ∧
        (∀ outL : List ℕ, outL.length = ctx.mu → outL.Nodup →
          outL.toFinset ⊆ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.vNext →
          (∀ c ∈ outL, ctx.seenCL.getD c 0 = 0 ∧ c ∉ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.u) →
          ctx.qTail + ctx.mu ≤ ctx.qCap ∧ ctx.qTail + ctx.mu < 2 ^ w)⌝ *
      coloringDS w cH ctx.cCfg ctx.G ctx.χ ds *
      Assn.list vBuf ctx.vL * Assn.list eBuf ctx.eL * Assn.list pBuf ctx.pL *
      Assn.list cBuf (ctx.csUsed ++ ctx.cRem) *
      Assn.list seenVertex ctx.seenVL * Assn.list seenColor ctx.seenCL *
      Assn.list qCol (ctx.qColUsed ++ List.replicate (ctx.qCap - ctx.qTail) 0) *
      Assn.list qPar (ctx.qParUsed ++ List.replicate (ctx.qCap - ctx.qTail) 0)
  post := fun ctx args ds qNew ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ)
      (outL : List ℕ) (seenCL' : List ℕ),
      let qTail' := if qNew = 0 then ctx.qTail else ctx.qTail + ctx.mu
      let qCol' := if qNew = 0 then ctx.qColUsed else ctx.qColUsed ++ outL
      let qPar' := if qNew = 0 then ctx.qParUsed else ctx.qParUsed ++ List.replicate ctx.mu ctx.k
      ⌜args = [cH, ctx.u, ctx.vNext, ctx.eNext, ctx.pCur, ctx.k, ctx.off, ctx.mu,
          vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, ctx.qTail] ∧
        ds' = ds ∧
        outL.length = ctx.mu ∧ outL.Nodup ∧
        outL.toFinset ⊆ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.vNext ∧
        outL.toFinset.card = ctx.mu ∧
        (qNew = 0 ∨ qNew = ctx.qTail + ctx.mu) ∧
        (qNew = 0 →
          (∃ c ∈ outL, 0 < ctx.seenCL.getD c 0 ∨ c ∈ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.u) ∧
          seenCL' = ctx.seenCL) ∧
        (qNew ≠ 0 →
          qNew = ctx.qTail + ctx.mu ∧
          ctx.qTail + ctx.mu ≤ ctx.qCap ∧
          (∀ c ∈ outL, ctx.seenCL.getD c 0 = 0 ∧ c ∉ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.u) ∧
          seenCL'.length = ctx.seenCL.length ∧
          (∀ col < ctx.seenCL.length, 0 < seenCL'.getD col 0 ↔
            (0 < ctx.seenCL.getD col 0 ∨ col ∈ outL)))⌝ *
      coloringDS w cH ctx.cCfg ctx.G ctx.χ ds *
      Assn.list vBuf (ctx.vL.set ctx.k ctx.vNext) *
      Assn.list eBuf (ctx.eL.set ctx.k ctx.eNext) *
      Assn.list pBuf (ctx.pL.set ctx.k ctx.pCur) *
      Assn.list cBuf ((ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu) *
      Assn.list seenVertex (ctx.seenVL.set ctx.vNext 1) *
      Assn.list seenColor seenCL' *
      Assn.list qCol (qCol' ++ List.replicate (ctx.qCap - qTail') 0) *
      Assn.list qPar (qPar' ++ List.replicate (ctx.qCap - qTail') 0)

theorem multiFanAddLeafProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fColMultiMiss fCheckLeaf fEnqueue : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiFanAddLeafProg fColMultiMiss fCheckLeaf fEnqueue))
    (isPriv : ℕ → Bool)
    (hMiss : OMeets (rdictOracle w dp isPriv) w p fColMultiMiss
      ((colMultiMissingColorsSpec w).withCost fun x _ => 140 * x.2.2.2.2.1 + 180))
    (hCheck : OMeets (rdictOracle w dp isPriv) w p fCheckLeaf
      ((multiCheckLeafColorsSpec w).withCost fun x _ => 115 * x.2.2.2.2.2.1 + 35))
    (hEnq : OMeets (rdictOracle w dp isPriv) w p fEnqueue
      (((multiEnqueueColorsSpec w).withCost fun x _ => 65 * x.2.1 + 35).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiFanAddLeafSpec w).withCost fun ctx _ => 350 * ctx.mu + 310) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ctx with hmode hu hv hmu_pos hdeg hk_lt hvL heL hpL hcs_len hoff_cap hcs_rem
    hseenVL hseenCL hqCol_len hqPar_len hqTail_le hCap_cont
  sep_words
  have hW : ColoringWordOk w ctx.cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have hmu_rem : ctx.mu ≤ ctx.cRem.length := by omega
  have hcs_ne : (ctx.csUsed ++ ctx.cRem) ≠ [] := by
    intro h
    have h0 : (ctx.csUsed ++ ctx.cRem).length = 0 := congrArg List.length h
    rw [List.length_append] at h0; omega
  have hcBuf_bound : cBuf + (ctx.csUsed ++ ctx.cRem).length ≤ 2 ^ w := by
    have h : (ctx.csUsed ++ ctx.cRem) ≠ [] → cBuf + (ctx.csUsed ++ ctx.cRem).length ≤ 2 ^ w := by
      assumption
    exact h hcs_ne
  have hcDst_lt : cBuf + ctx.off < 2 ^ w := by
    simp only [List.length_append] at hcBuf_bound; omega
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step; subst hcDst
  have hsplit : Assn.list cBuf (ctx.csUsed ++ ctx.cRem) =
      Assn.list cBuf ctx.csUsed * Assn.list (cBuf + ctx.off) (ctx.cRem.take ctx.mu) *
        Assn.list (cBuf + ctx.off + ctx.mu) (ctx.cRem.drop ctx.mu) := by
    have hr : ctx.cRem = ctx.cRem.take ctx.mu ++ ctx.cRem.drop ctx.mu :=
      (List.take_append_drop ctx.mu ctx.cRem).symm
    conv_lhs => rw [hr]
    rw [Assn.list_append, Assn.list_append, hcs_len, List.length_take, Nat.min_eq_left hmu_rem,
      mul_assoc]
  sep_apply hsplit.le
  sep_step from (ctx.cCfg, ctx.G, ctx.χ, ctx.vNext, ctx.mu, ctx.cRem.take ctx.mu) with
    hout_len hout_nd hout_sub hout_card
  have hjoin : Assn.list cBuf ctx.csUsed * Assn.list (cBuf + ctx.off) outL *
        Assn.list (cBuf + ctx.off + ctx.mu) (ctx.cRem.drop ctx.mu) =
      Assn.list cBuf ((ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu) := by
    rw [Assn.list_append, Assn.list_append, List.length_append, hcs_len, hout_len, Nat.add_assoc]
  sep_apply hjoin.le
  have hcs_get : ∀ (t : ℕ) (ht : t < ctx.mu),
      ((ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu).getD (ctx.off + t) 0 =
        outL[t]'(by omega) := by
    intro t ht
    rw [List.getD_eq_getElem _ _ (by simp [hcs_len, hout_len]; omega),
      List.getElem_append_left (by simp [hcs_len, hout_len]; omega),
      List.getElem_append_right (by rw [hcs_len]; omega)]
    simp [hcs_len]
  have hcs_bounds : ∀ t < ctx.mu,
      1 ≤ ((ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu).getD (ctx.off + t) 0 ∧
      ((ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu).getD (ctx.off + t) 0 ≤ ctx.cCfg.κ := by
    intro t ht
    rw [hcs_get t ht]
    have hmem : outL[t]'(by omega) ∈ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.vNext :=
      hout_sub (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
    exact (EdgeGraph.mem_miss.mp hmem).1
  sep_step from (ctx.cCfg, ctx.G, ctx.χ, ctx.u, ctx.off, ctx.mu,
      (ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu, ctx.seenCL) with hhit_le hhit_iff
  sep_step
  · have hex_hit : ∃ c ∈ outL, 0 < ctx.seenCL.getD c 0 ∨ c ∈ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.u := by
      obtain ⟨t, ht, htor⟩ := hhit_iff.mp hcond
      rw [hcs_get t ht] at htor
      exact ⟨outL[t]'(by omega), List.getElem_mem (by omega), htor⟩
    sep_step
    exact fun _ => ⟨hex_hit, rfl⟩
  · have hhit0 : hit ≠ 1 := hcond
    have hall_ok : ∀ c ∈ outL,
        ctx.seenCL.getD c 0 = 0 ∧ c ∉ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.u := by
      intro c hc
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
      have hnot : ¬ (0 < ctx.seenCL.getD (((ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu).getD (ctx.off + t) 0) 0 ∨
          ((ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu).getD (ctx.off + t) 0 ∈ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.u) :=
        fun h => hhit0 (hhit_iff.mpr ⟨t, by omega, h⟩)
      rw [hcs_get t (by omega)] at hnot
      push Not at hnot
      exact ⟨by omega, hnot.2⟩
    obtain ⟨hqCap_ok, hqW_ok⟩ := hCap_cont outL hout_len hout_nd hout_sub hall_ok
    have hcs_lt_seen : ∀ t < ctx.mu,
        ((ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu).getD (ctx.off + t) 0 < ctx.seenCL.length := by
      intro t ht; have := (hcs_bounds t ht).2; omega
    have hdrop_take : (((ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu).drop ctx.off).take ctx.mu = outL := by
      rw [List.drop_append_of_le_length (by simp [hcs_len, hout_len]),
        List.drop_append_of_le_length (by omega), ← hcs_len, List.drop_length, List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    sep_step from (ctx.off, ctx.mu, ctx.k, ctx.qTail, ctx.qCap,
        (ctx.csUsed ++ outL) ++ ctx.cRem.drop ctx.mu, ctx.seenCL, ctx.qColUsed, ctx.qParUsed) with
      hseen'_len hseen'_iff
    rw [hdrop_take] at hseen'_iff ⊢
    have hne0 : qNew ≠ 0 := by omega
    sep_step
    · simp [hne0]
    · simp [hne0]
    · intro _; exact ⟨by omega, hqCap_ok, hall_ok, hseen'_len, hseen'_iff⟩

/-! ### `multiVizingFanLoopProg`: queue-driven expansion loop + cleanup -/

/-- Context bundled for `multiVizingFanLoopSpec`. -/
structure MultiFanLoopCtx where
  cCfg : ColoringCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  u : ℕ
  v : ℕ
  e : ℕ
  α : ℕ
  mu : ℕ
  vCap : ℕ
  cCap : ℕ
  qCap : ℕ
  st0 : MultiFanLoopSt

/-! ### `multiFanStepProg`: one queue-driven expansion step of Lemma A.3 -/

/-- One queue step of Lemma A.3: pops `(qCol[qHead], qPar[qHead])`, finds the edge `eNext` of
that color incident to `u` and its other endpoint `vNext`, and if `seenVertex[vNext] == 0` calls
`fAddLeaf`. Returns `0` on skip (`vNext` already in fan), `1` on stop (`fAddLeaf` returned `0`),
or `qNew + 1` on continue (`fAddLeaf` returned `qNew = qTail + mu`). -/
wram_def multiFanStepProg (fEdgeOfColor fOtherEnd fAddLeaf : ℕ)
    (cH, u, k, off, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qHead, qTail) {
  cCur := mem[qCol + qHead]
  pCur := mem[qPar + qHead]
  rEdge := fEdgeOfColor(cH, u, cCur)
  eNext := rEdge - 1
  vNext := fOtherEnd(cH, eNext, u)
  sv := mem[seenVertex + vNext]
  if sv == 0 {
    qNew := fAddLeaf(cH, u, vNext, eNext, pCur, k, off, mu,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qTail)
    if qNew == 0 {
      return 1
    } else {
      return qNew + 1
    }
  } else {
    return 0
  }
}

/-- Postcondition body of `multiFanStepSpec` for a specific output state `st'`. -/
def multiFanStepPostBody (w : ℕ) (ctx : MultiFanLoopCtx) (args : List ℕ) (ds : DictState)
    (res : ℕ) (ds' : DictState) (cH vBuf eBuf pBuf cBuf seenVertex seenColor qCol qPar : ℕ)
    (st' : MultiFanLoopSt) : Assn :=
  ⌜args = [cH, ctx.u, ctx.st0.acc.length, ctx.st0.acc.length * ctx.mu, ctx.mu,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
      ctx.st0.qHead, ctx.st0.qTail] ∧
    ds' = ds ∧
    st'.qHead = ctx.st0.qHead + 1 ∧
    MultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.u ctx.v ctx.e ctx.vCap ctx.cCap st' ∧
    (res = 0 → st'.acc.length = ctx.st0.acc.length ∧ st'.qTail = ctx.st0.qTail ∧ st'.done = 0) ∧
    (res = 1 → st'.acc.length = ctx.st0.acc.length + 1 ∧ st'.qTail = ctx.st0.qTail ∧ st'.done = 1) ∧
    (1 < res → st'.acc.length = ctx.st0.acc.length + 1 ∧
      st'.qTail = ctx.st0.qTail + ctx.mu ∧ res = st'.qTail + 1 ∧ st'.done = 0)⌝ *
  coloringDS w cH ctx.cCfg ctx.G ctx.χ ds *
  Assn.list vBuf st'.vL * Assn.list eBuf st'.eL * Assn.list pBuf st'.pL *
  Assn.list cBuf (st'.csUsed ++ st'.cRem) *
  Assn.list seenVertex st'.seenVL * Assn.list seenColor st'.seenCL *
  Assn.list qCol (st'.qColUsed ++ List.replicate (ctx.qCap - st'.qTail) 0) *
  Assn.list qPar (st'.qParUsed ++ List.replicate (ctx.qCap - st'.qTail) 0) *
  $ (if res = 0 then 350 * ctx.mu + 345 else 0 : ℕ)

/-- Specification of `multiFanStepProg` with exact skip-branch credit refund
`$ (if res = 0 then 350 * mu + 345 else 0)` so skips cost `O(1)` amortized time. -/
def multiFanStepSpec (w : ℕ) : OSpec DictState MultiFanLoopCtx where
  pre := fun ctx args ds =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ),
      ⌜args = [cH, ctx.u, ctx.st0.acc.length, ctx.st0.acc.length * ctx.mu, ctx.mu,
          vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
          ctx.st0.qHead, ctx.st0.qTail] ∧
        ctx.cCfg.mode = .multi ∧
        (∀ x y : ℕ, ctx.G.mult x y ≤ ctx.mu) ∧
        ctx.u < ctx.cCfg.n ∧ ctx.v < ctx.cCfg.n ∧
        ctx.e ∈ ctx.G.edges ∧ ctx.G.ends ctx.e = s(ctx.u, ctx.v) ∧ ctx.χ ctx.e = none ∧
        (∀ x < ctx.cCfg.n, ctx.G.deg x + ctx.mu ≤ ctx.cCfg.κ) ∧
        ctx.G.deg ctx.u ≤ ctx.vCap ∧ ctx.G.deg ctx.u + ctx.mu ≤ ctx.cCap ∧
        ctx.G.deg ctx.u ≤ ctx.qCap ∧
        ctx.st0.done = 0 ∧
        MultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.u ctx.v ctx.e ctx.vCap ctx.cCap ctx.st0⌝ *
      coloringDS w cH ctx.cCfg ctx.G ctx.χ ds *
      Assn.list vBuf ctx.st0.vL * Assn.list eBuf ctx.st0.eL * Assn.list pBuf ctx.st0.pL *
      Assn.list cBuf (ctx.st0.csUsed ++ ctx.st0.cRem) *
      Assn.list seenVertex ctx.st0.seenVL * Assn.list seenColor ctx.st0.seenCL *
      Assn.list qCol (ctx.st0.qColUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0) *
      Assn.list qPar (ctx.st0.qParUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0) *
      $ (350 * ctx.mu + 490 : ℕ)
  post := fun ctx args ds res ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ)
      (st' : MultiFanLoopSt),
      multiFanStepPostBody w ctx args ds res ds' cH vBuf eBuf pBuf cBuf seenVertex seenColor qCol qPar st'

theorem multiFanStepProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fOtherEnd fAddLeaf : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiFanStepProg fEdgeOfColor fOtherEnd fAddLeaf))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hAdd : OMeets (rdictOracle w dp isPriv) w p fAddLeaf
      ((multiFanAddLeafSpec w).withCost fun ctx _ => 350 * ctx.mu + 310)) :
    OMeets (rdictOracle w dp isPriv) w p f (multiFanStepSpec w) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ctx with hmode hμ hu hv he hends hnone hdeg hvCap hcCap hqCap hdone0 hL
  sep_words
  have hχ : ctx.G.IsPartialColoring ctx.cCfg.κ ctx.χ := by assumption
  have hW : ColoringWordOk w ctx.cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have hG_edges : ctx.G.edges = Finset.range ctx.cCfg.m := by assumption
  have hmu_pos : 1 ≤ ctx.mu :=
    le_trans (Finset.card_pos.mpr ⟨ctx.e, Finset.mem_filter.mpr ⟨he, hends⟩⟩) (hμ ctx.u ctx.v)
  have hdeg_u_lt_w : ctx.G.deg ctx.u + ctx.mu < 2 ^ w := by
    have := hdeg ctx.u hu; have := hW.κ_lt; omega
  have hinv0 := hdone0 ▸ hL.build
  have hqTail_deg : ctx.st0.qTail ≤ ctx.G.deg ctx.u - 1 :=
    hinv0.mul_le_deg_sub_one hχ he hends hnone
  have hqHead_lt : ctx.st0.qHead < ctx.st0.qTail := hinv0.qHead_lt_qTail hμ he hends hnone
  have hqTail_mul : ctx.st0.qTail = ctx.st0.acc.length * ctx.mu := by simpa using hinv0.qTail_eq
  have hk_lt_deg : ctx.st0.acc.length < ctx.G.deg ctx.u := by
    have : ctx.st0.acc.length ≤ ctx.st0.acc.length * ctx.mu := Nat.le_mul_of_pos_right _ hmu_pos
    omega
  have hqCol_len : ctx.st0.qColUsed.length = ctx.st0.qTail := hinv0.qCol_len
  have hqPar_len : ctx.st0.qParUsed.length = ctx.st0.qTail := hinv0.qPar_len
  have hqC_get : (ctx.st0.qColUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0)[ctx.st0.qHead]'(by
      simp [hqCol_len]; omega) = ctx.st0.qColUsed.getD ctx.st0.qHead 0 := by
    rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem ctx.st0.qColUsed 0 (by omega)]
  have hqP_get : (ctx.st0.qParUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0)[ctx.st0.qHead]'(by
      simp [hqPar_len]; omega) = ctx.st0.qParUsed.getD ctx.st0.qHead 0 := by
    rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem ctx.st0.qParUsed 0 (by omega)]
  obtain ⟨hp_lt, hc_in_p⟩ := hinv0.q_valid ctx.st0.qHead hqHead_lt
  simp only [↓reduceIte] at hp_lt
  have hc_bounds : 1 ≤ ctx.st0.qColUsed.getD ctx.st0.qHead 0 ∧
      ctx.st0.qColUsed.getD ctx.st0.qHead 0 ≤ ctx.cCfg.κ :=
    (EdgeGraph.mem_miss.mp (hinv0.colors_miss _ (List.getElem_mem hp_lt) hc_in_p)).1
  have hc_not_miss_u : ctx.st0.qColUsed.getD ctx.st0.qHead 0 ∉ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.u :=
    Finset.disjoint_left.mp (hinv0.init_disjoint_miss _ (by simpa using hp_lt)) hc_in_p
  sep_step; rw [hqC_get] at hcCur; subst hcCur
  sep_step; rw [hqP_get] at hpCur; subst hpCur
  sep_step from (ctx.cCfg, ctx.G, ctx.χ) with hr0 hrsome
  have hr_ne0 : rEdge ≠ 0 := fun h0 => hc_not_miss_u (hr0.mp h0)
  obtain ⟨heN_mem, hu_eN, hceN⟩ := (hrsome (rEdge - 1)).mp (by omega)
  have heN_lt_m : rEdge - 1 < ctx.cCfg.m := Finset.mem_range.mp (hG_edges ▸ heN_mem)
  sep_step
  sep_step from (ctx.cCfg, ctx.G, ctx.χ, ds) with heN_ends hvN_lt hvN_ne
  have hseenVL_len : ctx.st0.seenVL.length = ctx.cCfg.n := hinv0.seenVL_len
  have hsv_get : ctx.st0.seenVL[vNext]'(by omega) = ctx.st0.seenVL.getD vNext 0 :=
    (List.getD_eq_getElem ctx.st0.seenVL 0 (by omega)).symm
  sep_step
  sep_step
  · have hvN_not_mem : vNext ∉ ctx.st0.acc.map (·.vertex) := fun hm => by
      have hpos := (hinv0.seenVL_pos_iff vNext hvN_lt).mpr hm
      rw [← hsv_get] at hpos; omega
    have hCap_step := hL.cap_step hχ hdone0 he hends hnone hqCap hdeg_u_lt_w (vNext := vNext)
    have hdeg_vN : ctx.G.deg vNext + ctx.mu ≤ ctx.cCfg.κ := hdeg vNext hvN_lt
    have hvL_len : ctx.st0.vL.length = ctx.vCap := hL.vL_len
    have heL_len : ctx.st0.eL.length = ctx.vCap := hL.eL_len
    have hpL_len : ctx.st0.pL.length = ctx.vCap := hL.pL_len
    have hcs_len : ctx.st0.csUsed.length = ctx.st0.acc.length * ctx.mu := hL.cs_len
    have hcs_rem : ctx.st0.csUsed.length + ctx.st0.cRem.length = ctx.cCap := hL.cs_rem
    have hseenCL_len : ctx.st0.seenCL.length = ctx.cCfg.κ + 1 := hinv0.seenCL_len
    sep_step from (⟨ctx.cCfg, ctx.G, ctx.χ, ctx.u, vNext, rEdge - 1,
        ctx.st0.qParUsed.getD ctx.st0.qHead 0,
        ctx.st0.acc.length, ctx.st0.acc.length * ctx.mu, ctx.mu, ctx.st0.qTail,
        ctx.vCap, ctx.cCap, ctx.qCap,
        ctx.st0.vL, ctx.st0.eL, ctx.st0.pL, ctx.st0.csUsed, ctx.st0.cRem,
        ctx.st0.seenVL, ctx.st0.seenCL, ctx.st0.qColUsed, ctx.st0.qParUsed⟩ : MultiAddLeafCtx) with
      hout_len hout_nd hout_sub hout_card hqN_cases hqN_stop hqN_cont
    have hmu_rem : ctx.mu ≤ ctx.st0.cRem.length := by
      have h1 : ctx.st0.qTail + ctx.mu ≤ ctx.cCap :=
        le_trans (Nat.add_le_add_right (le_trans hqTail_deg (Nat.sub_le _ _)) ctx.mu) hcCap
      have h2 : ctx.st0.qTail + ctx.st0.cRem.length = ctx.cCap := by
        rw [hqTail_mul, ← hcs_len]; exact hcs_rem
      exact Nat.le_of_add_le_add_left (h2.symm ▸ h1)
    have hk_lt_vCap : ctx.st0.acc.length < ctx.vCap := lt_of_lt_of_le hk_lt_deg hvCap
    let leaf' : MultiFanLeaf ℕ ℕ :=
      ⟨vNext, rEdge - 1, outL.toFinset, ctx.st0.qParUsed.getD ctx.st0.qHead 0⟩
    sep_step
    · obtain ⟨hex_hit, hseen_eq⟩ := hqN_stop hcond_1
      have hL_stop := hL.step_stop hχ hdone0 hqHead_lt hk_lt_vCap hmu_rem
        heN_mem heN_ends hceN hvN_lt hvN_not_mem hout_len hout_nd hout_sub hseen_eq hex_hit
      simp only [hcond_1, ↓reduceIte]
      sep_step
      unfold multiFanStepPostBody
      sep_exists cH, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
        (⟨ctx.st0.acc ++ [leaf'], ctx.st0.qHead + 1, ctx.st0.qTail, 1,
          ctx.st0.vL.set ctx.st0.acc.length vNext, ctx.st0.eL.set ctx.st0.acc.length (rEdge - 1),
          ctx.st0.pL.set ctx.st0.acc.length (ctx.st0.qParUsed.getD ctx.st0.qHead 0),
          ctx.st0.csUsed ++ outL, ctx.st0.cRem.drop ctx.mu, ctx.st0.seenVL.set vNext 1, seenCL',
          ctx.st0.qColUsed, ctx.st0.qParUsed⟩ : MultiFanLoopSt)
    · obtain ⟨hqN_eq, _, hall_ok, hseen'_len, hseen'_iff⟩ := hqN_cont hcond_1
      subst hqN_eq
      have hL_cont := hL.step_continue hχ hdone0 hqHead_lt hk_lt_vCap hmu_rem
        heN_mem heN_ends hceN hvN_lt hvN_not_mem hout_len hout_nd hout_sub hall_ok hseen'_len hseen'_iff
      have hqTail'_deg : ctx.st0.qTail + ctx.mu ≤ ctx.G.deg ctx.u - 1 :=
        hL_cont.build.mul_le_deg_sub_one hχ he hends hnone
      have hqN1_lt_w : ctx.st0.qTail + ctx.mu + 1 < 2 ^ w := by omega
      simp only [hcond_1, ↓reduceIte]
      sep_step
      unfold multiFanStepPostBody
      sep_exists cH, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
        (⟨ctx.st0.acc ++ [leaf'], ctx.st0.qHead + 1, ctx.st0.qTail + ctx.mu, 0,
          ctx.st0.vL.set ctx.st0.acc.length vNext, ctx.st0.eL.set ctx.st0.acc.length (rEdge - 1),
          ctx.st0.pL.set ctx.st0.acc.length (ctx.st0.qParUsed.getD ctx.st0.qHead 0),
          ctx.st0.csUsed ++ outL, ctx.st0.cRem.drop ctx.mu, ctx.st0.seenVL.set vNext 1, seenCL',
          ctx.st0.qColUsed ++ outL,
          ctx.st0.qParUsed ++ List.replicate ctx.mu ctx.st0.acc.length⟩ : MultiFanLoopSt)
  · have hvN_mem : vNext ∈ ctx.st0.acc.map (·.vertex) :=
      (hinv0.seenVL_pos_iff vNext hvN_lt).mp (by rw [← hsv_get]; omega)
    have hL_skip := hL.step_skip hχ hdone0 hqHead_lt heN_mem heN_ends hceN hvN_mem
    sep_step
    unfold multiFanStepPostBody
    sep_exists cH, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
      (⟨ctx.st0.acc, ctx.st0.qHead + 1, ctx.st0.qTail, 0,
        ctx.st0.vL, ctx.st0.eL, ctx.st0.pL, ctx.st0.csUsed, ctx.st0.cRem,
        ctx.st0.seenVL, ctx.st0.seenCL, ctx.st0.qColUsed, ctx.st0.qParUsed⟩ : MultiFanLoopSt)

/-! ### `multiVizingFanLoopProg`: queue-driven expansion loop of Lemma A.3 -/

/-- Queue-driven expansion loop of Lemma A.3 starting from leaf 0 (`k = 1`, `off = mu`, `qHead = 0`,
`done = (qTail == 0)`), iterating `fStep` until `done = 1` and returning the leaf count `k`. -/
wram_def multiVizingFanLoopProg (fStep : ℕ)
    (cH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qTail) {
  k := 1
  off := mu
  qHead := 0
  done := qTail == 0
  while done == 0 {
    res := fStep(cH, u, k, off, mu,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qHead, qTail)
    qHead := qHead + 1
    if res == 1 {
      k := k + 1
      off := off + mu
      done := 1
    } else {
      if 1 < res {
        k := k + 1
        off := off + mu
        qTail := res - 1
      }
    }
  }
  return k
}

/-- Specification of `multiVizingFanLoopProg`: terminates with `MultiFanLoopInv` and `stFin.done = 1`
and returns `k = stFin.acc.length`. -/
def multiVizingFanLoopSpec (w : ℕ) : OSpec DictState MultiFanLoopCtx where
  pre := fun ctx args ds =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ),
      ⌜args = [cH, ctx.u, ctx.v, ctx.e, ctx.mu, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, ctx.st0.qTail] ∧
        ctx.cCfg.mode = .multi ∧
        (∀ x y : ℕ, ctx.G.mult x y ≤ ctx.mu) ∧
        ctx.u < ctx.cCfg.n ∧ ctx.v < ctx.cCfg.n ∧
        ctx.e ∈ ctx.G.edges ∧ ctx.G.ends ctx.e = s(ctx.u, ctx.v) ∧ ctx.χ ctx.e = none ∧
        ctx.α ∈ ctx.G.miss ctx.cCfg.κ ctx.χ ctx.u ∧
        (∀ x < ctx.cCfg.n, ctx.G.deg x + ctx.mu ≤ ctx.cCfg.κ) ∧
        ctx.G.deg ctx.u ≤ ctx.vCap ∧ ctx.G.deg ctx.u + ctx.mu ≤ ctx.cCap ∧
        ctx.G.deg ctx.u ≤ ctx.qCap ∧
        ctx.st0.acc.length = 1 ∧ ctx.st0.qHead = 0 ∧
        ctx.st0.done = (if ctx.st0.qTail = 0 then 1 else 0) ∧
        MultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.u ctx.v ctx.e ctx.vCap ctx.cCap ctx.st0⌝ *
      coloringDS w cH ctx.cCfg ctx.G ctx.χ ds *
      Assn.list vBuf ctx.st0.vL * Assn.list eBuf ctx.st0.eL * Assn.list pBuf ctx.st0.pL *
      Assn.list cBuf (ctx.st0.csUsed ++ ctx.st0.cRem) *
      Assn.list seenVertex ctx.st0.seenVL * Assn.list seenColor ctx.st0.seenCL *
      Assn.list qCol (ctx.st0.qColUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0) *
      Assn.list qPar (ctx.st0.qParUsed ++ List.replicate (ctx.qCap - ctx.st0.qTail) 0)
  post := fun ctx args ds k ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ)
      (stFin : MultiFanLoopSt),
      ⌜args = [cH, ctx.u, ctx.v, ctx.e, ctx.mu, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, ctx.st0.qTail] ∧
        ds' = ds ∧
        k = stFin.acc.length ∧ stFin.done = 1 ∧
        MultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.u ctx.v ctx.e ctx.vCap ctx.cCap stFin⌝ *
      coloringDS w cH ctx.cCfg ctx.G ctx.χ ds *
      Assn.list vBuf stFin.vL * Assn.list eBuf stFin.eL * Assn.list pBuf stFin.pL *
      Assn.list cBuf (stFin.csUsed ++ stFin.cRem) *
      Assn.list seenVertex stFin.seenVL * Assn.list seenColor stFin.seenCL *
      Assn.list qCol (stFin.qColUsed ++ List.replicate (ctx.qCap - stFin.qTail) 0) *
      Assn.list qPar (stFin.qParUsed ++ List.replicate (ctx.qCap - stFin.qTail) 0)

theorem multiVizingFanLoopProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fStep : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiVizingFanLoopProg fStep))
    (isPriv : ℕ → Bool)
    (hStep : OMeets (rdictOracle w dp isPriv) w p fStep (multiFanStepSpec w)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingFanLoopSpec w).withCost fun ctx _ =>
        900 * ctx.G.deg ctx.u + 500) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ctx with hmode hμ hu hv he hends hnone hα hdeg hvCap hcCap hqCap
    hst0_k hst0_qH hst0_done hst0_inv
  sep_words
  have hχ : ctx.G.IsPartialColoring ctx.cCfg.κ ctx.χ := by assumption
  have hW : ColoringWordOk w ctx.cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have hmu_pos : 1 ≤ ctx.mu :=
    le_trans (Finset.card_pos.mpr ⟨ctx.e, Finset.mem_filter.mpr ⟨he, hends⟩⟩) (hμ ctx.u ctx.v)
  have hdeg_u_lt_w : ctx.G.deg ctx.u + ctx.mu < 2 ^ w := by
    have := hdeg ctx.u hu; have := hW.κ_lt; omega
  have hst0_qTail_deg : ctx.st0.qTail ≤ ctx.G.deg ctx.u - 1 :=
    hst0_inv.build.mul_le_deg_sub_one hχ he hends hnone
  have hst0_qTail_eq : ctx.st0.qTail = if ctx.st0.done = 0 then ctx.mu else 0 := by
    have h := hst0_inv.build.qTail_eq; rw [hst0_k] at h; simpa using h
  sep_step; sep_step; sep_step; sep_step
  have hst0_mul : ctx.mu = ctx.st0.acc.length * ctx.mu := by rw [hst0_k, Nat.one_mul]
  have hStep' : OMeets (rdictOracle w dp isPriv) w p fStep (multiFanStepSpec w) := hStep
  unfold multiFanStepSpec multiFanStepPostBody at hStep'
  sep_while (fun (t : MultiFanLoopSt × ℕ) =>
    let st := t.1; let resV := t.2
    ⟨[cH, ctx.u, ctx.v, ctx.e, ctx.mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
      st.qTail, st.acc.length, st.acc.length * ctx.mu, st.qHead, st.done, resV],
      ds,
      MultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.u ctx.v ctx.e ctx.vCap ctx.cCap st,
      900 * (ctx.G.deg ctx.u - st.qTail) + 190 * (st.qTail - st.qHead) +
        (1 - st.done) * (360 * ctx.mu + 470) + 15,
      [coloringDS w cH ctx.cCfg ctx.G ctx.χ ds,
        Assn.list vBuf st.vL, Assn.list eBuf st.eL, Assn.list pBuf st.pL,
        Assn.list cBuf (st.csUsed ++ st.cRem),
        Assn.list seenVertex st.seenVL, Assn.list seenColor st.seenCL,
        Assn.list qCol (st.qColUsed ++ List.replicate (ctx.qCap - st.qTail) 0),
        Assn.list qPar (st.qParUsed ++ List.replicate (ctx.qCap - st.qTail) 0)]⟩)
    (fun t => (ctx.G.deg ctx.u - t.1.qHead) + (1 - t.1.done))
    from (ctx.st0, 0)
    with ⟨st, resV⟩
  · have hL : MultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.u ctx.v ctx.e ctx.vCap ctx.cCap st := by
      assumption
    have hdone0 : st.done = 0 := hcond
    have hinv0 := hdone0 ▸ hL.build
    have hqTail_deg : st.qTail ≤ ctx.G.deg ctx.u - 1 := hinv0.mul_le_deg_sub_one hχ he hends hnone
    have hqHead_lt : st.qHead < st.qTail := hinv0.qHead_lt_qTail hμ he hends hnone
    have hqTail_mul : st.qTail = st.acc.length * ctx.mu := by simpa using hinv0.qTail_eq
    have hk_lt_deg : st.acc.length < ctx.G.deg ctx.u := by
      have : st.acc.length ≤ st.acc.length * ctx.mu := Nat.le_mul_of_pos_right _ hmu_pos
      omega
    sep_step from (⟨ctx.cCfg, ctx.G, ctx.χ, ctx.u, ctx.v, ctx.e, ctx.α, ctx.mu,
        ctx.vCap, ctx.cCap, ctx.qCap, st⟩ : MultiFanLoopCtx) with
      hqH' hL' hres0 hres1 hresGt
    sep_step
    sep_step
    · obtain ⟨hk', hqT', hdn'⟩ := hres1 hcond_1
      have hmul_succ : st.acc.length * ctx.mu + ctx.mu = st'.acc.length * ctx.mu := by
        rw [hk', Nat.add_mul, Nat.one_mul]
      have hmul_w : st'.acc.length * ctx.mu < 2 ^ w := by
        rw [← hmul_succ, ← hqTail_mul]; omega
      sep_step; sep_step; sep_step
      have hres_ne0 : res ≠ 0 := by omega
      simp only [hres_ne0, ↓reduceIte]
      rw [hdone0, hqH', hqT', hdn']
      clear * - hqHead_lt hqTail_deg; push_cast; omega
    · sep_step
      · obtain ⟨hk', hqT', hres_eq, hdn'⟩ := hresGt hcond_2
        have hmul_succ : st.acc.length * ctx.mu + ctx.mu = st'.acc.length * ctx.mu := by
          rw [hk', Nat.add_mul, Nat.one_mul]
        have hmul_w : st'.acc.length * ctx.mu < 2 ^ w := by
          rw [← hmul_succ, ← hqTail_mul]; omega
        have hqT'_deg : st.qTail + ctx.mu ≤ ctx.G.deg ctx.u - 1 :=
          hqT' ▸ (hdn' ▸ hL'.build).mul_le_deg_sub_one hχ he hends hnone
        have hres_ne0 : res ≠ 0 := by omega
        sep_step; sep_step; sep_step
        simp only [hres_ne0, ↓reduceIte]
        rw [hdone0, hqH', hqT', hdn']
        clear * - hmu_pos hqHead_lt hqTail_deg hqT'_deg; push_cast; omega
      · have hres_zero : res = 0 := by omega
        obtain ⟨hk', hqT', hdn'⟩ := hres0 hres_zero
        simp only [hres_zero, ↓reduceIte]
        sep_step
        · rw [hdone0, hqH', hqT', hdn']
          clear * - hqHead_lt hqTail_deg; push_cast; omega
        · rw [hk']
  · have hL : MultiFanLoopInv ctx.cCfg ctx.G ctx.mu ctx.χ ctx.u ctx.v ctx.e ctx.vCap ctx.cCap st := by
      assumption
    have hdone1 : st.done = 1 := by have hd_le : st.done ≤ 1 := hL.build.done_le; omega
    have hinv1 := hdone1 ▸ hL.build
    have hqT_deg : st.qTail ≤ ctx.G.deg ctx.u - 1 := hinv1.mul_le_deg_sub_one hχ he hends hnone
    have hqH_le : st.qHead ≤ st.qTail := hinv1.qHead_le
    sep_step
    rw [hdone1]
    clear * - hqT_deg hqH_le; push_cast; omega
  · have hdone_le := hst0_inv.build.done_le
    by_cases hd : ctx.st0.done = 0
    · have hqt : ctx.st0.qTail = ctx.mu := by simpa [hd] using hst0_qTail_eq
      rw [hd, hqt, hst0_qH]
      clear * - hst0_qTail_deg hqt hmu_pos; push_cast; omega
    · have hd1 : ctx.st0.done = 1 := by omega
      have hqt : ctx.st0.qTail = 0 := by simpa [hd1] using hst0_qTail_eq
      rw [hd1, hqt, hst0_qH]
      clear * -; push_cast; omega

/-! ### `multiVizingFanProg`: Lemma A.3 on `ColoringDS` -/

/-- **Lemma A.3 (`multiVizingFan`, Appendix A.1)** on `ColoringDS`: builds an `α`-primed
multigraph Vizing fan `F` of uncolored edge `e = (u, v)` with `mu` missing colors per leaf into
`(vBuf, eBuf, pBuf, cBuf)`, restores `(seenVertex, seenColor, qCol, qPar)` to `Assn.free`, and
returns the leaf count `k`. -/
wram_def multiVizingFanProg (fAddLeaf fLoop fCleanup : ℕ)
    (cH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar) {
  qTail := fAddLeaf(cH, u, v, e, 0, 0, 0, mu,
    vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, 0)
  k := fLoop(cH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, qTail)
  km1 := k - 1
  qFin := km1 * mu
  dummy := fCleanup(vBuf, k, seenVertex, qCol, qPar, qFin, seenColor)
  return k
}

/-- Specification of `multiVizingFanProg` (Lemma A.3). -/
def multiVizingFanSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, G, χ, u, v, e, α, mu, vCap, cCap, qCap) args ds =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ),
      ⌜args = [cH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar] ∧
        cCfg.mode = .multi ∧
        (∀ x y : ℕ, G.mult x y ≤ mu) ∧
        u < cCfg.n ∧ v < cCfg.n ∧
        e ∈ G.edges ∧ G.ends e = s(u, v) ∧ χ e = none ∧
        α ∈ G.miss cCfg.κ χ u ∧
        (∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ) ∧
        G.deg u ≤ vCap ∧ G.deg u + mu ≤ cCap ∧ G.deg u ≤ qCap⌝ *
      coloringDS w cH cCfg G χ ds *
      Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
      Assn.free cBuf cCap *
      Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
      Assn.free qCol qCap * Assn.free qPar qCap
  post := fun (cCfg, G, χ, u, v, e, α, mu, vCap, cCap, qCap) args ds k ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ)
      (vL : List ℕ) (eL : List ℕ) (pL : List ℕ) (cL : List ℕ)
      (F : MultiVizingFan ℕ ℕ),
      ⌜args = [cH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar] ∧
        ds' = ds ∧
        G.IsMultiVizingFan cCfg.κ mu χ F ∧
        F.center = u ∧ F.prime = α ∧
        (∀ h, F.firstVertex h = v ∧ F.firstEdge h = e) ∧
        k = F.leaves.length ∧
        (k - 1) * mu ≤ G.deg u - 1 ∧
        vL.length = vCap ∧ eL.length = vCap ∧ pL.length = vCap ∧ cL.length = cCap ∧
        MultiFanBufs F mu vL eL pL cL⌝ *
      coloringDS w cH cCfg G χ ds *
      Assn.list vBuf vL * Assn.list eBuf eL * Assn.list pBuf pL * Assn.list cBuf cL *
      Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
      Assn.free qCol qCap * Assn.free qPar qCap

/-- Correctness and `O(deg(u) + mu)` oracle-time bound for `multiVizingFanProg` (Lemma A.3). -/
theorem multiVizingFanProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fAddLeaf fLoop fCleanup : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiVizingFanProg fAddLeaf fLoop fCleanup))
    (isPriv : ℕ → Bool)
    (hAdd : OMeets (rdictOracle w dp isPriv) w p fAddLeaf
      ((multiFanAddLeafSpec w).withCost fun ctx _ => 350 * ctx.mu + 310))
    (hLoop : OMeets (rdictOracle w dp isPriv) w p fLoop
      ((multiVizingFanLoopSpec w).withCost fun ctx _ => 900 * ctx.G.deg ctx.u + 500))
    (hClean : OMeets (rdictOracle w dp isPriv) w p fCleanup
      ((multiFanCleanupSpec.withCost fun x _ =>
        35 * x.2.1 + 55 * x.2.2.2.2.2.1 + 50).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingFanSpec w).withCost fun (_, G, _, u, _, _, _, mu, _, _, _) _ =>
        990 * G.deg u + 350 * mu + 960) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, G, χ, u, v, e, α, mu, vCap, cCap, qCap⟩ with
    hmode hμ hu hv he hends hnone hα hdeg hvCap hcCap hqCap
  sep_words
  have hχ : G.IsPartialColoring cCfg.κ χ := by assumption
  have hW : ColoringWordOk w cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have hmu_pos : 1 ≤ mu :=
    le_trans (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hends⟩⟩) (hμ u v)
  have hdeg_u_pos : 1 ≤ G.deg u :=
    Finset.card_pos.mpr ⟨e, EdgeGraph.mem_incident.mpr ⟨he, by rw [hends]; exact Sym2.mem_mk_left _ _⟩⟩
  have hdeg_u_lt_w : G.deg u + mu < 2 ^ w := by
    have := hdeg u hu; have := hW.κ_lt; omega
  have hdeg_v : G.deg v + mu ≤ cCfg.κ := hdeg v hv
  unfold Assn.free
  have hc0 : List.replicate cCap 0 = [] ++ List.replicate cCap 0 := rfl
  have hq0 : List.replicate qCap 0 = [] ++ List.replicate (qCap - 0) 0 := by simp
  rw [hc0, hq0]
  have hCap0 : ∀ outL : List ℕ, outL.length = mu → outL.Nodup →
      outL.toFinset ⊆ G.miss cCfg.κ χ v →
      (∀ c ∈ outL, (List.replicate (cCfg.κ + 1) 0).getD c 0 = 0 ∧ c ∉ G.miss cCfg.κ χ u) →
      0 + mu ≤ qCap ∧ 0 + mu < 2 ^ w := by
    intro outL hlen hnd hsub hall
    have hle := qTail_add_mu_le_deg_sub_one hχ he hends hnone List.nodup_nil
      (fun _ h => by cases h) hnd (fun _ _ h => by cases h)
      (fun c hc => Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp (hsub (List.mem_toFinset.mpr hc))).1)
      (fun c hc => (hall c hc).2)
    simp only [List.length_nil, hlen] at hle; omega
  sep_step from (⟨cCfg, G, χ, u, v, e, 0, 0, 0, mu, 0, vCap, cCap, qCap,
      List.replicate vCap 0, List.replicate vCap 0, List.replicate vCap 0,
      [], List.replicate cCap 0, List.replicate cCfg.n 0, List.replicate (cCfg.κ + 1) 0,
      [], []⟩ : MultiAddLeafCtx) with
    hout0_len hout0_nd hout0_sub hout0_card hq0_cases hq0_stop hq0_cont
  let leaf0 : MultiFanLeaf ℕ ℕ := ⟨v, e, outL.toFinset, 0⟩
  have hinv_init :
      MultiFanBuildInv cCfg G mu χ u v e [leaf0] 0
        (if qTail = 0 then 0 else 0 + mu)
        (if qTail = 0 then [] else [] ++ outL)
        (if qTail = 0 then [] else [] ++ List.replicate mu 0)
        ((List.replicate cCfg.n 0).set v 1) seenCL' (if qTail = 0 then 1 else 0) := by
    by_cases hq0 : qTail = 0
    · simp only [hq0, ↓reduceIte]
      obtain ⟨⟨c0, hc0_mem, hc0_or⟩, hseen0⟩ := hq0_stop hq0
      have hc0_miss : c0 ∈ G.miss cCfg.κ χ u := by
        rcases hc0_or with hpos | hm
        · have hc0_le : c0 ≤ cCfg.κ :=
            (EdgeGraph.mem_miss.mp (hout0_sub (List.mem_toFinset.mpr hc0_mem))).1.2
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at hpos; omega
        · exact hm
      rw [hseen0]
      exact MultiFanBuildInv.init_stop he hends hv hout0_len hout0_nd hout0_sub
        ⟨c0, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hc0_mem, hc0_miss⟩⟩
    · simp only [hq0, ↓reduceIte, Nat.zero_add, List.nil_append]
      obtain ⟨_, _, hall_ok, hseen_len, hseen_iff⟩ := hq0_cont hq0
      have hdisj0 : Disjoint outL.toFinset (G.miss cCfg.κ χ u) :=
        Finset.disjoint_left.mpr fun c hc => (hall_ok c (List.mem_toFinset.mp hc)).2
      refine MultiFanBuildInv.init_continue he hends hv hout0_len hout0_nd hout0_sub hdisj0
        (by simpa using hseen_len) (fun c hc => ?_)
      have h1 := hseen_iff c (by simp; omega)
      have h0 : ¬ 0 < (List.replicate (cCfg.κ + 1) 0).getD c 0 := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]; omega
      simpa [h0] using h1
  let st0 : MultiFanLoopSt :=
    { acc := [leaf0], qHead := 0,
      qTail := if qTail = 0 then 0 else 0 + mu,
      done := if qTail = 0 then 1 else 0,
      vL := (List.replicate vCap 0).set 0 v,
      eL := (List.replicate vCap 0).set 0 e,
      pL := (List.replicate vCap 0).set 0 0,
      csUsed := [] ++ outL, cRem := (List.replicate cCap 0).drop mu,
      seenVL := (List.replicate cCfg.n 0).set v 1, seenCL := seenCL',
      qColUsed := if qTail = 0 then [] else [] ++ outL,
      qParUsed := if qTail = 0 then [] else [] ++ List.replicate mu 0 }
  have hst0_inv : MultiFanLoopInv cCfg G mu χ u v e vCap cCap st0 := by
    refine ⟨hinv_init, ?_, by simp [st0], by simp [st0], by simp [st0],
      by simp [st0, hout0_len], by simp [st0, hout0_len]; omega, ?_, ?_, ?_, ?_⟩
    · intro l hl; simp [st0, leaf0] at hl; subst hl; exact hv
    · intro i hi; simp [st0] at hi; subst hi
      simp only [st0]; rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [leaf0]
    · intro i hi; simp [st0] at hi; subst hi
      simp only [st0]; rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [leaf0]
    · intro i hi; simp [st0] at hi; subst hi
      simp only [st0]; rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [leaf0]
    · intro i hi; simp [st0] at hi; subst hi
      simp [st0, leaf0, List.take_of_length_le (by omega : outL.length ≤ mu)]
  have hqTail_eq : qTail = st0.qTail := by
    rcases hq0_cases with h | h <;> simp [st0, h]
  have hst0_done : st0.done = if st0.qTail = 0 then 1 else 0 := by
    rcases hq0_cases with h | h <;> simp [st0, h]
  sep_step from (⟨cCfg, G, χ, u, v, e, α, mu, vCap, cCap, qCap, st0⟩ : MultiFanLoopCtx) with
    hk_eq hdone1 hLfin
  obtain ⟨hqTail_mul, _, hqTail_deg, hF, hF_first, hcL_len, hBufs,
    hsVL_len, hsCL_len, hqCU_len, hqPU_len,
    hv_lt_clean, hseenV_nz, hqCol_lt, hseenC_nz⟩ :=
    hLfin.to_post hχ hdone1 hmu_pos he hends hnone hα hvCap
  have hvL_fin : stFin.vL.length = vCap := hLfin.vL_len
  have heL_fin : stFin.eL.length = vCap := hLfin.eL_len
  have hpL_fin : stFin.pL.length = vCap := hLfin.pL_len
  have hk_le_deg : stFin.acc.length ≤ G.deg u := hF.length_le_deg
  have hkm1_mul_w : (stFin.acc.length - 1) * mu < 2 ^ w := by omega
  rw [hqTail_mul]
  sep_step
  sep_step
  rw [hk_eq]
  sep_step from (stFin.vL, stFin.acc.length, stFin.seenVL, stFin.qColUsed, stFin.qParUsed,
    (stFin.acc.length - 1) * mu, qCap, stFin.seenCL)
  rw [hsVL_len, hsCL_len]
  unfold Assn.free
  sep_step
  sep_exists cH, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar,
    stFin.vL, stFin.eL, stFin.pL, (stFin.csUsed ++ stFin.cRem),
    (⟨u, α, stFin.acc⟩ : MultiVizingFan ℕ ℕ)

/-- **Lemma A.3** (`multiVizingFanProg`) at `O(Δ)` oracle time (`990 * vCap + 350 * mu + 960` steps
for any capacity `vCap ≥ G.deg u`). -/
theorem lemma_A_3_prog {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fAddLeaf fLoop fCleanup : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiVizingFanProg fAddLeaf fLoop fCleanup))
    (isPriv : ℕ → Bool)
    (hAdd : OMeets (rdictOracle w dp isPriv) w p fAddLeaf
      ((multiFanAddLeafSpec w).withCost fun ctx _ => 350 * ctx.mu + 310))
    (hLoop : OMeets (rdictOracle w dp isPriv) w p fLoop
      ((multiVizingFanLoopSpec w).withCost fun ctx _ => 900 * ctx.G.deg ctx.u + 500))
    (hClean : OMeets (rdictOracle w dp isPriv) w p fCleanup
      ((multiFanCleanupSpec.withCost fun x _ =>
        35 * x.2.1 + 55 * x.2.2.2.2.2.1 + 50).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingFanSpec w).withCost fun (_, _, _, _, _, _, _, mu, vCap, _, _) _ =>
        990 * vCap + 350 * mu + 960) := by
  refine (multiVizingFanProg_omeets hf hp isPriv hAdd hLoop hClean).conseq ?_
    (fun _ _ _ _ _ => Assn.le_mul_gc _)
  rintro ⟨cCfg, G, χ, u, v, e, α, mu, vCap, cCap, qCap⟩ args ds
  simp only [OSpec.withCost, multiVizingFanSpec]
  rw [Assn.iSup_mul]; refine iSup_le fun cH => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun vBuf => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun eBuf => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun pBuf => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun cBuf => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun seenVertex => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun seenColor => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun qCol => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun qPar => ?_
  intro h c hpre
  have hcap : G.deg u ≤ vCap := by
    rcases hpre with ⟨_, _, _, _, _, _, _, hL1, _⟩
    rcases hL1 with ⟨_, _, _, _, _, _, _, hL2, _⟩
    rcases hL2 with ⟨_, _, _, _, _, _, _, hL3, _⟩
    rcases hL3 with ⟨_, _, _, _, _, _, _, hL4, _⟩
    rcases hL4 with ⟨_, _, _, _, _, _, _, hL5, _⟩
    rcases hL5 with ⟨_, _, _, _, _, _, _, hL6, _⟩
    rcases hL6 with ⟨_, _, _, _, _, _, _, hL7, _⟩
    rcases hL7 with ⟨_, _, _, _, _, _, _, hL8, _⟩
    rcases hL8 with ⟨_, _, _, _, _, _, _, hL9, _⟩
    rcases hL9 with ⟨_, _, _, _, _, _, _, hφ, _⟩
    exact hφ.1.2.2.2.2.2.2.2.2.2.2.1
  have hle_cr : ($ (990 * vCap + 350 * mu + 960 : ℤ)) ≤
      ($ (990 * G.deg u + 350 * mu + 960 : ℤ)) * Assn.gc := by
    have hdiff : (0 : ℤ) ≤ (990 * vCap + 350 * mu + 960) - (990 * G.deg u + 350 * mu + 960) := by
      omega
    rw [show (990 * vCap + 350 * mu + 960 : ℤ) = (990 * G.deg u + 350 * mu + 960) +
        ((990 * vCap + 350 * mu + 960) - (990 * G.deg u + 350 * mu + 960)) by omega,
      Assn.credits_add]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits hdiff)
  let base :=
    ⌜args = [cH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar] ∧
      cCfg.mode = .multi ∧ (∀ x y : ℕ, G.mult x y ≤ mu) ∧
      u < cCfg.n ∧ v < cCfg.n ∧
      e ∈ G.edges ∧ G.ends e = s(u, v) ∧ χ e = none ∧
      α ∈ G.miss cCfg.κ χ u ∧
      (∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ) ∧
      G.deg u ≤ vCap ∧ G.deg u + mu ≤ cCap ∧ G.deg u ≤ qCap⌝ *
    coloringDS w cH cCfg G χ ds *
    Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
    Assn.free cBuf cCap *
    Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
    Assn.free qCol qCap * Assn.free qPar qCap
  have hle_base : base ≤
      ⨆ cH, ⨆ vBuf, ⨆ eBuf, ⨆ pBuf, ⨆ cBuf, ⨆ seenVertex, ⨆ seenColor, ⨆ qCol, ⨆ qPar,
        ⌜args = [cH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar] ∧
          cCfg.mode = .multi ∧ (∀ x y : ℕ, G.mult x y ≤ mu) ∧
          u < cCfg.n ∧ v < cCfg.n ∧
          e ∈ G.edges ∧ G.ends e = s(u, v) ∧ χ e = none ∧
          α ∈ G.miss cCfg.κ χ u ∧
          (∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ) ∧
          G.deg u ≤ vCap ∧ G.deg u + mu ≤ cCap ∧ G.deg u ≤ qCap⌝ *
        coloringDS w cH cCfg G χ ds *
        Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
        Assn.free cBuf cCap *
        Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
        Assn.free qCol qCap * Assn.free qPar qCap :=
    Assn.le_iSup_of cH (Assn.le_iSup_of vBuf (Assn.le_iSup_of eBuf (Assn.le_iSup_of pBuf
      (Assn.le_iSup_of cBuf (Assn.le_iSup_of seenVertex (Assn.le_iSup_of seenColor
        (Assn.le_iSup_of qCol (Assn.le_iSup_of qPar le_rfl))))))))
  have hstep_le : base * ($ (990 * vCap + 350 * mu + 960 : ℤ)) ≤
      (⨆ cH, ⨆ vBuf, ⨆ eBuf, ⨆ pBuf, ⨆ cBuf, ⨆ seenVertex, ⨆ seenColor, ⨆ qCol, ⨆ qPar,
        ⌜args = [cH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar] ∧
          cCfg.mode = .multi ∧ (∀ x y : ℕ, G.mult x y ≤ mu) ∧
          u < cCfg.n ∧ v < cCfg.n ∧
          e ∈ G.edges ∧ G.ends e = s(u, v) ∧ χ e = none ∧
          α ∈ G.miss cCfg.κ χ u ∧
          (∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ) ∧
          G.deg u ≤ vCap ∧ G.deg u + mu ≤ cCap ∧ G.deg u ≤ qCap⌝ *
        coloringDS w cH cCfg G χ ds *
        Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
        Assn.free cBuf cCap *
        Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
        Assn.free qCol qCap * Assn.free qPar qCap) *
        ($ (990 * G.deg u + 350 * mu + 960 : ℤ)) * Assn.gc := by
    calc base * ($ (990 * vCap + 350 * mu + 960 : ℤ))
        ≤ base * (($ (990 * G.deg u + 350 * mu + 960 : ℤ)) * Assn.gc) :=
          Assn.mul_le_mul_of_le le_rfl hle_cr
      _ = base * ($ (990 * G.deg u + 350 * mu + 960 : ℤ)) * Assn.gc := by ac_rfl
      _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hle_base le_rfl) le_rfl
  exact hstep_le h c hpre

end Vizing.FanProg
