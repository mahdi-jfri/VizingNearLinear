module

public import Vizing.Sec3Prog.Alg1ForViewPrep
import Mathlib.Tactic.Linarith

/-!
# Setting up a per-copy `PathUF` `for`-loop state on a `BipView` (`Alg1ForViewSetup`)

Re-exports `Alg1ForViewPrep` (`ForViewLiveState`, `ForViewLiveInv`, `alg1ForViewLiveMem`,
`alg1ForViewPrep`) and proves the initialization and combined setup procedures
(`alg1ForViewInitUF`, `alg1ForViewSetup`) that initialize a copy's own `PathUF` structure from a
frozen base coloring `bipBaseFrozen`, a view `bipView`, the shared base `{α, β}` edge list
`baseAB`, and the copy's `Φ` list `phiArr`, in
`O((kBaseAB + numSets + colorCount χ_view α + colorCount χ_view β + |Φ| + 1) * (log₂ n + 1))`
steps without scanning `0 .. n - 1` or `0 .. m - 1`.

The `PathUF` structure realizes the `Õ(m / Δ)` `for` loop of Lemma 3.8 (`bipartite.tex:219`) on a
`bipView`, where naive alternating-path traversal takes `Θ((m / Δ)²)` time. See
`corrections/paper.md`, "Lemma 3.8, the for loop".
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

private theorem free_forScr_run_split' (base m : ℕ) :
    Assn.free (base + (8 * m + 2)) (19 * m + 2) =
      Assn.free (base + (8 * m + 2)) (14 * m) *
      Assn.free (base + (22 * m + 2)) m *
      Assn.free (base + (23 * m + 2)) m *
      Assn.free (base + (24 * m + 2)) (2 * m) *
      Assn.free (base + (26 * m + 2)) m *
      Assn.free (base + (27 * m + 2)) 2 := by
  have h1 : Assn.free (base + (8 * m + 2)) (19 * m + 2) =
      Assn.free (base + (8 * m + 2)) (14 * m) * Assn.free (base + (22 * m + 2)) (5 * m + 2) := by
    simpa [show base + (8 * m + 2) + 14 * m = base + (22 * m + 2) by omega,
      show 19 * m + 2 - 14 * m = 5 * m + 2 by omega] using
      free_split (a := base + (8 * m + 2)) (k := 14 * m) (n := 19 * m + 2) (by omega)
  have h2 : Assn.free (base + (22 * m + 2)) (5 * m + 2) =
      Assn.free (base + (22 * m + 2)) m * Assn.free (base + (23 * m + 2)) (4 * m + 2) := by
    simpa [show base + (22 * m + 2) + m = base + (23 * m + 2) by omega,
      show 5 * m + 2 - m = 4 * m + 2 by omega] using
      free_split (a := base + (22 * m + 2)) (k := m) (n := 5 * m + 2) (by omega)
  have h3 : Assn.free (base + (23 * m + 2)) (4 * m + 2) =
      Assn.free (base + (23 * m + 2)) m * Assn.free (base + (24 * m + 2)) (3 * m + 2) := by
    simpa [show base + (23 * m + 2) + m = base + (24 * m + 2) by omega,
      show 4 * m + 2 - m = 3 * m + 2 by omega] using
      free_split (a := base + (23 * m + 2)) (k := m) (n := 4 * m + 2) (by omega)
  have h4 : Assn.free (base + (24 * m + 2)) (3 * m + 2) =
      Assn.free (base + (24 * m + 2)) (2 * m) * Assn.free (base + (26 * m + 2)) (m + 2) := by
    simpa [show base + (24 * m + 2) + 2 * m = base + (26 * m + 2) by omega,
      show 3 * m + 2 - 2 * m = m + 2 by omega] using
      free_split (a := base + (24 * m + 2)) (k := 2 * m) (n := 3 * m + 2) (by omega)
  have h5 : Assn.free (base + (26 * m + 2)) (m + 2) =
      Assn.free (base + (26 * m + 2)) m * Assn.free (base + (27 * m + 2)) 2 := by
    simpa [show base + (26 * m + 2) + m = base + (27 * m + 2) by omega,
      show m + 2 - m = 2 by omega] using
      free_split (a := base + (26 * m + 2)) (k := m) (n := m + 2) (by omega)
  rw [h1, h2, h3, h4, h5]; simp only [mul_assoc]

/-! ### 2. `alg1ForViewInitUF`: initialize `act`, `inc`, and `PathUF` for step-by-step `for` loop -/

/-- Initialize `act`, `inc`, and `PathUF` from prepared arrays in `forScr`. -/
wram_def alg1ForViewInitUF (fInitAI fInitAB : ℕ) (m, kAB, kPhi, V, forScr) {
  bitBase := forScr + (m + 2)
  luBase := forScr + (6 * m + 2)
  lvBase := forScr + (7 * m + 2)
  ufA := forScr + (8 * m + 2)
  ebBase := forScr + (22 * m + 2)
  actBase := forScr + (23 * m + 2)
  incBase := forScr + (24 * m + 2)
  r := fInitAI(luBase, lvBase, actBase, incBase, kAB, kPhi)
  r := fInitAB(ufA, V, ebBase, luBase, lvBase, bitBase, kAB)
  return 0
}

/-- Input data for `alg1ForViewInitUF`. -/
structure Alg1ForViewInitUFData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  stMid : BipExtState (Fin cfg.m)
  U : Finset (Fin cfg.m)
  χ₀ : Fin cfg.m → Option ℕ
  vNodeBase : ℕ
  kAB : ℕ
  V : ℕ
  phiL : List ℕ
  eList : List ℕ
  abBits : List ℕ
  eu : List ℕ
  ev : List ℕ
  vNode : List ℕ
  actBuf : List ℕ
  lu : List ℕ
  lv : List ℕ

def Alg1ForViewInitUFData.toPrepAB (D : Alg1ForViewInitUFData) : Alg1ForPrepABData where
  cfg := D.cfg
  G := D.G
  χ := D.stMid.χ
  α := D.stMid.α
  β := D.stMid.β
  Φ := D.stMid.Φ
  phiL := D.phiL

def alg1ForViewInitUFSpec : Spec Alg1ForViewInitUFData where
  pre D args := ⨆ (forScr : ℕ),
    ⌜args = [D.cfg.m, D.kAB, D.phiL.length, D.V, forScr] ∧
      D.G.edges = Finset.univ ∧ D.G.toSimpleGraph.IsBipartite ∧ D.G.IsMatching D.U ∧
      D.stMid.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.stMid.β ∈ Finset.Icc 1 D.cfg.Δ ∧ D.stMid.α ≠ D.stMid.β ∧
      WhileInv D.G D.cfg.Δ D.U D.χ₀ D.stMid.α D.stMid.β D.stMid ∧
      Alg1ForPrepPost D.toPrepAB D.kAB D.V D.eList D.abBits D.eu D.ev D.vNode D.actBuf D.lu D.lv⌝ *
    (forScr ↦ D.V) *
    Assn.list D.vNodeBase D.vNode *
    alg1ForPrepMem forScr D.cfg.m D.kAB D.eList D.abBits D.eu D.ev D.actBuf D.lu D.lv *
    Assn.free (forScr + (8 * D.cfg.m + 2)) (19 * D.cfg.m + 2)
  post D args v := ⨆ (forScr : ℕ)
      (L : ForViewLiveState D.G D.cfg.Δ D.stMid.α D.stMid.β),
    ⌜args = [D.cfg.m, D.kAB, D.phiL.length, D.V, forScr] ∧ v = 0 ∧
      L.kAB = D.kAB ∧ L.kPhi = D.phiL.length ∧ L.M.V = D.V ∧
      L.fSt = initForLoopState D.stMid ∧ L.forIdx = 0 ∧
      ForViewLiveInv D.G D.cfg.Δ D.stMid.α D.stMid.β D.stMid.Φ D.stMid.χ L⌝ *
    alg1ForViewLiveMem D.vNodeBase forScr D.cfg.n D.cfg.m L

theorem alg1ForViewInitUF_meets {w : ℕ} {p : Program} {f fInitAI fInitAB K1 K2 : ℕ}
    (hw : 26 < 2 ^ w)
    (hp : p.procs[f]? = some (alg1ForViewInitUF fInitAI fInitAB))
    (h1 : ∀ n m, Meets w p fInitAI (pathUFInitActIncSpec (n := n) (m := m) |>.withCost
      fun x _ => K1 * (x.2.2.2.2 + 1)))
    (h2 : ∀ n m, Meets w p fInitAB (pathUFInitABSpec (n := n) (m := m) |>.withCost
      fun x _ => K2 * (x.M.V + (x.kAB + 1) * (Nat.log 2 x.M.V + 1)))) :
    Meets w p f (alg1ForViewInitUFSpec.withCost fun D _ =>
      (K1 + 3 * K2 + 20) * ((D.kAB + D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 160) := by
  sep_enter D with huniv hbip hU hα hβ hαβ hWInv hPrep
  dsimp only [Alg1ForViewInitUFData.toPrepAB] at hPrep
  have hrun_list : Assn.free (forScr + (8 * D.cfg.m + 2)) (19 * D.cfg.m + 2) =
      Assn.list (forScr + (8 * D.cfg.m + 2)) (List.replicate (19 * D.cfg.m + 2) 0) := rfl
  sep_apply hrun_list.le
  sep_words
  have hrun_end : forScr + (8 * D.cfg.m + 2) + (19 * D.cfg.m + 2) ≤ 2 ^ w := by
    have hne : List.replicate (19 * D.cfg.m + 2) 0 ≠ [] := by simp
    simpa only [List.length_replicate] using
      ‹List.replicate (19 * D.cfg.m + 2) 0 ≠ [] →
        forScr + (8 * D.cfg.m + 2) + (List.replicate (19 * D.cfg.m + 2) 0).length ≤ 2 ^ w› hne
  sep_apply hrun_list.symm.le
  -- Construct `M : PathUFMap D.cfg.n D.cfg.m` from `hPrep`!
  set K := D.kAB + D.phiL.length
  have hK_le : K ≤ D.cfg.m := hPrep.K_le
  have hV_le_2K : D.V ≤ 2 * K := by simpa [hPrep.eList_len] using hPrep.vNodeInv.v_le_cap
  have hV_le_n : D.V ≤ D.cfg.n := hPrep.vNodeInv.v_le_n
  let M : PathUFMap D.cfg.n D.cfg.m :=
    { V := D.V
      K := K
      actVert := D.actBuf.take D.V
      edgeId := D.eList
      edgeLU := D.lu
      edgeLV := D.lv
      actVert_len := hPrep.vNodeInv.take_length
      actVert_lt := hPrep.vNodeInv.lt_n
      actVert_nodup := hPrep.vNodeInv.nodup
      edgeId_len := hPrep.eList_len
      edgeId_lt := hPrep.eList_lt
      edgeId_nodup := hPrep.eList_nd
      edgeLU_len := by rw [hPrep.lu_len, hPrep.eList_len]
      edgeLV_len := by rw [hPrep.lv_len, hPrep.eList_len]
      edgeLU_lt := fun i hi => (hPrep.map_spec i (by rw [hPrep.eList_len]; exact hi)).1
      edgeLV_lt := fun i hi => (hPrep.map_spec i (by rw [hPrep.eList_len]; exact hi)).2.1 }
  have hMG : M.MatchesGraph D.G := by
    intro i hi
    refine ⟨by rw [huniv]; exact Finset.mem_univ _, ?_⟩
    have hiE : i < D.eList.length := by rw [hPrep.eList_len]; exact hi
    obtain ⟨hu, hv, he, hends⟩ := hPrep.ends_spec i hiE
    obtain ⟨hlu, hlv, hactU, hactV⟩ := hPrep.map_spec i hiE
    have hgvU : (M.globV (M.edgeLU.getD i 0) (M.edgeLU_lt i hi)).1 = D.eu.getD i 0 := by
      dsimp only [PathUFMap.globV, M]
      have hactLen : D.actBuf.length = 2 * K := by
        have := hPrep.vNodeInv.actBuf_len; rw [hPrep.eList_len] at this; exact this
      rw [List.getElem_take, ← List.getD_eq_getElem D.actBuf (n := D.lu.getD i 0) 0 (by rw [hactLen]; omega)]
      exact hactU
    have hgvV : (M.globV (M.edgeLV.getD i 0) (M.edgeLV_lt i hi)).1 = D.ev.getD i 0 := by
      dsimp only [PathUFMap.globV, M]
      have hactLen : D.actBuf.length = 2 * K := by
        have := hPrep.vNodeInv.actBuf_len; rw [hPrep.eList_len] at this; exact this
      rw [List.getElem_take, ← List.getD_eq_getElem D.actBuf (n := D.lv.getD i 0) 0 (by rw [hactLen]; omega)]
      exact hactV
    have hge : M.globE i hi = ⟨D.eList.getD i 0, he⟩ :=
      Fin.ext (by dsimp only [PathUFMap.globE, M]; rw [List.getD_eq_getElem _ _ hiE])
    rw [hge, hends]
    congr 1
    · exact Fin.ext hgvU.symm
    · exact Fin.ext hgvV.symm
  have hphiMatch : D.G.IsMatching D.stMid.Φ := hU.subset hWInv.Phi_sub
  have hphiMem' : ∀ j < D.phiL.length, ∀ hK : D.kAB + j < M.K, M.globE (D.kAB + j) hK ∈ D.stMid.Φ := by
    intro j hj hK
    obtain ⟨he, hmem⟩ := hPrep.phi_mem j hj
    have hfin : M.globE (D.kAB + j) hK = ⟨D.eList.getD (D.kAB + j) 0, he⟩ :=
      Fin.ext (by dsimp only [PathUFMap.globE, M]; rw [List.getD_eq_getElem _ _ (by rw [hPrep.eList_len]; exact hK)])
    rwa [hfin]
  have hphiSurj' : ∀ e ∈ D.stMid.Φ, ∃ j, ∃ hj : j < D.phiL.length, M.globE (D.kAB + j) (by dsimp [M, K]; omega) = e := by
    intro e heΦ
    obtain ⟨j, hj, hge⟩ := hPrep.phi_surj e heΦ
    have hj' : j < D.phiL.length := hj
    refine ⟨j, hj', Fin.ext ?_⟩
    dsimp only [PathUFMap.globE, M]
    rw [← List.getD_eq_getElem _ _ (by rw [hPrep.eList_len]; dsimp; omega)]
    exact hge
  have htrack : ∀ e ∈ D.G.edges, D.stMid.χ e = some D.stMid.α ∨ D.stMid.χ e = some D.stMid.β →
      ∃ i, ∃ hi : i < D.kAB, M.globE i (lt_of_lt_of_le hi (by dsimp [M, K]; omega)) = e := by
    intro e _ hcol
    obtain ⟨i, hi, hge⟩ := hPrep.ab_surj e hcol
    refine ⟨i, hi, Fin.ext ?_⟩
    dsimp only [PathUFMap.globE, M]
    rw [← List.getD_eq_getElem _ _ (by rw [hPrep.eList_len]; dsimp [Alg1ForViewInitUFData.toPrepAB]; omega)]
    exact hge
  have hbits : ∀ i (hi : i < D.kAB), D.abBits.getD i 0 < 2 ∧
      D.stMid.χ (M.globE i (lt_of_lt_of_le hi (by dsimp [M, K]; omega))) =
        some (colorOfBit D.stMid.α D.stMid.β (D.abBits.getD i 0)) := by
    intro i hi
    obtain ⟨hb, he, hcol⟩ := hPrep.abBits_spec i hi
    refine ⟨hb, ?_⟩
    have hfin : M.globE i (lt_of_lt_of_le hi (by dsimp [M, K]; omega)) = ⟨D.eList.getD i 0, he⟩ :=
      Fin.ext (by dsimp only [PathUFMap.globE, M]; rw [List.getD_eq_getElem _ _ (by rw [hPrep.eList_len]; dsimp [Alg1ForViewInitUFData.toPrepAB]; omega)])
    rwa [hfin]
  let initAB : PathUFInitABData D.cfg.n D.cfg.m :=
    { M := M, G := D.G, Δ := D.cfg.Δ, α := D.stMid.α, β := D.stMid.β,
      χ_mid := D.stMid.χ, kAB := D.kAB, abBits := D.abBits }
  have hInitABVal : initAB.Valid :=
    ⟨hMG, hWInv.isPartial, hα, hβ, hαβ, by dsimp [initAB, M, K]; omega,
     hPrep.abBits_len, hbits, htrack⟩
  -- Unpack `alg1ForPrepMem` to expose `bitBase, luBase, lvBase`, and split `forScr` run region.
  have hactL : D.actBuf.length = 2 * K := by
    have := hPrep.vNodeInv.actBuf_len; rw [hPrep.eList_len] at this; exact this
  have hluL : D.lu.length = K := by rw [hPrep.lu_len, hPrep.eList_len]
  have hlvL : D.lv.length = K := by rw [hPrep.lv_len, hPrep.eList_len]
  have hprep_unf : alg1ForPrepMem forScr D.cfg.m D.kAB D.eList D.abBits D.eu D.ev D.actBuf D.lu D.lv =
      Assn.list (forScr + 1) D.eList * Assn.free (forScr + 1 + K) (D.cfg.m + 1 - K) *
      Assn.list (forScr + (D.cfg.m + 2)) D.abBits * Assn.free (forScr + (D.cfg.m + 2) + D.kAB) (D.cfg.m - D.kAB) *
      alg1PrepEndsMem forScr D.cfg.m D.eu D.ev *
      Assn.list (forScr + (4 * D.cfg.m + 2)) D.actBuf *
      Assn.free (forScr + (4 * D.cfg.m + 2) + 2 * K) (2 * D.cfg.m - 2 * K) *
      Assn.list (forScr + (6 * D.cfg.m + 2)) M.edgeLU *
      Assn.free (forScr + (6 * D.cfg.m + 2) + K) (D.cfg.m - K) *
      Assn.list (forScr + (7 * D.cfg.m + 2)) M.edgeLV *
      Assn.free (forScr + (7 * D.cfg.m + 2) + K) (D.cfg.m - K) := by
    unfold alg1ForPrepMem alg1PrepABMem alg1PrepMapMem
    rw [hPrep.eList_len, hactL, hluL, hlvL]
    simp only [mul_assoc]; rfl
  sep_apply hprep_unf.le
  sep_apply (free_forScr_run_split' forScr D.cfg.m).le
  sep_apply (free_split (a := forScr + (8 * D.cfg.m + 2)) (k := 7 * D.V) (n := 14 * D.cfg.m) (by omega)).le
  sep_apply (free_split (a := forScr + (22 * D.cfg.m + 2)) (k := K) (n := D.cfg.m) (by omega)).le
  sep_apply (free_split (a := forScr + (23 * D.cfg.m + 2)) (k := D.phiL.length) (n := D.cfg.m) (by omega)).le
  sep_apply (free_split (a := forScr + (24 * D.cfg.m + 2)) (k := D.V) (n := 2 * D.cfg.m) (by omega)).le
  sep_apply (free_split (a := forScr + (26 * D.cfg.m + 2)) (k := K) (n := D.cfg.m) (by omega)).le
  -- Compute pointers and call `fInitAI` and `fInitAB`!
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have h1' := h1 D.cfg.n D.cfg.m
  have h2' := h2 D.cfg.n D.cfg.m
  sep_step from (M, D.G, D.stMid.Φ, D.kAB, D.phiL.length) with hincL hincSpec
  sep_step from initAB with hGInit
  -- Bridge `partialABColoring ... kAB kAB` to `D.stMid.χ` on `G.edges`!
  have hGInv0 : PathUFGraphInv M D.G D.cfg.Δ D.stMid.α D.stMid.β D.stMid.χ st eb := by
    dsimp only [initAB] at hGInit
    have heq_on : ∀ e ∈ D.G.edges,
        partialABColoring M D.stMid.α D.stMid.β D.stMid.χ D.kAB D.kAB e = D.stMid.χ e :=
      fun e he => partialABColoring_eq_self (by dsimp [M, K]; omega) htrack he
    have hmiss_eq : ∀ v, D.G.miss D.cfg.Δ (partialABColoring M D.stMid.α D.stMid.β D.stMid.χ D.kAB D.kAB) v =
        D.G.miss D.cfg.Δ D.stMid.χ v := by
      intro v; ext c; rw [mem_miss, mem_miss]
      exact ⟨fun ⟨hc, hno⟩ => ⟨hc, fun e heE hve hce => hno e heE hve ((heq_on e heE).trans hce)⟩,
             fun ⟨hc, hno⟩ => ⟨hc, fun e heE hve hce => hno e heE hve ((heq_on e heE).symm.trans hce)⟩⟩
    exact {
      matchesGraph := hGInit.matchesGraph
      isPartial := hWInv.isPartial
      hα := hGInit.hα
      hβ := hGInit.hβ
      hαβ := hGInit.hαβ
      rep_lt := hGInit.rep_lt
      rep_rep := hGInit.rep_rep
      par_lt := hGInit.par_lt
      ep_lt := hGInit.ep_lt
      ms_lt := hGInit.ms_lt
      edgeBase_len := hGInit.edgeBase_len
      edgeBase_lt := hGInit.edgeBase_lt
      ab_tracked := fun e he hab => by rw [← heq_on e he] at hab; exact hGInit.ab_tracked e he hab
      edge_decode_zero := fun i hi h0 => by
        have hd := hGInit.edge_decode_zero i hi h0
        rw [heq_on _ (hMG i hi).1] at hd; exact hd
      edge_decode_pos := fun i hi hp => by
        have hd := hGInit.edge_decode_pos i hi hp
        rw [heq_on _ (hMG i hi).1] at hd; exact hd
      comps := fun r hr hrr => by
        rcases hGInit.comps r hr hrr with hcyc | hpath
        · left
          intro x hx hS
          simp only [← hmiss_eq]; exact hcyc x hx hS
        · right
          obtain ⟨he1, he2, P, vs, hMax, hWalk, hHead, hLast, hNd, hMem, hSz1, hSzGt⟩ := hpath
          refine ⟨he1, he2, P, vs, ?_, hWalk, hHead, hLast, hNd, hMem, hSz1, ?_⟩
          · refine ⟨⟨hMax.1.1, ?_⟩, ?_, ?_⟩
            · rcases hMax.1.2 with halt | halt
              · left; exact fun i hi => (heq_on P[i] (hWalk.2 i hi).1).symm.trans (halt i hi)
              · right; exact fun i hi => (heq_on P[i] (hWalk.2 i hi).1).symm.trans (halt i hi)
            · intro hnil; simp only [← hmiss_eq]; exact hMax.2.1 hnil
            · intro hne; simp only [← hmiss_eq]; exact hMax.2.2 hne
          · intro hgt
            simp only [← hmiss_eq]
            exact hSzGt hgt }
  -- Package `L : ForViewLiveState` and prove `ForViewLiveInv`!
  let L : ForViewLiveState D.G D.cfg.Δ D.stMid.α D.stMid.β :=
    { M := M
      kAB := D.kAB
      kPhi := D.phiL.length
      fSt := initForLoopState D.stMid
      ufSt := st
      eb := eb
      act := List.replicate D.phiL.length 1
      inc := inc
      abBits := D.abBits
      eu := D.eu
      ev := D.ev
      vNode := D.vNode
      actBuf := D.actBuf
      out := List.replicate K 0
      forIdx := 0 }
  have hpufInv : (L.toForState D.stMid.Φ D.stMid.χ).Inv :=
    ⟨hbip, hphiMatch, rfl, forInv_init hWInv, hGInv0, List.length_replicate, hincL,
     fun j hj => hphiMem' j hj (by dsimp [ForViewLiveState.toForState, L, M, K] at hj ⊢; omega), hphiSurj',
     fun j hj => by
       have hj' : j < D.phiL.length := hj
       have hget : (List.replicate D.phiL.length 1).getD j 0 = 1 := by
         rw [List.getD_eq_getElem _ _ (by simp; exact hj')]; simp
       refine ⟨⟨fun _ => hphiMem' j hj' _, fun _ => hget⟩, by dsimp [ForViewLiveState.toForState, L]; rw [hget]; omega⟩,
     fun x hx => by
       dsimp only [ForViewLiveState.toForState, L] at hx ⊢
       exact ⟨fun h0 j hj => (hincSpec x hx).1 h0 j hj (by dsimp [M, K]; omega),
         fun b hb => let ⟨hb_lt, hmem⟩ := (hincSpec x hx).2 b hb; ⟨hb_lt, hmem (by dsimp [M, K]; omega)⟩⟩⟩
  have heb_zero : ∀ i (hi : i < L.M.K), L.eb.getD i 0 = 0 → L.fSt.χ (L.M.globE i hi) = none := by
    intro i hi h0
    by_cases hilt : i < D.kAB
    · obtain ⟨_, hcol⟩ := hbits i hilt
      have hne := hGInv0.edge_decode_zero i hi h0
      have h1 : D.stMid.χ (L.M.globE i hi) = some (colorOfBit D.stMid.α D.stMid.β (D.abBits.getD i 0)) := hcol
      have hb2 := (hbits i hilt).1
      rcases (by omega : D.abBits.getD i 0 = 0 ∨ D.abBits.getD i 0 = 1) with hb0 | hb1
      · rw [hb0] at h1; exact absurd (by simpa [colorOfBit] using h1) hne.1
      · rw [hb1] at h1; exact absurd (by simpa [colorOfBit] using h1) hne.2
    · have hj : i - D.kAB < D.phiL.length := by dsimp [L, M, K] at hi ⊢; omega
      have hmem : L.M.globE i hi ∈ D.stMid.Φ := by
        have hfin : L.M.globE i hi = M.globE (D.kAB + (i - D.kAB)) (by dsimp [M, K]; omega) := by
          apply Fin.ext; simp [L, PathUFMap.globE, show D.kAB + (i - D.kAB) = i by omega]
        rw [hfin]; exact hphiMem' (i - D.kAB) hj _
      by_contra hne
      exact Finset.disjoint_left.mp hWInv.disjoint hmem ((hWInv.C_eq _ (hWInv.Phi_sub hmem)).mp hne)
  have hLiveInv : ForViewLiveInv D.G D.cfg.Δ D.stMid.α D.stMid.β D.stMid.Φ D.stMid.χ L :=
    ⟨hK_le, hPrep.abBits_len, by rw [hPrep.eu_len, hPrep.eList_len],
     by rw [hPrep.ev_len, hPrep.eList_len], List.length_replicate,
     by simpa [L, M, K, hPrep.eList_len, Alg1ForViewInitUFData.toPrepAB] using hPrep.vNodeInv,
     hpufInv, Nat.zero_le _, fun j hj => by dsimp only [L] at hj; omega, heb_zero,
     fun _ _ => rfl,
     fun e hcol => by
       rcases hcol with h1 | h2 | h3
       · obtain ⟨i, hi, hge⟩ := htrack e (by rw [huniv]; exact Finset.mem_univ _) (Or.inl h1)
         exact ⟨i, lt_of_lt_of_le hi (by dsimp [L, M, K]; omega), hge⟩
       · obtain ⟨i, hi, hge⟩ := htrack e (by rw [huniv]; exact Finset.mem_univ _) (Or.inr h2)
         exact ⟨i, lt_of_lt_of_le hi (by dsimp [L, M, K]; omega), hge⟩
       · obtain ⟨j, hj, hge⟩ := hphiSurj' e h3
         exact ⟨D.kAB + j, by dsimp [L, M, K]; omega, hge⟩,
     fun ch₀ => rfl⟩
  -- Fold everything back into `alg1ForViewLiveMem`!
  sep_apply hprep_unf.symm.le
  have hout_eq : Assn.free (forScr + (26 * D.cfg.m + 2)) K =
      Assn.list (forScr + (26 * D.cfg.m + 2)) L.out := rfl
  sep_apply hout_eq.le
  have hfold_live :
      (forScr ↦ D.V) * Assn.list D.vNodeBase D.vNode *
      alg1ForPrepMem forScr D.cfg.m D.kAB D.eList D.abBits D.eu D.ev D.actBuf D.lu D.lv *
      pathUF (forScr + (8 * D.cfg.m + 2)) D.V st *
      Assn.free (forScr + (8 * D.cfg.m + 2) + 7 * D.V) (14 * D.cfg.m - 7 * D.V) *
      Assn.list (forScr + (22 * D.cfg.m + 2)) eb *
      Assn.free (forScr + (22 * D.cfg.m + 2) + K) (D.cfg.m - K) *
      Assn.list (forScr + (23 * D.cfg.m + 2)) (List.replicate D.phiL.length 1) *
      Assn.free (forScr + (23 * D.cfg.m + 2) + D.phiL.length) (D.cfg.m - D.phiL.length) *
      Assn.list (forScr + (24 * D.cfg.m + 2)) inc *
      Assn.free (forScr + (24 * D.cfg.m + 2) + D.V) (2 * D.cfg.m - D.V) *
      Assn.list (forScr + (26 * D.cfg.m + 2)) L.out *
      Assn.free (forScr + (26 * D.cfg.m + 2) + K) (D.cfg.m - K) *
      Assn.free (forScr + (27 * D.cfg.m + 2)) 2 =
      alg1ForViewLiveMem D.vNodeBase forScr D.cfg.n D.cfg.m L := rfl
  sep_apply hfold_live.le
  sep_run
  -- Credit goal
  have hlogV : Nat.log 2 D.V ≤ Nat.log 2 (max D.cfg.n 2) :=
    Nat.log_mono_right (le_trans hV_le_n (le_max_left _ _))
  set lg := Nat.log 2 (max D.cfg.n 2) + 1
  have hlg_pos : 1 ≤ lg := by omega
  have h1_le : D.phiL.length + 1 ≤ (K + 1) * lg :=
    le_trans (by omega) (Nat.le_mul_of_pos_right (K + 1) hlg_pos)
  have h2_le : D.V + (D.kAB + 1) * (Nat.log 2 D.V + 1) ≤ 3 * ((K + 1) * lg) := by
    have h2a : D.V ≤ 2 * ((K + 1) * lg) := by
      have := Nat.le_mul_of_pos_right (2 * K) hlg_pos
      nlinarith only [hV_le_2K, this, hlg_pos]
    have h2b : (D.kAB + 1) * (Nat.log 2 D.V + 1) ≤ (K + 1) * lg :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hK1_le := Nat.mul_le_mul_left K1 h1_le
  have hK2_le := Nat.mul_le_mul_left K2 h2_le
  have hpos : 1 ≤ (K + 1) * lg := Nat.mul_pos (by omega) hlg_pos
  zify at hK1_le hK2_le hpos ⊢
  linarith only [hK1_le, hK2_le, hpos]

/-! ### 3. `alg1ForViewSetup`: combined `for`-loop initialization on a `bipView` -/

/-- Initialize a copy's `PathUF` `for`-loop instance on `bipView` from `Assn.free` scratch,
returning `kAB = G.colorCount χ_view α + G.colorCount χ_view β` (the model's `abSetup` cost) and
storing `V` at `mem[forScr]`. -/
wram_def alg1ForViewSetup (fPrep fInitUF : ℕ)
    (bh, vh, abInfo, phiBase, kPhi, vNodeBase, forScr) {
  m := mem[bh + 1]
  kAB := fPrep(bh, vh, abInfo, phiBase, kPhi, vNodeBase, forScr)
  V := mem[forScr]
  r := fInitUF(m, kAB, kPhi, V, forScr)
  return kAB
}

/-- Input data for `alg1ForViewSetup`. -/
structure Alg1ForViewSetupData where
  cfg : BipBaseCfg
  vcfg : BipViewCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  numSets : ℕ
  stMid : BipExtState (Fin cfg.m)
  U : Finset (Fin cfg.m)
  baseAB : ℕ
  kBaseA : ℕ
  baseABL : List ℕ
  phiL : List ℕ

def Alg1ForViewSetupData.toViewPrep (D : Alg1ForViewSetupData) : Alg1ForViewPrepData where
  cfg := D.cfg
  vcfg := D.vcfg
  G := D.G
  χ_base := D.χ_base
  χ_view := D.stMid.χ
  missL0 := D.missL0
  numSets := D.numSets
  α := D.stMid.α
  β := D.stMid.β
  baseAB := D.baseAB
  kBaseA := D.kBaseA
  baseABL := D.baseABL
  Φ := D.stMid.Φ
  phiL := D.phiL

def alg1ForViewSetupSpec : Spec Alg1ForViewSetupData where
  pre D args := ⨆ (bh : ℕ) (vh : ℕ) (abInfo : ℕ) (phiBase : ℕ)
      (vNodeBase : ℕ) (forScr : ℕ),
    ⌜args = [bh, vh, abInfo, phiBase, D.phiL.length, vNodeBase, forScr] ∧
      D.G.toSimpleGraph.IsBipartite ∧ D.G.IsMatching D.U ∧
      D.stMid.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.stMid.β ∈ Finset.Icc 1 D.cfg.Δ ∧ D.stMid.α ≠ D.stMid.β ∧
      BaseABSpec D.G D.χ_base D.stMid.α D.stMid.β D.kBaseA D.baseABL ∧
      WhileInv D.G D.cfg.Δ D.U D.χ_base D.stMid.α D.stMid.β D.stMid ∧
      D.phiL.Nodup ∧
      (∀ e ∈ D.phiL, ∃ he : e < D.cfg.m, ⟨e, he⟩ ∈ D.stMid.Φ ∧ D.stMid.χ ⟨e, he⟩ = none) ∧
      (∀ e ∈ D.stMid.Φ, e.1 ∈ D.phiL)⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.stMid.χ D.missL0 D.numSets *
    Assn.list abInfo [D.stMid.α, D.stMid.β, D.baseAB, D.kBaseA, D.baseABL.length] *
    Assn.list D.baseAB D.baseABL *
    Assn.list phiBase D.phiL *
    Assn.free vNodeBase D.cfg.n *
    Assn.free forScr (alg1ForScratchSize D.cfg.m)
  post D args kAB := ⨆ (bh : ℕ) (vh : ℕ) (abInfo : ℕ) (phiBase : ℕ)
      (vNodeBase : ℕ) (forScr : ℕ) (L : ForViewLiveState D.G D.cfg.Δ D.stMid.α D.stMid.β),
    ⌜args = [bh, vh, abInfo, phiBase, D.phiL.length, vNodeBase, forScr] ∧
      kAB = D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β ∧
      L.kAB = kAB ∧ L.kPhi = D.phiL.length ∧
      L.fSt = initForLoopState D.stMid ∧ L.forIdx = 0 ∧
      ForViewLiveInv D.G D.cfg.Δ D.stMid.α D.stMid.β D.stMid.Φ D.stMid.χ L⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.stMid.χ D.missL0 D.numSets *
    Assn.list abInfo [D.stMid.α, D.stMid.β, D.baseAB, D.kBaseA, D.baseABL.length] *
    Assn.list D.baseAB D.baseABL *
    Assn.list phiBase D.phiL *
    alg1ForViewLiveMem vNodeBase forScr D.cfg.n D.cfg.m L

theorem alg1ForViewSetup_meets {w : ℕ} {p : Program} {f fPrep fInitUF KPrep KInit : ℕ}
    (hp : p.procs[f]? = some (alg1ForViewSetup fPrep fInitUF))
    (hPrep : Meets w p fPrep (alg1ForViewPrepSpec.withCost fun D _ =>
      KPrep * (D.baseABL.length + D.numSets +
        D.G.colorCount D.χ_view D.α + D.G.colorCount D.χ_view D.β + D.phiL.length + 1)))
    (hInit : Meets w p fInitUF (alg1ForViewInitUFSpec.withCost fun D _ =>
      KInit * ((D.kAB + D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)))) :
    Meets w p f (alg1ForViewSetupSpec.withCost fun D _ =>
      KPrep * (D.baseABL.length + D.numSets +
        D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β + D.phiL.length + 1) +
      KInit * ((D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β +
        D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 80) := by
  sep_enter D with hbip hU hα hβ hαβ hBase hWInv hphiNd hphiMem hphiSurj
  sep_words
  have huniv : D.G.edges = Finset.univ := ‹D.G.edges = Finset.univ›
  -- Read `m := mem[bh + 1]` by briefly opening `bipBaseFrozen`.
  sep_apply (bipBaseFrozen_eq bh D.cfg D.G D.χ_base D.missL0).le
  have hB := ‹BipBaseInv D.cfg D.G D.χ_base _ _ _ _ _ _ _ _›
  sep_step
  have hm_eq : m = D.cfg.m := hm
  subst hm_eq
  sep_apply (bipBaseFrozen_intro (h := bh) (missL0 := D.missL0) hB)
  -- Split `forScr (27 * m + 4)` into `[0 .. 8m + 2]` (for `fPrep`) and `[8m + 3 .. 27m + 3]`.
  have hfs_split : Assn.free forScr (alg1ForScratchSize D.cfg.m) =
      Assn.free forScr (8 * D.cfg.m + 3) *
      Assn.free (forScr + (8 * D.cfg.m + 3)) (19 * D.cfg.m + 1) := by
    unfold alg1ForScratchSize
    simpa [show 27 * D.cfg.m + 4 - (8 * D.cfg.m + 3) = 19 * D.cfg.m + 1 by omega] using
      free_split (a := forScr) (k := 8 * D.cfg.m + 3) (n := 27 * D.cfg.m + 4) (by omega)
  sep_apply hfs_split.le
  sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, D.stMid.χ, D.missL0, D.numSets,
      D.stMid.α, D.stMid.β, D.baseAB, D.kBaseA, D.baseABL, D.stMid.Φ, D.phiL⟩ : Alg1ForViewPrepData)
    with hPrepPost
  sep_step
  -- Rejoin `forScr + (8m + 2)` (`1` cell from `fPrep`) with `forScr + (8m + 3)` (`19m + 1` cells)!
  have hrejoin :
      Assn.free (forScr + (8 * D.cfg.m + 2)) 1 *
      Assn.free (forScr + (8 * D.cfg.m + 3)) (19 * D.cfg.m + 1) =
      Assn.free (forScr + (8 * D.cfg.m + 2)) (19 * D.cfg.m + 2) := by
    simpa [show forScr + (8 * D.cfg.m + 2) + 1 = forScr + (8 * D.cfg.m + 3) by omega,
      show 19 * D.cfg.m + 2 - 1 = 19 * D.cfg.m + 1 by omega] using
      (free_split (a := forScr + (8 * D.cfg.m + 2)) (k := 1) (n := 19 * D.cfg.m + 2) (by omega)).symm
  sep_apply hrejoin.le
  sep_step from (⟨D.cfg, D.G, D.stMid, D.U, D.χ_base, vNodeBase, kAB, V, D.phiL, eList, abBits, eu, ev,
      vNode, actBuf, lu, lv⟩ : Alg1ForViewInitUFData)
    with hLkAB hLkPhi hLV hLfSt hLidx hLiveInv
  have hkAB_eq : kAB = D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β :=
    hPrepPost.kAB_eq
  sep_run
  rw [hkAB_eq]; push_cast; linarith

end Sec3

end Vizing
