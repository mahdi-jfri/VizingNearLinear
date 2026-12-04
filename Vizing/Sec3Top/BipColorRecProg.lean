module

public import Vizing.Sec3Top.BipCombineProg
public import Vizing.Sec10Prog.SubgraphDegProg
public import Vizing.Sec10Prog.EulerGlueProg
import Mathlib.Tactic.Ring

/-!
# Recursive bipartite `Δ`-edge coloring program (`BipColorRecProg`)

Implements and verifies the recursive divide-and-conquer procedure of Theorem 3.1 (`bipartite.tex`,
Lines 6–8, 20–36):

* `bipColorRecProg (fDeg fBase fPrepPart fCombine self)`:
  1. computes `dH = Δ(H)` via `subMaxDegProg`,
  2. if `dH < 2`, colors every edge in `sub` with color `1` via `bipBaseCaseProg`,
  3. otherwise partitions `sub` into `sub₁, sub₂` in `pool[0..m'-1]` via `eulerPrepPartProg`,
     recurses on `(pool, m₁)` and `(pool + m₁, m₂)` using `pool + m'` as their sub-pool, and
     combines the two `⌈dH/2⌉`-colorings into a full `dH`-coloring via `bipCombineProg` (which
     also restores `pool[0..m'-1]`, `deg`, and `work` to all zeros).
* `bipColorRecProg_meetsP`: proved by strong induction (`meetsP_of_below`) on the degree upper
  bound `B`, with step cost
  `bipRecCost l32Cfg d' n m' B = (80 * l32Cfg.C32 + 30000) * d' * m' * (Nat.log 2 (max n 2) + 1)^3 * (Nat.clog 2 B + 1)`
  and failure probability
  `bipRecErr d' n m' B = (40 * m' * (Nat.log 2 (max n 2) + 1) * Nat.clog 2 B) * ((max n 2) ^ d')⁻¹`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open scoped ENNReal

namespace Vizing

namespace Sec3Top

open EdgeGraph Bipartite Sec3

/-! ### 1. Pure degree, permutation, coloring, pool, and cost/error lemmas -/

theorem clog2_half_succ {B : ℕ} (hB : 2 ≤ B) :
    Nat.clog 2 ((B + 1) / 2) + 1 = Nat.clog 2 B := by
  rw [Nat.clog_of_one_lt (by norm_num) (by omega : 1 < B), show B + 2 - 1 = B + 1 by omega]

theorem subEdgeGraph_maxDeg_pos {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {sub : List ℕ} (hsub : ∀ e ∈ sub, e < es.length) (hpos : 1 ≤ sub.length) :
    1 ≤ (subEdgeGraph es hloop sub).maxDeg := by
  have he0_lt : sub[0]'(by omega) < es.length := hsub _ (List.getElem_mem (by omega))
  set e0 : Fin es.length := ⟨sub[0]'(by omega), he0_lt⟩
  have he0_mem : e0 ∈ (subEdgeGraph es hloop sub).edges := by
    change e0 ∈ subFinset es sub
    rw [mem_subFinset_iff]
    exact List.getElem_mem (by omega)
  set u := (es.get e0).1
  have hinc : e0 ∈ (subEdgeGraph es hloop sub).incident u := by
    rw [EdgeGraph.mem_incident]
    exact ⟨he0_mem, Sym2.mem_mk_left _ _⟩
  have hdeg : 1 ≤ (subEdgeGraph es hloop sub).deg u := Finset.card_pos.mpr ⟨e0, hinc⟩
  exact le_trans hdeg ((subEdgeGraph es hloop sub).deg_le_maxDeg u)

theorem subEdgeGraph_maxDeg_le_length {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {sub : List ℕ} (hnd : sub.Nodup) (hsub : ∀ e ∈ sub, e < es.length) :
    (subEdgeGraph es hloop sub).maxDeg ≤ sub.length := by
  rw [subEdgeGraph_maxDeg hnd hsub, ← localEdgeGraph_maxDeg es hloop sub hsub,
    EdgeGraph.maxDeg, Finset.sup_le_iff]
  intro v _
  have hle : (localEdgeGraph es hloop sub hsub).deg v ≤
      (localEdgeGraph es hloop sub hsub).edges.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simpa [localEdgeGraph] using hle

theorem subEdgeGraph_eq_of_perm {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {s₁ s₂ : List ℕ} (hperm : s₁.Perm s₂) :
    subEdgeGraph es hloop s₁ = subEdgeGraph es hloop s₂ := by
  unfold subEdgeGraph EdgeGraph.restrict
  congr 1
  ext e
  rw [mem_subFinset_iff, mem_subFinset_iff]
  exact hperm.mem_iff

theorem isFullColoring_of_all_one {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {sub col' : List ℕ} (hsub : ∀ e ∈ sub, e < es.length)
    (hpos : 1 ≤ sub.length) (hmax : (subEdgeGraph es hloop sub).maxDeg ≤ 1)
    (hall : ∀ e ∈ sub, col'.getD e 0 = 1) :
    (subEdgeGraph es hloop sub).IsFullColoring (subEdgeGraph es hloop sub).maxDeg
      (colOfList es.length col') := by
  have hd1 : (subEdgeGraph es hloop sub).maxDeg = 1 :=
    le_antisymm hmax (subEdgeGraph_maxDeg_pos hsub hpos)
  rw [hd1]
  have hcol_e : ∀ e ∈ (subEdgeGraph es hloop sub).edges,
      colOfList es.length col' e = some 1 := by
    intro e he
    have he_sub : e.1 ∈ sub := (mem_subFinset_iff es sub e).mp he
    unfold colOfList
    rw [hall e.1 he_sub]
    rfl
  refine ⟨⟨fun e he c hc => ?_, fun e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ c _ _ => ?_⟩, fun e he => ?_⟩
  · rw [hcol_e e he] at hc; cases hc; omega
  · exfalso
    have h1 : e₁ ∈ (subEdgeGraph es hloop sub).incident v :=
      EdgeGraph.mem_incident.mpr ⟨he₁, hv₁⟩
    have h2 : e₂ ∈ (subEdgeGraph es hloop sub).incident v :=
      EdgeGraph.mem_incident.mpr ⟨he₂, hv₂⟩
    have hcard : 2 ≤ (subEdgeGraph es hloop sub).deg v := by
      have hsub2 : ({e₁, e₂} : Finset (Fin es.length)) ⊆ (subEdgeGraph es hloop sub).incident v :=
        Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
      have hle := Finset.card_le_card hsub2
      rwa [Finset.card_pair hne] at hle
    have hle_max := (subEdgeGraph es hloop sub).deg_le_maxDeg v
    omega
  · rw [hcol_e e he]; simp

theorem isFullColoring_of_agreeOutside {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {s₁ s₂ col₁ col₂ : List ℕ} {k : ℕ} (hsub₁ : ∀ e ∈ s₁, e < es.length)
    (hcolL : col₁.length = es.length) (hdisj : ∀ e ∈ s₁, e ∉ s₂)
    (hagree : AgreeOutsideSub s₂ col₁ col₂)
    (hfull : (subEdgeGraph es hloop s₁).IsFullColoring k (colOfList es.length col₁)) :
    (subEdgeGraph es hloop s₁).IsFullColoring k (colOfList es.length col₂) := by
  have heq : ∀ e ∈ (subEdgeGraph es hloop s₁).edges,
      colOfList es.length col₂ e = colOfList es.length col₁ e := by
    intro e he
    have he₁ : e.1 ∈ s₁ := (mem_subFinset_iff es s₁ e).mp he
    have he_lt : e.1 < col₁.length := by rw [hcolL]; exact hsub₁ e.1 he₁
    simp only [colOfList, hagree.2 e.1 he_lt (hdisj e.1 he₁)]
  refine ⟨⟨fun e he c hc => hfull.1.1 e he c (by rw [← heq e he]; exact hc),
    fun e₁ he₁ e₂ he₂ hne hv c h1 h2 =>
      hfull.1.2 e₁ he₁ e₂ he₂ hne hv c (by rw [← heq e₁ he₁]; exact h1)
        (by rw [← heq e₂ he₂]; exact h2)⟩,
    fun e he => by rw [heq e he]; exact hfull.2 e he⟩

theorem eulerPool_ge_scratch (m' B : ℕ) :
    m' + eulerScratchSize m' ≤ eulerPoolSize 25 20 m' (Nat.clog 2 B + 1) := by
  unfold eulerScratchSize eulerPoolSize
  omega

theorem eulerPool_child_le {m' m_c B : ℕ} (hB : 2 ≤ B) (hmc : 2 * m_c ≤ m' + 1) :
    eulerPoolSize 25 20 m_c (Nat.clog 2 ((B + 1) / 2) + 1) ≤
      eulerPoolSize 25 20 m' (Nat.clog 2 B + 1) - m' := by
  rw [clog2_half_succ hB]
  unfold eulerPoolSize
  omega

/-- Cost budget of `bipColorRecProg` at confidence `d' ≥ 1` and degree upper bound `B`. -/
def bipRecCost (l32Cfg : Lemma32Cfg) (d' n m' B : ℕ) : ℕ :=
  (80 * l32Cfg.C32 + 30000) * d' * m' * (Nat.log 2 (max n 2) + 1) ^ 3 * (Nat.clog 2 B + 1)

/-- Failure bound of `bipColorRecProg` at confidence `d' ≥ 1` and degree upper bound `B`. -/
noncomputable def bipRecErr (d' n m' B : ℕ) : ENNReal :=
  ((40 * m' * (Nat.log 2 (max n 2) + 1) * Nat.clog 2 B : ℕ) : ENNReal) *
    (((max n 2 : ℕ) : ENNReal) ^ d')⁻¹

theorem bipRec_base_cost_le {l32Cfg : Lemma32Cfg} {d' n m' B : ℕ}
    (hd' : 1 ≤ d') (hm' : 1 ≤ m') :
    subMaxDegCost m' + bipBaseCaseCost m' + 100 ≤ bipRecCost l32Cfg d' n m' B := by
  unfold subMaxDegCost bipBaseCaseCost bipRecCost
  set L := Nat.log 2 (max n 2) + 1
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
  have h2 : 1 ≤ d' * L ^ 3 * (Nat.clog 2 B + 1) :=
    Nat.mul_pos (Nat.mul_pos hd' h1) (Nat.succ_pos _)
  have h3 : m' ≤ d' * m' * L ^ 3 * (Nat.clog 2 B + 1) := by
    have := Nat.mul_le_mul_left m' h2
    nlinarith
  nlinarith

theorem bipRec_step_cost_le {l32Cfg : Lemma32Cfg} {d' n m' m1 m2 B : ℕ}
    (hd' : 1 ≤ d') (hm' : 1 ≤ m') (hB : 2 ≤ B) (hsum : m1 + m2 = m') :
    subMaxDegCost m' + eulerPrepPartCost m' +
      bipRecCost l32Cfg d' n m1 ((B + 1) / 2) +
      bipRecCost l32Cfg d' n m2 ((B + 1) / 2) +
      bipCombineCost l32Cfg d' n m' + 200 ≤
    bipRecCost l32Cfg d' n m' B := by
  set L := Nat.log 2 (max n 2) + 1
  set C := (80 * l32Cfg.C32 + 30000) * d' * L ^ 3
  have hclog := clog2_half_succ hB
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
  have hdm : m' ≤ d' * m' * L ^ 3 := by
    have := Nat.mul_le_mul_left m' (Nat.mul_pos hd' h1)
    nlinarith
  have hchildren : bipRecCost l32Cfg d' n m1 ((B + 1) / 2) +
      bipRecCost l32Cfg d' n m2 ((B + 1) / 2) = C * m' * Nat.clog 2 B := by
    unfold bipRecCost
    rw [hclog]
    calc (80 * l32Cfg.C32 + 30000) * d' * m1 * L ^ 3 * Nat.clog 2 B +
          (80 * l32Cfg.C32 + 30000) * d' * m2 * L ^ 3 * Nat.clog 2 B
        = C * (m1 + m2) * Nat.clog 2 B := by simp only [C]; ring
      _ = C * m' * Nat.clog 2 B := by rw [hsum]
  have htot : bipRecCost l32Cfg d' n m' B = C * m' * Nat.clog 2 B + C * m' := by
    unfold bipRecCost; simp only [C, L]; ring
  have hnode : subMaxDegCost m' + eulerPrepPartCost m' + bipCombineCost l32Cfg d' n m' + 200 ≤
      C * m' := by
    unfold subMaxDegCost eulerPrepPartCost bipCombineCost
    have hCdef : C * m' = (80 * l32Cfg.C32 + 20000) * d' * m' * L ^ 3 +
        10000 * (d' * m' * L ^ 3) := by simp only [C]; ring
    change 180 * m' + 40 + (5200 * m' + 1250) + (80 * l32Cfg.C32 + 20000) * d' * m' * L ^ 3 + 200 ≤
      C * m'
    rw [hCdef]
    nlinarith
  rw [htot, ← hchildren]; linarith

theorem bipRec_step_err_le {d' n m' m1 m2 dH B : ℕ}
    (hB : 2 ≤ B) (hsum : m1 + m2 = m') (hdHm : dH ≤ m') :
    bipRecErr d' n m1 ((B + 1) / 2) +
      (bipRecErr d' n m2 ((B + 1) / 2) + bipExtendBothErr d' n dH) ≤
    bipRecErr d' n m' B := by
  unfold bipRecErr bipExtendBothErr
  set L := Nat.log 2 (max n 2) + 1
  rw [← add_mul, ← add_mul]
  gcongr
  rw [← Nat.cast_add, ← Nat.cast_add]
  have hclog := clog2_half_succ hB
  have hnat : 40 * m1 * L * Nat.clog 2 ((B + 1) / 2) +
      (40 * m2 * L * Nat.clog 2 ((B + 1) / 2) + 40 * dH * L) ≤
      40 * m' * L * Nat.clog 2 B := by
    rw [← hclog]
    have h1 : 40 * m1 * L * Nat.clog 2 ((B + 1) / 2) +
        40 * m2 * L * Nat.clog 2 ((B + 1) / 2) =
        40 * (m1 + m2) * L * Nat.clog 2 ((B + 1) / 2) := by ring
    have h2 : 40 * m' * L * (Nat.clog 2 ((B + 1) / 2) + 1) =
        40 * m' * L * Nat.clog 2 ((B + 1) / 2) + 40 * m' * L := by ring
    have h3 : 40 * dH * L ≤ 40 * m' * L := by nlinarith
    rw [← Nat.add_assoc, h1, hsum, h2]; linarith
  exact_mod_cast hnat

/-! ### 2. Recursive Theorem 3.1 procedure (`bipColorRecProg`) -/

/-- Recursive bipartite `Δ`-edge coloring procedure (Theorem 3.1, `bipartite.tex`). -/
wram_def bipColorRecProg (fDeg fBase fPrepPart fCombine self : ℕ)
    (edges, n, m, sub, m', col, head, deg, pool, work) {
  dH := fDeg(edges, sub, m', deg)
  if dH < 2 {
    r := fBase(sub, m', col)
    return 0
  } else {
    m1 := fPrepPart(edges, sub, m', n, head, deg, pool)
    m2 := m' - m1
    sub2 := pool + m1
    pool2 := pool + m'
    r := self(edges, n, m, pool, m1, col, head, deg, pool2, work)
    r := self(edges, n, m, sub2, m2, col, head, deg, pool2, work)
    d1 := (dH + 1) / 2
    r := fCombine(edges, n, pool, m1, m', d1, dH, col, deg, work)
    return 0
  }
}

/-- Bundled logical input for `bipColorRecSpec`. -/
structure BipRecInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  sub : List ℕ
  col : List ℕ
  B : ℕ

/-- Pool size required at input `x : BipRecInput`. -/
def BipRecInput.poolLen (x : BipRecInput) : ℕ :=
  eulerPoolSize 25 20 x.sub.length (Nat.clog 2 x.B + 1)

/-- Specification of `bipColorRecProg`. -/
def bipColorRecSpec (l32Cfg : Lemma32Cfg) (w : ℕ) : Spec BipRecInput where
  pre x args :=
    ⨆ (eP : ℕ) (subP : ℕ) (colP : ℕ) (headP : ℕ) (degP : ℕ) (poolP : ℕ) (work : ℕ),
      ⌜args = [eP, x.n, x.es.length, subP, x.sub.length, colP, headP, degP, poolP, work] ∧
        IsBipartiteEdges x.es ∧
        1 ≤ x.sub.length ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        (subEdgeGraph x.es x.hloop x.sub).maxDeg ≤ x.B ∧
        x.B ≤ x.n ∧
        poolP + x.poolLen < 2 ^ w ∧
        work + bipWorkSize l32Cfg x.n x.es.length < 2 ^ w ∧
        (∀ m' Δ', m' ≤ x.es.length → Δ' ≤ x.n → l32Cfg.wordBound x.n m' Δ' < 2 ^ w) ∧
        2 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list subP x.sub *
      Assn.list colP x.col *
      Assn.free headP (x.n + 1) *
      Assn.free degP x.n *
      Assn.free poolP x.poolLen *
      Assn.free work (bipWorkSize l32Cfg x.n x.es.length)
  post x args r :=
    ⨆ (eP : ℕ) (subP : ℕ) (colP : ℕ) (headP : ℕ) (degP : ℕ) (poolP : ℕ) (work : ℕ)
      (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, subP, x.sub.length, colP, headP, degP, poolP, work] ∧
        r = 0 ∧
        AgreeOutsideSub x.sub x.col col' ∧
        (subEdgeGraph x.es x.hloop x.sub).IsFullColoring
          (subEdgeGraph x.es x.hloop x.sub).maxDeg (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list subP x.sub *
      Assn.list colP col' *
      Assn.free headP (x.n + 1) *
      Assn.free degP x.n *
      Assn.free poolP x.poolLen *
      Assn.free work (bipWorkSize l32Cfg x.n x.es.length)

private theorem free_split_pool {poolP L1 L : ℕ} (hle : L1 ≤ L) :
    Assn.free poolP L = Assn.free poolP L1 * Assn.free (poolP + L1) (L - L1) := by
  have h : L = L1 + (L - L1) := (Nat.add_sub_of_le hle).symm
  conv_lhs => rw [h]
  unfold Assn.free
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

/-- Main recursive verification theorem for Theorem 3.1 (`bipColorRecProg`). -/
theorem bipColorRecProg_meetsP {l32Cfg : Lemma32Cfg} {w : ℕ} {p : Program}
    {self fDeg fBase fPrepPart fCombine : ℕ}
    (hp : p.procs[self]? = some (bipColorRecProg fDeg fBase fPrepPart fCombine self))
    {d' : ℕ} (hd' : 1 ≤ d')
    (hDeg : Meets w p fDeg ((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length))
    (hBase : Meets w p fBase ((bipBaseCaseSpec w).withCost fun x _ => bipBaseCaseCost x.1.length))
    (hPrepPart : Meets w p fPrepPart
      ((eulerPrepPartSpec w).withCost fun x _ => eulerPrepPartCost x.2.2.1.length))
    (hComb : MeetsP w p fCombine
      ((bipCombineSpec l32Cfg w).withCost fun x _ => bipCombineCost l32Cfg d' x.n x.sub.length)
      (fun x _ => bipExtendBothErr d' x.n x.dH)) :
    MeetsP w p self
      ((bipColorRecSpec l32Cfg w).withCost fun x _ => bipRecCost l32Cfg d' x.n x.sub.length x.B)
      (fun x _ => bipRecErr d' x.n x.sub.length x.B) := by
  refine meetsP_of_below (fun x _ => x.B) hp fun N ih => ?_
  refine ⟨bipColorRecProg fDeg fBase fPrepPart fCombine self, hp, fun x args => ?_⟩
  rcases x with ⟨n, es, hloop, sub, col, B⟩
  set m' := sub.length
  set L := eulerPoolSize 25 20 m' (Nat.clog 2 B + 1)
  set C0 := bipRecCost l32Cfg d' n m' B
  have hpool_eq : ({ n, es, hloop, sub, col, B } : BipRecInput).poolLen = L := rfl
  refine TriP.mono_pre
    (P := fun ρ => ⨆ (eP : ℕ) (subP : ℕ) (colP : ℕ) (headP : ℕ) (degP : ℕ)
        (poolP : ℕ) (work : ℕ),
      ⌜B < N + 1 ∧
        args = [eP, n, es.length, subP, m', colP, headP, degP, poolP, work] ∧
        IsBipartiteEdges es ∧ 1 ≤ m' ∧ sub.Nodup ∧ (∀ e ∈ sub, e < es.length) ∧
        col.length = es.length ∧ (subEdgeGraph es hloop sub).maxDeg ≤ B ∧ B ≤ n ∧
        poolP + L < 2 ^ w ∧ work + bipWorkSize l32Cfg n es.length < 2 ^ w ∧
        (∀ m'' Δ', m'' ≤ es.length → Δ' ≤ n → l32Cfg.wordBound n m'' Δ' < 2 ^ w) ∧
        2 < 2 ^ w⌝ *
      (⌜ρ = argRegs args⌝ * $ ((C0 : ℤ) - (subMaxDegCost m' : ℤ)) *
        (((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length).pre
            ⟨n, es, sub⟩ [eP, subP, m', degP] *
          (Assn.list colP col * Assn.free headP (n + 1) *
            Assn.free poolP L * Assn.free work (bipWorkSize l32Cfg n es.length)))))
    ?_ fun ρ => by
      simp only [Spec.below, Spec.withCost, bipColorRecSpec, subMaxDegSpec,
        Assn.mul_iSup, Assn.iSup_mul]
      refine iSup_le fun eP => iSup_le fun subP => iSup_le fun colP => iSup_le fun headP =>
        iSup_le fun degP => iSup_le fun poolP => iSup_le fun work => ?_
      refine Assn.le_iSup_of eP (Assn.le_iSup_of subP (Assn.le_iSup_of colP (Assn.le_iSup_of headP
        (Assn.le_iSup_of degP (Assn.le_iSup_of poolP (Assn.le_iSup_of work
          (Assn.le_iSup_of eP (Assn.le_iSup_of subP (Assn.le_iSup_of degP ?_)))))))))
      change _ ≤ ⌜_⌝ * (⌜_⌝ * $ _ * ((⌜_⌝ * _ * _ * Assn.free degP n) * $ _ * _))
      dsimp only [C0, L, m', BipRecInput.poolLen]
      sep_entail
  refine TriP.exists_pre fun eP => TriP.exists_pre fun subP => TriP.exists_pre fun colP =>
    TriP.exists_pre fun headP => TriP.exists_pre fun degP => TriP.exists_pre fun poolP =>
      TriP.exists_pre fun work => ?_
  refine TriP.pure_pre fun ⟨hBN, hargs, hbip, hm'1, hnd, hsub, hcolL, hmaxB, hBn,
      hpoolw, hworkw, hwb, hw2⟩ => ?_
  subst hargs
  set ρ₀ := argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work]
  have hm'_le_m : m' ≤ es.length := by
    have hcard : (subFinset es sub).card = m' := by
      have h1 : subFinset es sub = edgeFinsetOfList es.length sub := by
        ext e; rw [mem_subFinset_iff, mem_edgeFinsetOfList_iff]
      rw [h1]; exact card_edgeFinsetOfList_of_nodup hnd hsub
    rw [← hcard]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hm'w : m' + 1 < 2 ^ w := by
    have h1 := eulerPool_ge_scratch m' B
    unfold eulerScratchSize at h1
    omega
  -- 1. `dH := fDeg(edges, sub, m', deg)`
  refine triP_seq_det_call hDeg (r := 10) (args := [.reg 0, .reg 3, .reg 4, .reg 7])
    (x := ⟨n, es, sub⟩) (vs := [eP, subP, m', degP])
    (ρ := ρ₀) (c := (C0 : ℤ) - (subMaxDegCost m' : ℤ))
    (F := Assn.list colP col * Assn.free headP (n + 1) *
      Assn.free poolP L * Assn.free work (bipWorkSize l32Cfg n es.length))
    (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
      (EvalsArgs.cons ((EvalsTo.reg 3).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 7).congr_val rfl) EvalsArgs.nil))))
    fun dH => ?_
  have hρ₁_eq : Function.update ρ₀ 10 dH =
      argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH] :=
    update_argRegs_snoc [eP, n, es.length, subP, m', colP, headP, degP, poolP, work] rfl dH
  simp only [hρ₁_eq]
  set ρ₁ := argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH]
  set c₁ : ℤ := (C0 : ℤ) - (subMaxDegCost m' : ℤ) -
    ((argsSize [.reg 0, .reg 3, .reg 4, .reg 7] : ℤ) + 2)
  set H1 : Assn := Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP sub *
    Assn.list colP col * Assn.free headP (n + 1) * Assn.free degP n *
    Assn.free poolP L * Assn.free work (bipWorkSize l32Cfg n es.length)
  -- Unpack `dH = (subEdgeGraph es hloop sub).maxDeg`
  refine TriP.mono_pre
    (P := fun ρ => ⌜dH = (subEdgeGraph es hloop sub).maxDeg⌝ * (⌜ρ = ρ₁⌝ * $ c₁ * H1))
    ?_ fun ρ => ?_
  swap
  · simp only [Spec.withCost, subMaxDegSpec]
    intro h0 c0 hx
    obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
    have hx' : (⨆ (eP_1 : ℕ) (sP_1 : ℕ) (degP_1 : ℕ),
        ⌜[eP, subP, m', degP] = [eP_1, sP_1, m', degP_1] ∧
          dH = multiMaxDegree (subgraphEdges es sub)⌝ *
        Assn.list eP_1 (edgeCells (toNatEdges es)) * Assn.list sP_1 sub *
        Assn.list degP_1 (List.replicate n 0) *
        (Assn.list colP col * Assn.free headP (n + 1) *
          Assn.free poolP L * Assn.free work (bipWorkSize l32Cfg n es.length))) h0 (c0 - c₁) := by
      simpa only [Assn.iSup_mul] using hx1
    obtain ⟨eP_1, sP_1, degP_1, hx''⟩ := by simpa only [Assn.iSup_apply] using hx'
    obtain ⟨⟨heqs, hdH_eq⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
    simp only [List.cons.injEq, and_true] at heqs
    obtain ⟨rfl, rfl, _, rfl⟩ := heqs
    have hdH_max : dH = (subEdgeGraph es hloop sub).maxDeg := by
      rw [subEdgeGraph_maxDeg hnd hsub]; exact hdH_eq
    refine Assn.pure_mul_apply.mpr ⟨hdH_max, ?_⟩
    have hle :
        Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP sub *
          Assn.list degP (List.replicate n 0) *
          (Assn.list colP col * Assn.free headP (n + 1) *
            Assn.free poolP L * Assn.free work (bipWorkSize l32Cfg n es.length)) ≤
        $ (-c₁) * (⌜ρ₁ = ρ₁⌝ * $ c₁ * H1) := by
      change _ * Assn.free degP n * _ ≤ _
      simp only [H1]
      sep_entail
    have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
    rw [Assn.credits_mul_apply, show c0 - c₁ - -c₁ = c0 by ring] at hres
    exact hres
  refine TriP.pure_pre fun hdH_eq => ?_
  have hdH_le_B : dH ≤ B := hdH_eq ▸ hmaxB
  have hdH_le_m' : dH ≤ m' := hdH_eq ▸ subEdgeGraph_maxDeg_le_length hnd hsub
  have hdH_le_n : dH ≤ n := le_trans hdH_le_B hBn
  -- 2. Branch: `if dH < 2 { ... } else { ... }`
  refine TriP.cond (v := if dH < 2 then 1 else 0)
    (EvalsTo.lt ((EvalsTo.reg 10).congr_val (show ρ₁ 10 = dH from rfl))
      (EvalsTo.const hw2) (by omega))
    (fun hlt => ?_) (fun hge => ?_)
  · -- Base case: `dH < 2`
    have hdH_lt2 : dH < 2 := by split_ifs at hlt with h; exact h; omega
    set c_b : ℤ := c₁ - (((Expr.bin .lt (.reg 10) (.const 2)).size : ℤ) + 1)
    refine TriP.mono_pre
      (P := fun ρ => ⌜ρ = ρ₁⌝ * $ (c_b - (bipBaseCaseCost m' : ℤ)) *
        (((bipBaseCaseSpec w).withCost fun x _ => bipBaseCaseCost x.1.length).pre
            ⟨sub, col⟩ [subP, m', colP] *
          (Assn.list eP (edgeCells (toNatEdges es)) * Assn.free headP (n + 1) *
            Assn.free degP n * Assn.free poolP L *
            Assn.free work (bipWorkSize l32Cfg n es.length))))
      ?_ fun ρ => by
        simp only [H1, Spec.withCost, bipBaseCaseSpec, Assn.mul_iSup, Assn.iSup_mul]
        refine Assn.le_iSup_of subP (Assn.le_iSup_of colP ?_)
        dsimp only [c_b, m']
        sep_entail
    refine (triP_seq_det_call hBase (r := 11) (args := [.reg 3, .reg 4, .reg 5])
      (x := ⟨sub, col⟩) (vs := [subP, m', colP])
      (ρ := ρ₁) (c := c_b - (bipBaseCaseCost m' : ℤ))
      (F := Assn.list eP (edgeCells (toNatEdges es)) * Assn.free headP (n + 1) *
        Assn.free degP n * Assn.free poolP L * Assn.free work (bipWorkSize l32Cfg n es.length))
      (δ₂ := 0)
      (EvalsArgs.cons ((EvalsTo.reg 3).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 5).congr_val rfl) EvalsArgs.nil)))
      fun v_b => ?_).mono_bound (by simp)
    have hcost_b := bipRec_base_cost_le (l32Cfg := l32Cfg) (n := n) (B := B) hd' hm'1
    refine triP_ret_const (v := 0) (by omega) ?_
    simp only [Spec.below, Spec.withCost, bipBaseCaseSpec, bipColorRecSpec, BipRecInput.poolLen,
      Outcome.value, Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun sP_1 => iSup_le fun cP_1 => iSup_le fun col' => ?_
    refine Assn.le_iSup_of eP (Assn.le_iSup_of subP (Assn.le_iSup_of colP (Assn.le_iSup_of headP
      (Assn.le_iSup_of degP (Assn.le_iSup_of poolP (Assn.le_iSup_of work
        (Assn.le_iSup_of col' ?_)))))))
    intro h0 c0 hx
    have hx1 := Assn.credits_mul_apply.mp hx
    obtain ⟨⟨heqs, _, hagree, hall1⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx1)
    simp only [List.cons.injEq, and_true] at heqs
    obtain ⟨rfl, _, rfl⟩ := heqs
    have hfull := isFullColoring_of_all_one (hloop := hloop) hsub hm'1 (by omega) hall1
    have hc_rem : c_b - (bipBaseCaseCost m' : ℤ) -
        ((argsSize [.reg 3, .reg 4, .reg 5] : ℤ) + 2) - 2 =
        (C0 : ℤ) - (subMaxDegCost m' : ℤ) - (bipBaseCaseCost m' : ℤ) - 17 := by
      simp only [c_b, c₁, argsSize, Expr.size]; ring
    have hfin :
        $ (c_b - (bipBaseCaseCost m' : ℤ) -
            ((argsSize [.reg 3, .reg 4, .reg 5] : ℤ) + 2) - 2) *
          (Assn.list subP sub * (Assn.list colP col' *
            (Assn.list eP (edgeCells (toNatEdges es)) * (Assn.free headP (n + 1) *
              (Assn.free degP n * (Assn.free poolP L *
                Assn.free work (bipWorkSize l32Cfg n es.length))))))) ≤
        (⌜[eP, n, es.length, subP, m', colP, headP, degP, poolP, work] =
              [eP, n, es.length, subP, sub.length, colP, headP, degP, poolP, work] ∧
            0 = 0 ∧ AgreeOutsideSub sub col col' ∧
            (subEdgeGraph es hloop sub).IsFullColoring (subEdgeGraph es hloop sub).maxDeg
              (colOfList es.length col')⌝ *
          Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP sub *
          Assn.list colP col' * Assn.free headP (n + 1) * Assn.free degP n *
          Assn.free poolP L * Assn.free work (bipWorkSize l32Cfg n es.length)) * Assn.gc := by
      rw [hc_rem]
      dsimp only [m']
      sep_entail
      dsimp only [C0, m'] at hcost_b ⊢; omega
    simpa only [eq_self_iff_true] using hfin h0 c0 (Assn.credits_mul_apply.mpr
      (by simpa only [mul_assoc] using hmem))
  · -- Recursive case: `2 ≤ dH`
    have hdH2 : 2 ≤ dH := by split_ifs at hge with h; omega
    have hB2 : 2 ≤ B := le_trans hdH2 hdH_le_B
    set B1 := (B + 1) / 2
    have hB1_lt_N : B1 < N := by omega
    have hB1_le_n : B1 ≤ n := by omega
    set c_e : ℤ := c₁ - (((Expr.bin .lt (.reg 10) (.const 2)).size : ℤ) + 1)
    set sp := eulerPartitionModel es sub
    set sub₁ := sp.1
    set sub₂ := sp.2
    have hspec := eulerPartitionModel_spec hloop hsub
    dsimp only at hspec
    obtain ⟨hperm, hm1_eq, hm2_eq, _, _, _, _, _, _, hbip_impl⟩ := hspec
    change (sub₁ ++ sub₂).Perm sub at hperm
    change sub₁.length = (m' + 1) / 2 at hm1_eq
    change sub₂.length = m' / 2 at hm2_eq
    have hm1_ge1 : 1 ≤ sub₁.length := by omega
    have hm2_ge1 : 1 ≤ sub₂.length := by omega
    have hm12_sum : sub₁.length + sub₂.length = m' := by omega
    have hsub12_nd : (sub₁ ++ sub₂).Nodup := hperm.nodup_iff.mpr hnd
    have hnd1 : sub₁.Nodup := (List.nodup_append.mp hsub12_nd).1
    have hnd2 : sub₂.Nodup := (List.nodup_append.mp hsub12_nd).2.1
    have hdisj12 : ∀ e ∈ sub₁, e ∉ sub₂ := fun e he1 he2 =>
      (List.nodup_append.mp hsub12_nd).2.2 e he1 e he2 rfl
    have hsub1 : ∀ e ∈ sub₁, e < es.length := fun e he =>
      hsub e (hperm.subset (List.mem_append_left _ he))
    have hsub2 : ∀ e ∈ sub₂, e < es.length := fun e he =>
      hsub e (hperm.subset (List.mem_append_right _ he))
    have hsub12 : ∀ e ∈ sub₁ ++ sub₂, e < es.length := fun e he => hsub e (hperm.subset he)
    have hbip_deg := hbip_impl (isBipartiteEdges_subgraph hbip hsub)
    have hmax1_d1 : (subEdgeGraph es hloop sub₁).maxDeg ≤ (dH + 1) / 2 := by
      rw [subEdgeGraph_maxDeg hnd1 hsub1, hdH_eq, subEdgeGraph_maxDeg hnd hsub]
      exact hbip_deg.2.1
    have hmax2_d1 : (subEdgeGraph es hloop sub₂).maxDeg ≤ (dH + 1) / 2 := by
      rw [subEdgeGraph_maxDeg hnd2 hsub2, hdH_eq, subEdgeGraph_maxDeg hnd hsub]
      exact hbip_deg.2.2
    have hmax1_B1 : (subEdgeGraph es hloop sub₁).maxDeg ≤ B1 := le_trans hmax1_d1 (by omega)
    have hmax2_B1 : (subEdgeGraph es hloop sub₂).maxDeg ≤ B1 := le_trans hmax2_d1 (by omega)
    -- 2a. `m1 := fPrepPart(edges, sub, m', n, head, deg, pool)`
    refine TriP.mono_pre
      (P := fun ρ => ⌜ρ = ρ₁⌝ * $ (c_e - (eulerPrepPartCost m' : ℤ)) *
        (((eulerPrepPartSpec w).withCost fun x _ => eulerPrepPartCost x.2.2.1.length).pre
            ⟨n, es, sub, L⟩ [eP, subP, m', n, headP, degP, poolP] *
          (Assn.list colP col * Assn.free work (bipWorkSize l32Cfg n es.length))))
      ?_ fun ρ => by
        simp only [H1, Spec.withCost, eulerPrepPartSpec, Assn.mul_iSup, Assn.iSup_mul]
        refine Assn.le_iSup_of eP (Assn.le_iSup_of subP (Assn.le_iSup_of headP
          (Assn.le_iSup_of degP (Assn.le_iSup_of poolP ?_))))
        change _ ≤ _ * ((_ * _ * _ * Assn.free headP (n + 1) * Assn.free degP n *
          Assn.free poolP L) * _ * _)
        have hpool_ge := eulerPool_ge_scratch sub.length B
        dsimp only [c_e, m', L] at hpool_ge ⊢
        sep_entail
    refine triP_seq_det_call hPrepPart (r := 12)
      (args := [.reg 0, .reg 3, .reg 4, .reg 1, .reg 6, .reg 7, .reg 8])
      (x := ⟨n, es, sub, L⟩) (vs := [eP, subP, m', n, headP, degP, poolP])
      (ρ := ρ₁) (c := c_e - (eulerPrepPartCost m' : ℤ))
      (F := Assn.list colP col * Assn.free work (bipWorkSize l32Cfg n es.length))
      (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 3).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 4).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 6).congr_val rfl)
                (EvalsArgs.cons ((EvalsTo.reg 7).congr_val rfl)
                  (EvalsArgs.cons ((EvalsTo.reg 8).congr_val rfl) EvalsArgs.nil)))))))
      fun m1 => ?_
    have hρ₂_eq : Function.update ρ₁ 12 m1 =
        argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, 0, m1] := by
      have hpad : ρ₁ = argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, 0] :=
        (argRegs_snoc_zero [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH]).symm
      rw [hpad]
      exact update_argRegs_snoc [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, 0]
        rfl m1
    simp only [hρ₂_eq]
    set ρ₂ := argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, 0, m1]
    set c₂ : ℤ := c_e - (eulerPrepPartCost m' : ℤ) -
      ((argsSize [.reg 0, .reg 3, .reg 4, .reg 1, .reg 6, .reg 7, .reg 8] : ℤ) + 2)
    set H2 : Assn := Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP sub *
      Assn.list colP col * Assn.free headP (n + 1) * Assn.free degP n *
      Assn.list poolP sub₁ * Assn.list (poolP + (m' + 1) / 2) sub₂ *
      Assn.free (poolP + m') (L - m') *
      Assn.free work (bipWorkSize l32Cfg n es.length)
    refine TriP.mono_pre
      (P := fun ρ => ⌜m1 = (m' + 1) / 2⌝ * (⌜ρ = ρ₂⌝ * $ c₂ * H2))
      ?_ fun ρ => ?_
    swap
    · simp only [Spec.withCost, eulerPrepPartSpec]
      intro h0 c0 hx
      obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
      have hx' : (⨆ (eP_1 : ℕ) (sP_1 : ℕ) (headP_1 : ℕ) (degP_1 : ℕ) (poolP_1 : ℕ),
          ⌜[eP, subP, m', n, headP, degP, poolP] = [eP_1, sP_1, m', n, headP_1, degP_1, poolP_1] ∧
            m1 = (m' + 1) / 2⌝ *
          Assn.list eP_1 (edgeCells (toNatEdges es)) * Assn.list sP_1 sub *
          Assn.list headP_1 (List.replicate (n + 1) 0) * Assn.list degP_1 (List.replicate n 0) *
          Assn.list poolP_1 sub₁ * Assn.list (poolP_1 + (m' + 1) / 2) sub₂ *
          Assn.list (poolP_1 + m') (List.replicate (L - m') 0) *
          (Assn.list colP col * Assn.free work (bipWorkSize l32Cfg n es.length))) h0 (c0 - c₂) := by
        simpa only [Assn.iSup_mul] using hx1
      obtain ⟨eP_1, sP_1, headP_1, degP_1, poolP_1, hx''⟩ := by simpa only [Assn.iSup_apply] using hx'
      obtain ⟨⟨heqs, hm1v⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
      simp only [List.cons.injEq, and_true] at heqs
      obtain ⟨rfl, rfl, _, _, rfl, rfl, rfl⟩ := heqs
      refine Assn.pure_mul_apply.mpr ⟨hm1v, ?_⟩
      have hle :
          Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP sub *
            Assn.list headP (List.replicate (n + 1) 0) * Assn.list degP (List.replicate n 0) *
            Assn.list poolP sub₁ * Assn.list (poolP + (m' + 1) / 2) sub₂ *
            Assn.list (poolP + m') (List.replicate (L - m') 0) *
            (Assn.list colP col * Assn.free work (bipWorkSize l32Cfg n es.length)) ≤
          $ (-c₂) * (⌜ρ₂ = ρ₂⌝ * $ c₂ * H2) := by
        change _ * _ * Assn.free headP (n + 1) * Assn.free degP n * _ * _ *
          Assn.free (poolP + m') (L - m') * _ ≤ _
        simp only [H2]
        sep_entail
      have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
      rw [Assn.credits_mul_apply, show c0 - c₂ - -c₂ = c0 by ring] at hres
      exact hres
    refine TriP.pure_pre fun hm1v => ?_
    subst hm1v
    -- 2b. `m2 := m' - m1; sub2 := pool + m1; pool2 := pool + m'`
    set m1 := (m' + 1) / 2
    set m2 := m' - m1
    set sub2P := poolP + m1
    set pool2P := poolP + m'
    have hm2_val : m2 = sub₂.length := by omega
    have hL_ge_m' : m' ≤ L := by have := eulerPool_ge_scratch m' B; unfold eulerScratchSize at this; omega
    refine triP_seq_assign_eq (r := 13) (v := m2)
      (EvalsTo.sub ((EvalsTo.reg 4).congr_val (show ρ₂ 4 = m' from rfl))
        ((EvalsTo.reg 12).congr_val (show ρ₂ 12 = m1 from rfl)) (by omega))
      (update_argRegs_snoc [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, 0, m1]
        rfl m2) ?_
    refine triP_seq_assign_eq (r := 14) (v := sub2P)
      (EvalsTo.add ((EvalsTo.reg 8).congr_val (show argRegs _ 8 = poolP from rfl))
        ((EvalsTo.reg 12).congr_val (show argRegs _ 12 = m1 from rfl)) (by omega))
      (update_argRegs_snoc [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, 0, m1, m2]
        rfl sub2P) ?_
    refine triP_seq_assign_eq (r := 15) (v := pool2P)
      (EvalsTo.add ((EvalsTo.reg 8).congr_val (show argRegs _ 8 = poolP from rfl))
        ((EvalsTo.reg 4).congr_val (show argRegs _ 4 = m' from rfl)) (by omega))
      (update_argRegs_snoc [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, 0, m1, m2, sub2P]
        rfl pool2P) ?_
    set ρ₃ := argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, 0, m1, m2, sub2P, pool2P]
    set c₃ : ℤ := c₂ - 15
    set L1 := eulerPoolSize 25 20 sub₁.length (Nat.clog 2 B1 + 1)
    set L2 := eulerPoolSize 25 20 sub₂.length (Nat.clog 2 B1 + 1)
    have hL1_le : L1 ≤ L - m' := eulerPool_child_le hB2 (by omega)
    have hL2_le : L2 ≤ L - m' := eulerPool_child_le hB2 (by omega)
    have hpool2_L1 : pool2P + L1 < 2 ^ w := by omega
    have hpool2_L2 : pool2P + L2 < 2 ^ w := by omega
    -- 2c. Recursive call 1: `r := self(edges, n, m, pool, m1, col, head, deg, pool2, work)`
    refine TriP.mono_pre
      (P := fun ρ => ⌜ρ = ρ₃⌝ * $ (c₃ - (bipRecCost l32Cfg d' n sub₁.length B1 : ℤ)) *
        ((((bipColorRecSpec l32Cfg w).withCost fun x _ =>
              bipRecCost l32Cfg d' x.n x.sub.length x.B).below (fun x _ => x.B) N).pre
            ⟨n, es, hloop, sub₁, col, B1⟩
            [eP, n, es.length, poolP, sub₁.length, colP, headP, degP, pool2P, work] *
          (Assn.list subP sub * Assn.list sub2P sub₂ *
            Assn.free (pool2P + L1) (L - m' - L1))))
      ?_ fun ρ => by
        have hc3_eq : c₂ - (((Expr.bin .sub (.reg 4) (.reg 12)).size : ℤ) + 2) -
            (((Expr.bin .add (.reg 8) (.reg 12)).size : ℤ) + 2) -
            (((Expr.bin .add (.reg 8) (.reg 4)).size : ℤ) + 2) = c₃ := by
          simp only [Expr.size, c₃]; push_cast; ring
        have hρ3_eq : argRegs ([eP, n, es.length, subP, m', colP, headP, degP, poolP, work,
            dH, 0, m1, m2, sub2P] ++ [pool2P]) = ρ₃ := rfl
        rw [hc3_eq, hρ3_eq]
        simp only [H2, Spec.below, Spec.withCost, bipColorRecSpec, BipRecInput.poolLen,
          Assn.mul_iSup, Assn.iSup_mul]
        rw [free_split_pool hL1_le]
        refine Assn.le_iSup_of eP (Assn.le_iSup_of poolP (Assn.le_iSup_of colP
          (Assn.le_iSup_of headP (Assn.le_iSup_of degP (Assn.le_iSup_of pool2P
            (Assn.le_iSup_of work ?_))))))
        dsimp only [L1, pool2P, sub2P, m1]
        sep_entail
    refine (triP_seq_call ih (r := 11)
      (args := [.reg 0, .reg 1, .reg 2, .reg 8, .reg 12, .reg 5, .reg 6, .reg 7, .reg 15, .reg 9])
      (x := ⟨n, es, hloop, sub₁, col, B1⟩)
      (vs := [eP, n, es.length, poolP, sub₁.length, colP, headP, degP, pool2P, work])
      (ρ := ρ₃) (c := c₃ - (bipRecCost l32Cfg d' n sub₁.length B1 : ℤ))
      (F := Assn.list subP sub * Assn.list sub2P sub₂ * Assn.free (pool2P + L1) (L - m' - L1))
      (δ₂ := bipRecErr d' n sub₂.length B1 + bipExtendBothErr d' n dH)
      (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 2).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 8).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 12).congr_val (show ρ₃ 12 = sub₁.length by exact hm1_eq.symm))
                (EvalsArgs.cons ((EvalsTo.reg 5).congr_val rfl)
                  (EvalsArgs.cons ((EvalsTo.reg 6).congr_val rfl)
                    (EvalsArgs.cons ((EvalsTo.reg 7).congr_val rfl)
                      (EvalsArgs.cons ((EvalsTo.reg 15).congr_val rfl)
                        (EvalsArgs.cons ((EvalsTo.reg 9).congr_val rfl) EvalsArgs.nil))))))))))
      fun vr1 => ?_).mono_bound (bipRec_step_err_le hB2 hm12_sum hdH_le_m')
    have hρ₄_eq : Function.update ρ₃ 11 vr1 =
        argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, vr1, m1, m2, sub2P, pool2P] :=
      update_argRegs_set [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, 0, m1, m2, sub2P, pool2P]
        (k := 11) (by simp) vr1
    simp only [hρ₄_eq]
    set ρ₄ := argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, vr1, m1, m2, sub2P, pool2P]
    set c₄ : ℤ := c₃ - (bipRecCost l32Cfg d' n sub₁.length B1 : ℤ) -
      ((argsSize [.reg 0, .reg 1, .reg 2, .reg 8, .reg 12, .reg 5, .reg 6, .reg 7, .reg 15, .reg 9] : ℤ) + 2)
    -- Unpack `col1` and call recursive call 2
    refine TriP.mono_pre
      (P := fun ρ => ⨆ (col1 : List ℕ),
        ⌜AgreeOutsideSub sub₁ col col1 ∧
          (subEdgeGraph es hloop sub₁).IsFullColoring (subEdgeGraph es hloop sub₁).maxDeg
            (colOfList es.length col1)⌝ *
        (⌜ρ = ρ₄⌝ * $ (c₄ - (bipRecCost l32Cfg d' n sub₂.length B1 : ℤ)) *
          ((((bipColorRecSpec l32Cfg w).withCost fun x _ =>
                bipRecCost l32Cfg d' x.n x.sub.length x.B).below (fun x _ => x.B) N).pre
              ⟨n, es, hloop, sub₂, col1, B1⟩
              [eP, n, es.length, sub2P, sub₂.length, colP, headP, degP, pool2P, work] *
            (Assn.list subP sub * Assn.list poolP sub₁ *
              Assn.free (pool2P + L2) (L - m' - L2)))))
      ?_ fun ρ => ?_
    swap
    · simp only [Spec.below, Spec.withCost, bipColorRecSpec, BipRecInput.poolLen]
      intro h0 c0 hx
      obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
      have hx' : (⨆ (eP_1 : ℕ) (subP_1 : ℕ) (colP_1 : ℕ) (headP_1 : ℕ) (degP_1 : ℕ)
          (poolP_1 : ℕ) (work_1 : ℕ) (col1 : List ℕ),
          ⌜[eP, n, es.length, poolP, sub₁.length, colP, headP, degP, pool2P, work] =
                [eP_1, n, es.length, subP_1, sub₁.length, colP_1, headP_1, degP_1, poolP_1, work_1] ∧
              vr1 = 0 ∧ AgreeOutsideSub sub₁ col col1 ∧
              (subEdgeGraph es hloop sub₁).IsFullColoring (subEdgeGraph es hloop sub₁).maxDeg
                (colOfList es.length col1)⌝ *
          Assn.list eP_1 (edgeCells (toNatEdges es)) * Assn.list subP_1 sub₁ *
          Assn.list colP_1 col1 * Assn.free headP_1 (n + 1) * Assn.free degP_1 n *
          Assn.free poolP_1 L1 * Assn.free work_1 (bipWorkSize l32Cfg n es.length) *
          (Assn.list subP sub * Assn.list sub2P sub₂ *
            Assn.free (pool2P + L1) (L - m' - L1))) h0 (c0 - c₄) := by
        simpa only [Assn.iSup_mul] using hx1
      obtain ⟨eP_1, subP_1, colP_1, headP_1, degP_1, poolP_1, work_1, col1, hx''⟩ := by
        simpa only [Assn.iSup_apply] using hx'
      obtain ⟨⟨heqs, _, hagree1, hfull1⟩, hmem⟩ :=
        Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
      simp only [List.cons.injEq, and_true] at heqs
      obtain ⟨rfl, _, _, rfl, _, rfl, rfl, rfl, rfl, rfl⟩ := heqs
      have hcol1L : col1.length = es.length := hagree1.1.symm.trans hcolL
      refine (Assn.iSup_apply _ _ _).mpr ⟨col1, Assn.pure_mul_apply.mpr ⟨⟨hagree1, hfull1⟩, ?_⟩⟩
      have hpool_re : Assn.free pool2P L1 * Assn.free (pool2P + L1) (L - m' - L1) =
          Assn.free pool2P L2 * Assn.free (pool2P + L2) (L - m' - L2) := by
        rw [← free_split_pool hL1_le, ← free_split_pool hL2_le]
      have hle :
          Assn.list eP (edgeCells (toNatEdges es)) * Assn.list poolP sub₁ *
            Assn.list colP col1 * Assn.free headP (n + 1) * Assn.free degP n *
            Assn.free pool2P L1 * Assn.free work (bipWorkSize l32Cfg n es.length) *
            (Assn.list subP sub * Assn.list sub2P sub₂ *
              Assn.free (pool2P + L1) (L - m' - L1)) ≤
          $ (-c₄) * (⌜ρ₄ = ρ₄⌝ * $ (c₄ - (bipRecCost l32Cfg d' n sub₂.length B1 : ℤ)) *
            ((⌜B1 < N⌝ *
              ((⨆ (eP_1 : ℕ) (subP_1 : ℕ) (colP_1 : ℕ) (headP_1 : ℕ) (degP_1 : ℕ)
                  (poolP_1 : ℕ) (work_1 : ℕ),
                ⌜[eP, n, es.length, sub2P, sub₂.length, colP, headP, degP, pool2P, work] =
                      [eP_1, n, es.length, subP_1, sub₂.length, colP_1, headP_1, degP_1, poolP_1, work_1] ∧
                    IsBipartiteEdges es ∧ 1 ≤ sub₂.length ∧ sub₂.Nodup ∧
                    (∀ e ∈ sub₂, e < es.length) ∧ col1.length = es.length ∧
                    (subEdgeGraph es hloop sub₂).maxDeg ≤ B1 ∧ B1 ≤ n ∧
                    poolP_1 + L2 < 2 ^ w ∧ work_1 + bipWorkSize l32Cfg n es.length < 2 ^ w ∧
                    (∀ m'' Δ', m'' ≤ es.length → Δ' ≤ n → l32Cfg.wordBound n m'' Δ' < 2 ^ w) ∧
                    2 < 2 ^ w⌝ *
                Assn.list eP_1 (edgeCells (toNatEdges es)) * Assn.list subP_1 sub₂ *
                Assn.list colP_1 col1 * Assn.free headP_1 (n + 1) * Assn.free degP_1 n *
                Assn.free poolP_1 L2 * Assn.free work_1 (bipWorkSize l32Cfg n es.length)) *
              $ (bipRecCost l32Cfg d' n sub₂.length B1))) *
              (Assn.list subP sub * Assn.list poolP sub₁ *
                Assn.free (pool2P + L2) (L - m' - L2)))) := by
        have hrearr :
            Assn.list eP (edgeCells (toNatEdges es)) * Assn.list poolP sub₁ *
              Assn.list colP col1 * Assn.free headP (n + 1) * Assn.free degP n *
              Assn.free pool2P L1 * Assn.free work (bipWorkSize l32Cfg n es.length) *
              (Assn.list subP sub * Assn.list sub2P sub₂ *
                Assn.free (pool2P + L1) (L - m' - L1)) =
            Assn.list eP (edgeCells (toNatEdges es)) * Assn.list sub2P sub₂ *
              Assn.list colP col1 * Assn.free headP (n + 1) * Assn.free degP n *
              (Assn.free pool2P L1 * Assn.free (pool2P + L1) (L - m' - L1)) *
              Assn.free work (bipWorkSize l32Cfg n es.length) *
              (Assn.list subP sub * Assn.list poolP sub₁) := by ac_rfl
        rw [hrearr, hpool_re]
        simp only [Assn.mul_iSup, Assn.iSup_mul]
        refine Assn.le_iSup_of eP (Assn.le_iSup_of sub2P (Assn.le_iSup_of colP
          (Assn.le_iSup_of headP (Assn.le_iSup_of degP (Assn.le_iSup_of pool2P
            (Assn.le_iSup_of work ?_))))))
        sep_entail
      have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
      rw [Assn.credits_mul_apply, show c0 - c₄ - -c₄ = c0 by ring] at hres
      exact hres
    refine TriP.exists_pre fun col1 => TriP.pure_pre fun ⟨hagree1, hfull1⟩ => ?_
    have hcol1L : col1.length = es.length := hagree1.1.symm.trans hcolL
    -- 2d. Recursive call 2: `r := self(edges, n, m, sub2, m2, col, head, deg, pool2, work)`
    refine triP_seq_call ih (r := 11)
      (args := [.reg 0, .reg 1, .reg 2, .reg 14, .reg 13, .reg 5, .reg 6, .reg 7, .reg 15, .reg 9])
      (x := ⟨n, es, hloop, sub₂, col1, B1⟩)
      (vs := [eP, n, es.length, sub2P, sub₂.length, colP, headP, degP, pool2P, work])
      (ρ := ρ₄) (c := c₄ - (bipRecCost l32Cfg d' n sub₂.length B1 : ℤ))
      (F := Assn.list subP sub * Assn.list poolP sub₁ * Assn.free (pool2P + L2) (L - m' - L2))
      (δ₂ := bipExtendBothErr d' n dH)
      (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 2).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 14).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 13).congr_val (show ρ₄ 13 = sub₂.length by exact hm2_val))
                (EvalsArgs.cons ((EvalsTo.reg 5).congr_val rfl)
                  (EvalsArgs.cons ((EvalsTo.reg 6).congr_val rfl)
                    (EvalsArgs.cons ((EvalsTo.reg 7).congr_val rfl)
                      (EvalsArgs.cons ((EvalsTo.reg 15).congr_val rfl)
                        (EvalsArgs.cons ((EvalsTo.reg 9).congr_val rfl) EvalsArgs.nil))))))))))
      fun vr2 => ?_
    have hρ₅_eq : Function.update ρ₄ 11 vr2 =
        argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, vr2, m1, m2, sub2P, pool2P] :=
      update_argRegs_set [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, vr1, m1, m2, sub2P, pool2P]
        (k := 11) (by simp) vr2
    simp only [hρ₅_eq]
    set ρ₅ := argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work, dH, vr2, m1, m2, sub2P, pool2P]
    set c₅ : ℤ := c₄ - (bipRecCost l32Cfg d' n sub₂.length B1 : ℤ) -
      ((argsSize [.reg 0, .reg 1, .reg 2, .reg 14, .reg 13, .reg 5, .reg 6, .reg 7, .reg 15, .reg 9] : ℤ) + 2)
    -- Unpack `col2`, compute `d1 := (dH + 1) / 2`, and call `fCombine`
    refine TriP.mono_pre
      (P := fun ρ => ⨆ (col2 : List ℕ),
        ⌜AgreeOutsideSub sub₂ col1 col2 ∧
          (subEdgeGraph es hloop sub₂).IsFullColoring (subEdgeGraph es hloop sub₂).maxDeg
            (colOfList es.length col2)⌝ *
        (⌜ρ = ρ₅⌝ * $ c₅ *
          (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP sub *
            Assn.list poolP (sub₁ ++ sub₂) * Assn.list colP col2 *
            Assn.free headP (n + 1) * Assn.free degP n *
            Assn.free pool2P (L - m') *
            Assn.free work (bipWorkSize l32Cfg n es.length))))
      ?_ fun ρ => ?_
    swap
    · simp only [Spec.below, Spec.withCost, bipColorRecSpec, BipRecInput.poolLen]
      intro h0 c0 hx
      obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
      have hx' : (⨆ (eP_1 : ℕ) (subP_1 : ℕ) (colP_1 : ℕ) (headP_1 : ℕ) (degP_1 : ℕ)
          (poolP_1 : ℕ) (work_1 : ℕ) (col2 : List ℕ),
          ⌜[eP, n, es.length, sub2P, sub₂.length, colP, headP, degP, pool2P, work] =
                [eP_1, n, es.length, subP_1, sub₂.length, colP_1, headP_1, degP_1, poolP_1, work_1] ∧
              vr2 = 0 ∧ AgreeOutsideSub sub₂ col1 col2 ∧
              (subEdgeGraph es hloop sub₂).IsFullColoring (subEdgeGraph es hloop sub₂).maxDeg
                (colOfList es.length col2)⌝ *
          Assn.list eP_1 (edgeCells (toNatEdges es)) * Assn.list subP_1 sub₂ *
          Assn.list colP_1 col2 * Assn.free headP_1 (n + 1) * Assn.free degP_1 n *
          Assn.free poolP_1 L2 * Assn.free work_1 (bipWorkSize l32Cfg n es.length) *
          (Assn.list subP sub * Assn.list poolP sub₁ *
            Assn.free (pool2P + L2) (L - m' - L2))) h0 (c0 - c₅) := by
        simpa only [Assn.iSup_mul] using hx1
      obtain ⟨eP_1, subP_1, colP_1, headP_1, degP_1, poolP_1, work_1, col2, hx''⟩ := by
        simpa only [Assn.iSup_apply] using hx'
      obtain ⟨⟨heqs, _, hagree2, hfull2⟩, hmem⟩ :=
        Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
      simp only [List.cons.injEq, and_true] at heqs
      obtain ⟨rfl, _, _, rfl, _, rfl, rfl, rfl, rfl, rfl⟩ := heqs
      refine (Assn.iSup_apply _ _ _).mpr ⟨col2, Assn.pure_mul_apply.mpr ⟨⟨hagree2, hfull2⟩, ?_⟩⟩
      have hjoin_sub : Assn.list poolP sub₁ * Assn.list sub2P sub₂ =
          Assn.list poolP (sub₁ ++ sub₂) := by
        rw [Assn.list_append, hm1_eq]
      have hjoin_pool2 : Assn.free pool2P L2 * Assn.free (pool2P + L2) (L - m' - L2) =
          Assn.free pool2P (L - m') := (free_split_pool hL2_le).symm
      have hle :
          Assn.list eP (edgeCells (toNatEdges es)) * Assn.list sub2P sub₂ *
            Assn.list colP col2 * Assn.free headP (n + 1) * Assn.free degP n *
            Assn.free pool2P L2 * Assn.free work (bipWorkSize l32Cfg n es.length) *
            (Assn.list subP sub * Assn.list poolP sub₁ *
              Assn.free (pool2P + L2) (L - m' - L2)) ≤
          $ (-c₅) * (⌜ρ₅ = ρ₅⌝ * $ c₅ *
            (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP sub *
              Assn.list poolP (sub₁ ++ sub₂) * Assn.list colP col2 *
              Assn.free headP (n + 1) * Assn.free degP n *
              Assn.free pool2P (L - m') *
              Assn.free work (bipWorkSize l32Cfg n es.length))) := by
        have hrearr :
            Assn.list eP (edgeCells (toNatEdges es)) * Assn.list sub2P sub₂ *
              Assn.list colP col2 * Assn.free headP (n + 1) * Assn.free degP n *
              Assn.free pool2P L2 * Assn.free work (bipWorkSize l32Cfg n es.length) *
              (Assn.list subP sub * Assn.list poolP sub₁ *
                Assn.free (pool2P + L2) (L - m' - L2)) =
            Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP sub *
              (Assn.list poolP sub₁ * Assn.list sub2P sub₂) * Assn.list colP col2 *
              Assn.free headP (n + 1) * Assn.free degP n *
              (Assn.free pool2P L2 * Assn.free (pool2P + L2) (L - m' - L2)) *
              Assn.free work (bipWorkSize l32Cfg n es.length) := by ac_rfl
        rw [hrearr, hjoin_sub, hjoin_pool2]
        sep_entail
      have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
      rw [Assn.credits_mul_apply, show c0 - c₅ - -c₅ = c0 by ring] at hres
      exact hres
    refine TriP.exists_pre fun col2 => TriP.pure_pre fun ⟨hagree2, hfull2⟩ => ?_
    have hcol2L : col2.length = es.length := hagree2.1.symm.trans hcol1L
    -- 2e. `d1 := (dH + 1) / 2`
    set d1 := (dH + 1) / 2
    refine triP_seq_assign_eq (r := 16) (v := d1)
      (EvalsTo.bin (op := .div)
        (EvalsTo.add ((EvalsTo.reg 10).congr_val (show ρ₅ 10 = dH from rfl))
          (EvalsTo.const (show 1 < 2 ^ w by omega)) (by omega))
        (EvalsTo.const hw2) (by simp only [BinOp.eval]; omega))
      (update_argRegs_snoc [eP, n, es.length, subP, m', colP, headP, degP, poolP, work,
        dH, vr2, m1, m2, sub2P, pool2P] rfl d1) ?_
    set ρ₆ := argRegs [eP, n, es.length, subP, m', colP, headP, degP, poolP, work,
      dH, vr2, m1, m2, sub2P, pool2P, d1]
    set c₆ : ℤ := c₅ - 7
    have htake : (sub₁ ++ sub₂).take m1 = sub₁ := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (sub₁ ++ sub₂).drop m1 = sub₂ := by
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show m1 - sub₁.length = 0 by omega, List.drop_zero]
    have hfull1_col2 : (subEdgeGraph es hloop ((sub₁ ++ sub₂).take m1)).IsFullColoring d1
        (colOfList es.length col2) := by
      rw [htake]
      exact IsFullColoring.mono
        (isFullColoring_of_agreeOutside hsub1 hcol1L hdisj12 hagree2 hfull1) hmax1_d1
    have hfull2_col2 : (subEdgeGraph es hloop ((sub₁ ++ sub₂).drop m1)).IsFullColoring d1
        (colOfList es.length col2) := by
      rw [hdrop]; exact IsFullColoring.mono hfull2 hmax2_d1
    have hmax12 : (subEdgeGraph es hloop (sub₁ ++ sub₂)).maxDeg ≤ dH := by
      rw [subEdgeGraph_eq_of_perm hperm, ← hdH_eq]
    -- 2f. `r := fCombine(edges, n, pool, m1, m', d1, dH, col, deg, work)`
    refine TriP.mono_pre
      (P := fun ρ => ⌜ρ = ρ₆⌝ * $ (c₆ - (bipCombineCost l32Cfg d' n (sub₁ ++ sub₂).length : ℤ)) *
        (((bipCombineSpec l32Cfg w).withCost fun x _ =>
            bipCombineCost l32Cfg d' x.n x.sub.length).pre
            ⟨n, es, hloop, sub₁ ++ sub₂, m1, d1, dH, col2⟩
            [eP, n, poolP, m1, (sub₁ ++ sub₂).length, d1, dH, colP, degP, work] *
          (Assn.list subP sub * Assn.free headP (n + 1) * Assn.free pool2P (L - m'))))
      ?_ fun ρ => by
        have hc6_eq : c₅ - (((Expr.bin .div (.bin .add (.reg 10) (.const 1)) (.const 2)).size : ℤ) + 2) =
            c₆ := by simp only [Expr.size, c₆]; push_cast; ring
        have hρ6_eq : argRegs ([eP, n, es.length, subP, m', colP, headP, degP, poolP, work,
            dH, vr2, m1, m2, sub2P, pool2P] ++ [d1]) = ρ₆ := rfl
        rw [hc6_eq, hρ6_eq]
        simp only [Spec.withCost, bipCombineSpec, Assn.mul_iSup, Assn.iSup_mul]
        refine Assn.le_iSup_of eP (Assn.le_iSup_of poolP (Assn.le_iSup_of colP
          (Assn.le_iSup_of degP (Assn.le_iSup_of work ?_))))
        have hlen12 : (sub₁ ++ sub₂).length = m' := by simp [hm12_sum]
        have hwb12 : l32Cfg.wordBound n (sub₁ ++ sub₂).length dH < 2 ^ w :=
          hwb (sub₁ ++ sub₂).length dH (by omega) hdH_le_n
        sep_entail
    refine (triP_seq_call hComb (r := 11)
      (args := [.reg 0, .reg 1, .reg 8, .reg 12, .reg 4, .reg 16, .reg 10, .reg 5, .reg 7, .reg 9])
      (x := ⟨n, es, hloop, sub₁ ++ sub₂, m1, d1, dH, col2⟩)
      (vs := [eP, n, poolP, m1, (sub₁ ++ sub₂).length, d1, dH, colP, degP, work])
      (ρ := ρ₆) (c := c₆ - (bipCombineCost l32Cfg d' n (sub₁ ++ sub₂).length : ℤ))
      (F := Assn.list subP sub * Assn.free headP (n + 1) * Assn.free pool2P (L - m'))
      (δ₂ := 0)
      (EvalsArgs.cons ((EvalsTo.reg 0).congr_val rfl)
        (EvalsArgs.cons ((EvalsTo.reg 1).congr_val rfl)
          (EvalsArgs.cons ((EvalsTo.reg 8).congr_val rfl)
            (EvalsArgs.cons ((EvalsTo.reg 12).congr_val rfl)
              (EvalsArgs.cons ((EvalsTo.reg 4).congr_val (show ρ₆ 4 = (sub₁ ++ sub₂).length by
                  change m' = (sub₁ ++ sub₂).length; simp [hm12_sum]))
                (EvalsArgs.cons ((EvalsTo.reg 16).congr_val rfl)
                  (EvalsArgs.cons ((EvalsTo.reg 10).congr_val rfl)
                    (EvalsArgs.cons ((EvalsTo.reg 5).congr_val rfl)
                      (EvalsArgs.cons ((EvalsTo.reg 7).congr_val rfl)
                        (EvalsArgs.cons ((EvalsTo.reg 9).congr_val rfl) EvalsArgs.nil))))))))))
      fun vcomb => ?_).mono_bound (by rw [add_zero])
    -- 2g. `return 0`
    have hcost_step := bipRec_step_cost_le (l32Cfg := l32Cfg) (n := n) hd' hm'1 hB2 hm12_sum
    refine triP_ret_const (v := 0) (by omega) ?_
    simp only [Spec.below, Spec.withCost, bipCombineSpec, bipColorRecSpec, BipRecInput.poolLen,
      Outcome.value, Assn.mul_iSup, Assn.iSup_mul]
    refine iSup_le fun eP_1 => iSup_le fun poolP_1 => iSup_le fun colP_1 =>
      iSup_le fun degP_1 => iSup_le fun work_1 => iSup_le fun col3 => ?_
    refine Assn.le_iSup_of eP (Assn.le_iSup_of subP (Assn.le_iSup_of colP (Assn.le_iSup_of headP
      (Assn.le_iSup_of degP (Assn.le_iSup_of poolP (Assn.le_iSup_of work
        (Assn.le_iSup_of col3 ?_)))))))
    intro h0 c0 hx
    have hx1 := Assn.credits_mul_apply.mp hx
    obtain ⟨⟨heqs, _, hagree3, hfull3⟩, hmem⟩ :=
      Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx1)
    simp only [List.cons.injEq, and_true] at heqs
    obtain ⟨rfl, _, rfl, _, _, _, _, rfl, rfl, rfl⟩ := heqs
    have hagree_tot : AgreeOutsideSub sub col col3 := by
      have ha1 : AgreeOutsideSub sub col col1 :=
        AgreeOutsideSub.mono (fun e he => hperm.subset (List.mem_append_left _ he)) hagree1
      have ha2 : AgreeOutsideSub sub col1 col2 :=
        AgreeOutsideSub.mono (fun e he => hperm.subset (List.mem_append_right _ he)) hagree2
      have ha3 : AgreeOutsideSub sub col2 col3 :=
        AgreeOutsideSub.mono (fun e he => hperm.subset he) hagree3
      exact AgreeOutsideSub.trans (AgreeOutsideSub.trans ha1 ha2) ha3
    have hfull_sub : (subEdgeGraph es hloop sub).IsFullColoring
        (subEdgeGraph es hloop sub).maxDeg (colOfList es.length col3) := by
      rw [← hdH_eq, ← subEdgeGraph_eq_of_perm hperm]
      exact hfull3
    have hlen12 : (sub₁ ++ sub₂).length = m' := by simp [hm12_sum]
    have hpool_join : Assn.free poolP (sub₁ ++ sub₂).length * Assn.free pool2P (L - m') =
        Assn.free poolP L := by
      rw [hlen12]; exact (free_split_pool hL_ge_m').symm
    have hc_rem : c₆ - (bipCombineCost l32Cfg d' n (sub₁ ++ sub₂).length : ℤ) -
        ((argsSize [.reg 0, .reg 1, .reg 8, .reg 12, .reg 4, .reg 16, .reg 10, .reg 5, .reg 7, .reg 9] : ℤ) + 2) - 2 =
        (C0 : ℤ) - (subMaxDegCost m' : ℤ) - (eulerPrepPartCost m' : ℤ) -
        (bipRecCost l32Cfg d' n sub₁.length B1 : ℤ) -
        (bipRecCost l32Cfg d' n sub₂.length B1 : ℤ) -
        (bipCombineCost l32Cfg d' n m' : ℤ) - 79 := by
      rw [hlen12]
      simp only [c₆, c₅, c₄, c₃, c₂, c_e, c₁, argsSize, Expr.size]; ring
    have hfin :
        $ (c₆ - (bipCombineCost l32Cfg d' n (sub₁ ++ sub₂).length : ℤ) -
            ((argsSize [.reg 0, .reg 1, .reg 8, .reg 12, .reg 4, .reg 16, .reg 10, .reg 5, .reg 7, .reg 9] : ℤ) + 2) - 2) *
          (Assn.list eP (edgeCells (toNatEdges es)) * (Assn.free poolP (sub₁ ++ sub₂).length *
            (Assn.list colP col3 * (Assn.free degP n *
              (Assn.free work (bipWorkSize l32Cfg n es.length) *
                (Assn.list subP sub * (Assn.free headP (n + 1) * Assn.free pool2P (L - m')))))))) ≤
        (⌜[eP, n, es.length, subP, m', colP, headP, degP, poolP, work] =
              [eP, n, es.length, subP, sub.length, colP, headP, degP, poolP, work] ∧
            0 = 0 ∧ AgreeOutsideSub sub col col3 ∧
            (subEdgeGraph es hloop sub).IsFullColoring (subEdgeGraph es hloop sub).maxDeg
              (colOfList es.length col3)⌝ *
          Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP sub *
          Assn.list colP col3 * Assn.free headP (n + 1) * Assn.free degP n *
          Assn.free poolP L * Assn.free work (bipWorkSize l32Cfg n es.length)) * Assn.gc := by
      have hrearr :
          Assn.list eP (edgeCells (toNatEdges es)) * (Assn.free poolP (sub₁ ++ sub₂).length *
            (Assn.list colP col3 * (Assn.free degP n *
              (Assn.free work (bipWorkSize l32Cfg n es.length) *
                (Assn.list subP sub * (Assn.free headP (n + 1) * Assn.free pool2P (L - m'))))))) =
          Assn.list eP (edgeCells (toNatEdges es)) * Assn.list subP sub *
            Assn.list colP col3 * Assn.free headP (n + 1) * Assn.free degP n *
            (Assn.free poolP (sub₁ ++ sub₂).length * Assn.free pool2P (L - m')) *
            Assn.free work (bipWorkSize l32Cfg n es.length) := by ac_rfl
      rw [hrearr, hpool_join, hc_rem]
      dsimp only [m']
      sep_entail
      dsimp only [C0, m', B1] at hcost_step ⊢; omega
    simpa only [eq_self_iff_true] using hfin h0 c0 (Assn.credits_mul_apply.mpr
      (by simpa only [mul_assoc] using hmem))

end Sec3Top

end Vizing
