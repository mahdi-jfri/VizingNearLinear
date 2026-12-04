module

public import Vizing.Sec3Top.BipBaseSetup
public import WordRAM.Sep.ProbLoop
import Mathlib.Tactic.Ring

/-!
# Probabilistic matching-extension loops on `bipBase` (`ExtendMatchingProg`)

Implements the repeated Lemma 3.2 matching-extension loops of Theorem 3.1 (`bipartite.tex`,
Lines 25–30) on top of `bipBase` and `Lemma32MeetsP`:

* General `TriP` sequential composition helpers (`triP_seq_assign`, `triP_seq_call`,
  `triP_seq_det_call`, `triP_ret_const`, `argRegs_snoc_zero`) reused by the recursive
  Theorem 3.1 program.
* `bipExtendMatchingProg` and `bipExtendMatchingProg_meetsP`: repeatedly invokes `fL32` and
  `bipCompactUProg` in a `while 0 < uLen` loop until an uncolored matching `U` of size `≤ m' / Δ`
  is completely colored, returning `uBuf` and `scr` completely zeroed (`Assn.free`). Proved by
  `TriP.loop_nat` indexed by `matchingIters Δ uLen ≤ 20 * Δ * (Nat.log 2 (max n 2) + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep
open scoped ENNReal

namespace Vizing

namespace Sec3Top

open EdgeGraph Bipartite Sec3

/-! ### 1. General `TriP` sequential helpers -/

/-- A call's postcondition never holds on a `.returned` outcome. -/
theorem callPost_returned_le {ρ ρ' : Regs} {r u : ℕ} {c : ℤ} {G : ℕ → Assn} {X : Assn} :
    (⨆ v, ⌜Outcome.returned u = .normal ∧ ρ' = Function.update ρ r v⌝ * $ c * G v) ≤ X := by
  intro h c' hx
  obtain ⟨v, hx⟩ := (Assn.iSup_apply _ _ _).mp hx
  exact absurd (Assn.pure_credits_apply.mp hx).1.1 (by simp)

/-- Appending `0` to `argRegs` leaves the register file unchanged. -/
theorem argRegs_snoc_zero (xs : List ℕ) : argRegs (xs ++ [0]) = argRegs xs := by
  funext i
  simp only [argRegs, List.getD_eq_getElem?_getD]
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := xs) (by omega)]
    by_cases h0 : i - xs.length = 0
    · simp [h0]
    · rw [List.getElem?_eq_none (by simp; omega)]

/-- Sequence an assignment `.assign r e` (cost `e.size + 2`, error `0`) before a probabilistic
continuation `t`. -/
theorem triP_seq_assign {w : ℕ} {p : Program} {ρ : Regs} {c : ℤ} {H : Assn}
    {r : ℕ} {e : Expr} {v : ℕ} {t : Stmt} {Q : Outcome → Regs → Assn} {δ : ENNReal}
    (he : EvalsTo w ρ H e v)
    (ht : TriP w p (fun ρ' => ⌜ρ' = Function.update ρ r v⌝ * $ (c - (e.size + 2)) * H) t Q δ) :
    TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.seq (.assign r e) t) Q δ := by
  have h1 : TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (c - 1) * H) (.assign r e)
      (fun o ρ' => ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * $ (c - 1 - (e.size + 1)) * H) 0 :=
    TriP.of_tri (Tri.assign he)
  have h2 : TriP w p (fun ρ' => ⌜Outcome.normal = .normal ∧ ρ' = Function.update ρ r v⌝ *
      $ (c - 1 - (e.size + 1)) * H) t Q δ := by
    refine ht.mono_pre fun ρ' h c' hx => ?_
    obtain ⟨⟨_, hρ⟩, hc⟩ := Assn.pure_credits_apply.mp hx
    exact Assn.pure_credits_apply.mpr ⟨hρ, by convert hc using 1; ring⟩
  have hseq := (TriP.seq h1 h2 fun u ρ' h c' hx =>
    absurd (Assn.pure_credits_apply.mp hx).1.1 (by simp)).mono_bound (by rw [zero_add])
  refine hseq.mono_pre fun ρ' h c' hx => ?_
  obtain ⟨rfl, hc⟩ := Assn.pure_credits_apply.mp hx
  rw [Assn.credits_mul_apply]
  exact Assn.pure_credits_apply.mpr ⟨rfl, by convert hc using 1; ring⟩

/-- Sequence a probabilistic call `.call r f args` (cost `argsSize args + 2`, error `δ₁ + δ₂`)
before a continuation `t`. -/
theorem triP_seq_call {α : Type*} {w : ℕ} {p : Program} {f r : ℕ} {args : List Expr}
    {S : Spec α} {δ₁ : α → List ℕ → ENNReal} (hf : MeetsP w p f S δ₁)
    {x : α} {vs : List ℕ} {ρ : Regs} {c : ℤ} {F : Assn} {t : Stmt}
    {Q : Outcome → Regs → Assn} {δ₂ : ENNReal}
    (hargs : EvalsArgs w ρ (S.pre x vs * F) args vs)
    (ht : ∀ v, TriP w p (fun ρ' => ⌜ρ' = Function.update ρ r v⌝ *
      $ (c - (argsSize args + 2)) * (S.post x vs v * F)) t Q δ₂) :
    TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * (S.pre x vs * F)) (.seq (.call r f args) t) Q
      (δ₁ x vs + δ₂) := by
  have h1 := TriP.call hf (r := r) (args := args) (x := x) (vs := vs) (ρ := ρ) (c := c - 1)
    (F := F) hargs
  have h2 : TriP w p (fun ρ' => ⨆ v, ⌜Outcome.normal = .normal ∧ ρ' = Function.update ρ r v⌝ *
      $ (c - 1 - (argsSize args + 1)) * (S.post x vs v * F)) t Q δ₂ := by
    refine TriP.exists_pre fun v => (ht v).mono_pre fun ρ' h c' hx => ?_
    obtain ⟨⟨_, hρ⟩, hc⟩ := Assn.pure_credits_apply.mp hx
    exact Assn.pure_credits_apply.mpr ⟨hρ, by convert hc using 1; ring⟩
  refine (TriP.seq h1 h2 fun _ _ => callPost_returned_le).mono_pre fun ρ' h c' hx => ?_
  obtain ⟨rfl, hc⟩ := Assn.pure_credits_apply.mp hx
  rw [Assn.credits_mul_apply]
  exact Assn.pure_credits_apply.mpr ⟨rfl, by convert hc using 1; ring⟩

/-- Sequence a deterministic call `.call r f args` (cost `argsSize args + 2`, error `0 + δ₂ = δ₂`)
before a probabilistic continuation `t`. -/
theorem triP_seq_det_call {α : Type*} {w : ℕ} {p : Program} {f r : ℕ} {args : List Expr}
    {S : Spec α} (hf : Meets w p f S)
    {x : α} {vs : List ℕ} {ρ : Regs} {c : ℤ} {F : Assn} {t : Stmt}
    {Q : Outcome → Regs → Assn} {δ₂ : ENNReal}
    (hargs : EvalsArgs w ρ (S.pre x vs * F) args vs)
    (ht : ∀ v, TriP w p (fun ρ' => ⌜ρ' = Function.update ρ r v⌝ *
      $ (c - (argsSize args + 2)) * (S.post x vs v * F)) t Q δ₂) :
    TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * (S.pre x vs * F)) (.seq (.call r f args) t) Q δ₂ :=
  (triP_seq_call (MeetsP.of_meets hf) hargs ht).mono_bound (by rw [zero_add])

/-- Return a constant `v` with error `0`, paying `2` credits (`const.size + 1 = 2`). -/
theorem triP_ret_const {w : ℕ} {p : Program} {ρ : Regs} {c : ℤ} {H : Assn}
    {v : ℕ} {Q : Outcome → Regs → Assn} (hv : v < 2 ^ w)
    (hpost : $ (c - 2) * H ≤ Q (.returned v) ρ * Assn.gc) :
    TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ c * H) (.ret (.const v)) Q 0 := by
  refine TriP.of_tri ((Tri.ret (ρ := ρ) (c := c) (H := H) (EvalsTo.const hv)).conseq
    (fun _ => Assn.le_mul_gc _) fun o ρ' h c' hx => ?_)
  obtain ⟨⟨rfl, rfl⟩, hc⟩ := Assn.pure_credits_apply.mp hx
  refine hpost h c' (Assn.credits_mul_apply.mpr ?_)
  simpa [Expr.size] using hc

/-! ### 2. Matching and `filterUncolList` pure lemmas -/

/-- A matching in a loopless graph on `Fin n` has at most `n` edges. -/
theorem isMatching_card_le_n {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {U : Finset (Fin m)} (hm : G.IsMatching U) : U.card ≤ n := by
  classical
  have hpick : ∀ e : Fin m, ∃ u : Fin n, u ∈ G.ends e := fun e =>
    Sym2.ind (fun a _ => ⟨a, Sym2.mem_mk_left a _⟩) (G.ends e)
  choose f hf using hpick
  have hinj : Set.InjOn f U := by
    intro e₁ he₁ e₂ he₂ heq
    by_contra hne
    exact hm.2 e₁ he₁ e₂ he₂ hne (f e₁) (hf e₁) (heq ▸ hf e₂)
  calc U.card = (U.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

theorem filterUncolList_lt {m : ℕ} (χ : Fin m → Option ℕ) {uList : List ℕ}
    (hlt : ∀ e ∈ uList, e < m) : ∀ e ∈ filterUncolList χ uList, e < m := fun e he =>
  hlt e (List.mem_of_mem_filter he)

/-- One step of the matching-extension loop: combining `G.ExtendsTo Δ χ₀ χCur (U₀ \ UCur)` with
Lemma 3.2's `G.ExtendsTo Δ χCur χ' C` (`C ⊆ UCur`) yields `G.ExtendsTo Δ χ₀ χ' (U₀ \ UNext)`
and `UNext.card + C.card ≤ UCur.card`, where `UNext = UCur.filter (χ' · = none)`. -/
theorem extendsTo_loop_step {V E : Type*} [DecidableEq E] {G : EdgeGraph V E} {Δ : ℕ}
    {χ₀ χCur χ' : E → Option ℕ} {U₀ UCur C : Finset E}
    (hU0E : U₀ ⊆ G.edges) (hsub : UCur ⊆ U₀) (hC_sub : C ⊆ UCur)
    (hext0 : G.ExtendsTo Δ χ₀ χCur (U₀ \ UCur))
    (hext1 : G.ExtendsTo Δ χCur χ' C) :
    let UNext := UCur.filter fun e => χ' e = none
    UNext ⊆ U₀ ∧
    G.ExtendsTo Δ χ₀ χ' (U₀ \ UNext) ∧
    UNext.card + C.card ≤ UCur.card := by
  intro UNext
  have hUNext_sub_UCur : UNext ⊆ UCur := Finset.filter_subset _ _
  have hUNext_sub : UNext ⊆ U₀ := hUNext_sub_UCur.trans hsub
  have hdisj : Disjoint UNext C := by
    rw [Finset.disjoint_left]
    intro e heN heC
    exact hext1.2.1 e heC (Finset.mem_filter.mp heN).2
  have hcard : UNext.card + C.card ≤ UCur.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hUNext_sub_UCur hC_sub)
  refine ⟨hUNext_sub, ⟨hext1.1, fun e heDiff => ?_,
    fun e heE hcol0 => hext1.2.2 e heE (hext0.2.2 e heE hcol0)⟩, hcard⟩
  obtain ⟨heU0, heNotN⟩ := Finset.mem_sdiff.mp heDiff
  by_cases heUCur : e ∈ UCur
  · intro hnone
    exact heNotN (Finset.mem_filter.mpr ⟨heUCur, hnone⟩)
  · exact hext1.2.2 e (hU0E heU0) (hext0.2.1 e (Finset.mem_sdiff.mpr ⟨heU0, heUCur⟩))

/-- Combining `U₁` extension and `U₂'` extension gives a full `Δ`-coloring whenever every
uncolored edge of `χ₀` lies in `U₁ ∪ U₂`. -/
theorem isFullColoring_of_extendBoth {V E : Type*} [DecidableEq E] {G : EdgeGraph V E} {Δ : ℕ}
    {χ₀ χ₁ χ₂ : E → Option ℕ} {U₁ U₂ : Finset E}
    (huncol : ∀ e ∈ G.edges, χ₀ e = none ↔ e ∈ U₁ ∨ e ∈ U₂)
    (hext1 : G.ExtendsTo Δ χ₀ χ₁ U₁)
    (hext2 : G.ExtendsTo Δ χ₁ χ₂ (U₂.filter fun e => χ₁ e = none)) :
    G.IsFullColoring Δ χ₂ := by
  refine ⟨hext2.1, fun e heE => ?_⟩
  by_cases h0 : χ₀ e = none
  · rcases (huncol e heE).mp h0 with he1 | he2
    · exact hext2.2.2 e heE (hext1.2.1 e he1)
    · by_cases h1 : χ₁ e = none
      · exact hext2.2.1 e (Finset.mem_filter.mpr ⟨he2, h1⟩)
      · exact hext2.2.2 e heE h1
  · exact hext2.2.2 e heE (hext1.2.2 e heE h0)

theorem bipBase_isPartial {h : ℕ} {cfg : BipBaseCfg} {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)}
    {χ : Fin cfg.m → Option ℕ} :
    bipBase h cfg G χ ≤ ⌜G.IsPartialColoring cfg.Δ χ⌝ * bipBase h cfg G χ := by
  intro hp c hx
  refine Assn.pure_mul_apply.mpr ⟨?_, hx⟩
  simp only [bipBase, Assn.iSup_apply] at hx
  rcases hx with ⟨uArr, vArr, basePhi, baseInc, ccHead, ccPrev, ccNext, ccL, hx⟩
  have hinv : BipBaseInv cfg G χ uArr vArr basePhi baseInc ccHead ccPrev ccNext ccL :=
    (Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx)).1
  exact hinv.isPartial

/-! ### 3. Single-matching extension loop (`bipExtendMatchingProg`) -/

/-- Repeatedly invoke Lemma 3.2 (`fL32`) and compact the remaining uncolored edges (`fCompactU`)
until `uLen == 0`. Returns `0` with `uBuf` and `scr` completely zeroed. -/
wram_def bipExtendMatchingProg (fL32 fCompactU : ℕ) (baseH, uBuf, uLen, scr) {
  while 0 < uLen {
    r := fL32(baseH, uBuf, uLen, scr)
    uLen := fCompactU(baseH, uBuf, uLen)
  }
  return 0
}

/-- Bundled input for `bipExtendMatchingSpec`. -/
structure BipExtMatchInput where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ : Fin cfg.m → Option ℕ
  uList : List ℕ
  cap : ℕ

/-- Cost of one iteration of `bipExtendMatchingProg` at confidence `d' ≥ 1`. -/
def bipExtIterCost (l32Cfg : Lemma32Cfg) (d' n m' Δ : ℕ) : ℕ :=
  lemma32Cost l32Cfg d' n m' Δ + 95 * (m' / Δ) + 80

/-- Total step budget of `bipExtendMatchingProg` from a matching of size `u0`. -/
def bipExtMatchCost (l32Cfg : Lemma32Cfg) (d' n m' Δ u0 : ℕ) : ℕ :=
  matchingIters Δ u0 * bipExtIterCost l32Cfg d' n m' Δ + 30

/-- Specification of `bipExtendMatchingProg`: extends `χ` in `bipBase` to all edges of the
uncolored matching `uList` (of size `≤ m' / Δ`, padded to `cap` cells with zeros), returning
`uBuf[0 .. cap - 1]` and `scr` completely zeroed. -/
def bipExtendMatchingSpec (l32Cfg : Lemma32Cfg) (w : ℕ) : Spec BipExtMatchInput where
  pre x args :=
    let U := edgeFinsetOfList x.cfg.m x.uList
    ⨆ (h : ℕ) (uPtr : ℕ) (scrPtr : ℕ),
      ⌜args = [h, uPtr, x.uList.length, scrPtr] ∧
        x.G.toSimpleGraph.IsBipartite ∧
        2 ≤ x.cfg.Δ ∧
        x.cfg.Δ ≤ x.cfg.m ∧
        x.uList.length ≤ x.cap ∧
        x.uList.length ≤ x.cfg.m / x.cfg.Δ ∧
        x.uList.Nodup ∧
        (∀ e ∈ x.uList, e < x.cfg.m) ∧
        x.G.IsMatching U ∧
        (∀ e ∈ U, x.χ e = none) ∧
        x.cap + 1 < 2 ^ w ∧
        l32Cfg.wordBound x.cfg.n x.cfg.m x.cfg.Δ < 2 ^ w⌝ *
      bipBase h x.cfg x.G x.χ *
      Assn.list uPtr (x.uList ++ List.replicate (x.cap - x.uList.length) 0) *
      Assn.free scrPtr (l32Cfg.scratchSize x.cfg.n x.cfg.m x.cfg.Δ)
  post x args v :=
    let U := edgeFinsetOfList x.cfg.m x.uList
    ⨆ (h : ℕ) (uPtr : ℕ) (scrPtr : ℕ) (χ' : Fin x.cfg.m → Option ℕ),
      ⌜args = [h, uPtr, x.uList.length, scrPtr] ∧ v = 0 ∧
        x.G.ExtendsTo x.cfg.Δ x.χ χ' U⌝ *
      bipBase h x.cfg x.G χ' *
      Assn.free uPtr x.cap *
      Assn.free scrPtr (l32Cfg.scratchSize x.cfg.n x.cfg.m x.cfg.Δ)

theorem list_split_pad {uPtr cap : ℕ} {uList : List ℕ} :
    Assn.list uPtr (uList ++ List.replicate (cap - uList.length) 0) =
      Assn.list uPtr uList * Assn.free (uPtr + uList.length) (cap - uList.length) := by
  rw [Assn.list_append]; rfl

theorem list_rejoin_pad {uPtr cap : ℕ} {uOld uNew : List ℕ}
    (h1 : uNew.length ≤ uOld.length) (h2 : uOld.length ≤ cap) :
    Assn.list uPtr (uNew ++ List.replicate (uOld.length - uNew.length) 0) *
        Assn.free (uPtr + uOld.length) (cap - uOld.length) =
      Assn.list uPtr (uNew ++ List.replicate (cap - uNew.length) 0) := by
  have hlen : (uNew ++ List.replicate (uOld.length - uNew.length) 0).length = uOld.length := by
    simp; omega
  have happ := Assn.list_append uPtr (uNew ++ List.replicate (uOld.length - uNew.length) 0)
    (List.replicate (cap - uOld.length) 0)
  rw [hlen] at happ
  change Assn.list uPtr (uNew ++ List.replicate (uOld.length - uNew.length) 0) *
      Assn.list (uPtr + uOld.length) (List.replicate (cap - uOld.length) 0) = _
  rw [← happ, List.append_assoc, ← List.replicate_add]
  have hsub_add : uOld.length - uNew.length + (cap - uOld.length) = cap - uNew.length := by omega
  rw [hsub_add]

theorem evalsArgs_regs4 {w : ℕ} {ρ : Regs} {H : Assn} {a b c d : ℕ}
    (ha : ρ 0 = a) (hb : ρ 1 = b) (hc : ρ 2 = c) (hd : ρ 3 = d) :
    EvalsArgs w ρ H [.reg 0, .reg 1, .reg 2, .reg 3] [a, b, c, d] :=
  EvalsArgs.cons ((EvalsTo.reg 0).congr_val ha)
    (EvalsArgs.cons ((EvalsTo.reg 1).congr_val hb)
      (EvalsArgs.cons ((EvalsTo.reg 2).congr_val hc)
        (EvalsArgs.cons ((EvalsTo.reg 3).congr_val hd) EvalsArgs.nil)))

theorem evalsArgs_regs3 {w : ℕ} {ρ : Regs} {H : Assn} {a b c : ℕ}
    (ha : ρ 0 = a) (hb : ρ 1 = b) (hc : ρ 2 = c) :
    EvalsArgs w ρ H [.reg 0, .reg 1, .reg 2] [a, b, c] :=
  EvalsArgs.cons ((EvalsTo.reg 0).congr_val ha)
    (EvalsArgs.cons ((EvalsTo.reg 1).congr_val hb)
      (EvalsArgs.cons ((EvalsTo.reg 2).congr_val hc) EvalsArgs.nil))

/-- `bipExtendMatchingProg` extends `χ` to the entire uncolored matching `U`, failing with
probability at most `matchingIters Δ uList.length * ((max n 2) ^ d')⁻¹`. -/
theorem bipExtendMatchingProg_meetsP {l32Cfg : Lemma32Cfg} {w : ℕ} {p : Program}
    {f fL32 fCompactU : ℕ}
    (hp : p.procs[f]? = some (bipExtendMatchingProg fL32 fCompactU))
    (hL32 : Lemma32MeetsP l32Cfg w p fL32)
    (hComp : Meets w p fCompactU ((bipCompactUSpec w).withCost fun x _ =>
      bipCompactUCost x.2.2.2.length))
    {d' : ℕ} (hd' : 1 ≤ d') :
    MeetsP w p f
      ((bipExtendMatchingSpec l32Cfg w).withCost fun x _ =>
        bipExtMatchCost l32Cfg d' x.cfg.n x.cfg.m x.cfg.Δ x.uList.length)
      (fun x _ => (matchingIters x.cfg.Δ x.uList.length : ENNReal) *
        (((max x.cfg.n 2 : ℕ) : ENNReal) ^ d')⁻¹) := by
  have hL32d := hL32 d' hd'
  refine ⟨bipExtendMatchingProg fL32 fCompactU, hp, fun x args => ?_⟩
  rcases x with ⟨cfg, G, χ₀, u₀, cap⟩
  set U₀ := edgeFinsetOfList cfg.m u₀
  set δ : ENNReal := (((max cfg.n 2 : ℕ) : ENNReal) ^ d')⁻¹
  set iterC := bipExtIterCost l32Cfg d' cfg.n cfg.m cfg.Δ
  set k₀ := matchingIters cfg.Δ u₀.length
  refine TriP.mono_pre
    (P := fun ρ => ⨆ (h : ℕ) (uPtr : ℕ) (scrPtr : ℕ),
      ⌜args = [h, uPtr, u₀.length, scrPtr] ∧
        G.toSimpleGraph.IsBipartite ∧ 2 ≤ cfg.Δ ∧ cfg.Δ ≤ cfg.m ∧
        u₀.length ≤ cap ∧ u₀.length ≤ cfg.m / cfg.Δ ∧ u₀.Nodup ∧
        (∀ e ∈ u₀, e < cfg.m) ∧ G.IsMatching U₀ ∧ (∀ e ∈ U₀, χ₀ e = none) ∧
        cap + 1 < 2 ^ w ∧ l32Cfg.wordBound cfg.n cfg.m cfg.Δ < 2 ^ w ∧
        G.IsPartialColoring cfg.Δ χ₀⌝ *
      (⌜ρ = argRegs args⌝ *
        $ (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u₀.length) *
        bipBase h cfg G χ₀ *
        Assn.list uPtr (u₀ ++ List.replicate (cap - u₀.length) 0) *
        Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)))
    ?_ fun ρ => by
      simp only [Spec.withCost, bipExtendMatchingSpec]
      intro h0 c0 hx
      obtain ⟨rfl, hx1⟩ := Assn.pure_mul_apply.mp hx
      have hx_c : (⨆ (h : ℕ) (uPtr : ℕ) (scrPtr : ℕ),
          ⌜args = [h, uPtr, u₀.length, scrPtr] ∧
            G.toSimpleGraph.IsBipartite ∧ 2 ≤ cfg.Δ ∧ cfg.Δ ≤ cfg.m ∧
            u₀.length ≤ cap ∧ u₀.length ≤ cfg.m / cfg.Δ ∧ u₀.Nodup ∧
            (∀ e ∈ u₀, e < cfg.m) ∧ G.IsMatching U₀ ∧ (∀ e ∈ U₀, χ₀ e = none) ∧
            cap + 1 < 2 ^ w ∧ l32Cfg.wordBound cfg.n cfg.m cfg.Δ < 2 ^ w⌝ *
          bipBase h cfg G χ₀ *
          Assn.list uPtr (u₀ ++ List.replicate (cap - u₀.length) 0) *
          Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)) h0
          (c0 - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u₀.length : ℤ)) :=
        Assn.credits_mul_apply.mp (by rw [mul_comm]; exact hx1)
      obtain ⟨h, uPtr, scrPtr, hx''⟩ := by simpa only [Assn.iSup_apply] using hx_c
      obtain ⟨hfacts, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
      have hpart_mem : (⌜G.IsPartialColoring cfg.Δ χ₀⌝ * bipBase h cfg G χ₀ *
          (Assn.list uPtr (u₀ ++ List.replicate (cap - u₀.length) 0) *
          Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ))) h0
          (c0 - (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u₀.length : ℤ)) :=
        Assn.mul_le_mul_of_le bipBase_isPartial le_rfl h0 _ hmem
      obtain ⟨hpart, hmem'⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpart_mem)
      refine (Assn.iSup_apply _ _ _).mpr ⟨h, (Assn.iSup_apply _ _ _).mpr ⟨uPtr,
        (Assn.iSup_apply _ _ _).mpr ⟨scrPtr, Assn.pure_mul_apply.mpr ⟨⟨hfacts.1, hfacts.2.1,
          hfacts.2.2.1, hfacts.2.2.2.1, hfacts.2.2.2.2.1, hfacts.2.2.2.2.2.1,
          hfacts.2.2.2.2.2.2.1, hfacts.2.2.2.2.2.2.2.1, hfacts.2.2.2.2.2.2.2.2.1,
          hfacts.2.2.2.2.2.2.2.2.2.1, hfacts.2.2.2.2.2.2.2.2.2.2.1,
          hfacts.2.2.2.2.2.2.2.2.2.2.2, hpart⟩, ?_⟩⟩⟩⟩
      have hfin : (⌜argRegs args = argRegs args⌝ *
          $ (bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u₀.length) *
          bipBase h cfg G χ₀ *
          Assn.list uPtr (u₀ ++ List.replicate (cap - u₀.length) 0) *
          Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)) h0 c0 := by
        simp only [mul_assoc]
        exact Assn.pure_mul_apply.mpr ⟨trivial, Assn.credits_mul_apply.mpr (by
          simpa only [mul_assoc] using hmem')⟩
      exact hfin
  refine TriP.exists_pre fun h => TriP.exists_pre fun uPtr => TriP.exists_pre fun scrPtr => ?_
  refine TriP.pure_pre fun ⟨hargs, hbip, hΔ2, hΔm, hcap_ge, hdiv_le, hnd₀, hlt₀, hmatch₀, huncol₀,
      hcapw, hwbw, hpart₀⟩ => ?_
  subst hargs
  have hw1 : 1 < 2 ^ w := by omega
  have hΔ1 : 1 ≤ cfg.Δ := by omega
  let Inv : ℕ → Regs → Assn := fun k ρ =>
    ⨆ (uCur : List ℕ) (χCur : Fin cfg.m → Option ℕ) (rVal : ℕ),
      ⌜ρ = argRegs [h, uPtr, uCur.length, scrPtr, rVal] ∧
        matchingIters cfg.Δ uCur.length = k ∧
        uCur.length ≤ cap ∧
        uCur.length ≤ cfg.m / cfg.Δ ∧
        uCur.Nodup ∧
        (∀ e ∈ uCur, e < cfg.m) ∧
        edgeFinsetOfList cfg.m uCur ⊆ U₀ ∧
        (∀ e ∈ edgeFinsetOfList cfg.m uCur, χCur e = none) ∧
        G.ExtendsTo cfg.Δ χ₀ χCur (U₀ \ edgeFinsetOfList cfg.m uCur)⌝ *
      $ ((k * iterC + 20 : ℕ) : ℤ) *
      bipBase h cfg G χCur *
      Assn.list uPtr (uCur ++ List.replicate (cap - uCur.length) 0) *
      Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)
  let QLoop : Outcome → Regs → Assn := fun o ρ =>
    ⌜o = .normal⌝ *
    ⨆ (χ' : Fin cfg.m → Option ℕ),
      ⌜G.ExtendsTo cfg.Δ χ₀ χ' U₀⌝ *
      ($ 10 *
      bipBase h cfg G χ' *
      Assn.free uPtr cap *
      Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ))
  -- Step 1: prove the `while 0 < uLen` loop via `TriP.loop_nat`
  have hloop : TriP w p (Inv k₀)
      (.loop (.bin .lt (.const 0) (.reg 2))
        (.seq (.call 4 fL32 [.reg 0, .reg 1, .reg 2, .reg 3])
              (.call 2 fCompactU [.reg 0, .reg 1, .reg 2])))
      QLoop (k₀ * δ) := by
    refine TriP.loop_nat Inv (fun k ρ => ?_) k₀
    refine ⟨if k = 0 then 0 else if 0 < ρ 2 then 1 else 0, ?_, ?_, ?_⟩
    · -- `EvalsTo w ρ (Inv k ρ) (0 < reg 2) v`
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte]
        intro st h0 c0 hρ hH hin
        have hH' := hH
        obtain ⟨h1, _, _, _, _, _, _, hInv, _⟩ := hH
        obtain ⟨uCur, χCur, rVal, hx⟩ := by simpa only [Inv, Assn.iSup_apply] using hInv
        obtain ⟨⟨hρeq, hk_eq, _⟩, _⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx)
        have hu0 : uCur.length = 0 := by
          by_contra hpos
          exact absurd hk_eq (Nat.ne_of_gt (matchingIters_pos hΔ1 (Nat.pos_of_ne_zero hpos)))
        have hρ2 : ρ 2 = 0 := by
          have := congrArg (· 2) hρeq; simpa [argRegs, hu0] using this
        have hev := (EvalsTo.lt (H := Inv 0 ρ) (EvalsTo.const (show 0 < 2 ^ w by omega))
          (EvalsTo.reg 2) hw1) st h0 c0 hρ hH' hin
        simpa [hρ2] using hev
      · simp only [hk0, ↓reduceIte]
        exact EvalsTo.lt (EvalsTo.const (by omega)) (EvalsTo.reg 2) hw1
    · -- Exit: `v = 0`
      intro hv0 hp0 c0 hx
      rw [Assn.credits_mul_apply] at hx
      obtain ⟨uCur, χCur, rVal, hx⟩ := by simpa only [Inv, Assn.iSup_apply] using hx
      obtain ⟨hfact, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx)
      obtain ⟨hρeq, hk_eq, hule, hdiv, hnd, hlt, hsub, huncol, hext⟩ := hfact
      have hu0 : uCur.length = 0 := by
        by_cases hk0 : k = 0
        · by_contra hpos
          exact absurd hk_eq (by rw [hk0]; exact Nat.ne_of_gt (matchingIters_pos hΔ1 (Nat.pos_of_ne_zero hpos)))
        · simp only [hk0, ↓reduceIte] at hv0
          have hρ2 : ρ 2 = 0 := by split_ifs at hv0; omega
          have := congrArg (· 2) hρeq; simp [argRegs] at this; omega
      have hnil : uCur = [] := List.eq_nil_of_length_eq_zero hu0
      subst hnil
      rw [edgeFinsetOfList_nil, Finset.sdiff_empty] at hext
      have hfree : Assn.list uPtr ([] ++ List.replicate (cap - 0) 0) = Assn.free uPtr cap := rfl
      have hle : $ ((k * iterC + 20 : ℕ) : ℤ) * bipBase h cfg G χCur *
            Assn.list uPtr ([] ++ List.replicate (cap - ([] : List ℕ).length) 0) *
            Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) ≤
          $ ((Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 2)).size + 1 : ℕ) *
            (QLoop .normal ρ * Assn.gc) := by
        rw [show ([] : List ℕ).length = 0 from rfl, hfree]
        simp only [QLoop, Expr.size, Assn.mul_iSup, Assn.iSup_mul]
        refine Assn.le_iSup_of χCur ?_
        sep_entail
      have hpay := hle hp0 _ (by simpa only [mul_assoc] using hmem)
      rw [Assn.credits_mul_apply] at hpay
      convert hpay using 1; push_cast; ring
    · -- Body: `v ≠ 0` gives `k ≠ 0` and `0 < ρ 2`
      intro hvnz
      have hk_ne : k ≠ 0 := by intro hk0; simp [hk0] at hvnz
      have hρ2_pos : 0 < ρ 2 := by simp only [hk_ne, ↓reduceIte] at hvnz; split_ifs at hvnz <;> omega
      refine ⟨hk_ne, ?_⟩
      -- Unpack `uCur, χCur, rVal` from `Inv k ρ`
      refine TriP.mono_pre
        (P := fun ρ' => ⨆ (uCur : List ℕ) (χCur : Fin cfg.m → Option ℕ) (rVal : ℕ),
          ⌜ρ = argRegs [h, uPtr, uCur.length, scrPtr, rVal] ∧
            matchingIters cfg.Δ uCur.length = k ∧ uCur.length ≤ cap ∧ uCur.length ≤ cfg.m / cfg.Δ ∧
            uCur.Nodup ∧ (∀ e ∈ uCur, e < cfg.m) ∧ edgeFinsetOfList cfg.m uCur ⊆ U₀ ∧
            (∀ e ∈ edgeFinsetOfList cfg.m uCur, χCur e = none) ∧
            G.ExtendsTo cfg.Δ χ₀ χCur (U₀ \ edgeFinsetOfList cfg.m uCur)⌝ *
          (⌜ρ' = ρ⌝ *
            $ (((k * iterC + 20 : ℕ) : ℤ) - 4 - (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ : ℤ)) *
            (((lemma32Spec l32Cfg w).withCost fun x _ =>
                lemma32Cost l32Cfg d' x.cfg.n x.cfg.m x.cfg.Δ).pre
                ⟨cfg, G, χCur, uCur⟩ [h, uPtr, uCur.length, scrPtr] *
              Assn.free (uPtr + uCur.length) (cap - uCur.length))))
        ?_ fun ρ' => ?_
      swap
      · simp only [Inv, Expr.size, Spec.withCost, lemma32Spec]
        intro h0 c0 hx
        obtain ⟨rfl, hx⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx)
        rw [Assn.credits_mul_apply] at hx
        obtain ⟨uCur, χCur, rVal, hx⟩ := by simpa only [Assn.iSup_apply] using hx
        obtain ⟨hfact, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx)
        have ⟨hρeq, hk_eq, hule, hdiv, hnd, hlt, hsub, huncol, hext⟩ := hfact
        have hu_pos : 0 < uCur.length := by
          have := congrArg (· 2) hρeq; simp [argRegs] at this; omega
        refine (Assn.iSup_apply _ _ _).mpr ⟨uCur, (Assn.iSup_apply _ _ _).mpr ⟨χCur,
          (Assn.iSup_apply _ _ _).mpr ⟨rVal, Assn.pure_mul_apply.mpr ⟨hfact, ?_⟩⟩⟩⟩
        have hstep_ent :
            $ ((k * iterC + 20 : ℕ) : ℤ) * bipBase h cfg G χCur *
              Assn.list uPtr (uCur ++ List.replicate (cap - uCur.length) 0) *
              Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) ≤
            $ 4 * (⌜ρ' = ρ'⌝ *
              $ (((k * iterC + 20 : ℕ) : ℤ) - 4 - (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ : ℤ)) *
              ((⨆ (h_1 : ℕ) (uPtr_1 : ℕ) (scrPtr_1 : ℕ),
                  ⌜[h, uPtr, uCur.length, scrPtr] = [h_1, uPtr_1, uCur.length, scrPtr_1] ∧
                    G.toSimpleGraph.IsBipartite ∧ 2 ≤ cfg.Δ ∧ cfg.Δ ≤ cfg.m ∧
                    uCur.Nodup ∧ 0 < uCur.length ∧ (∀ e ∈ uCur, e < cfg.m) ∧
                    G.IsMatching (edgeFinsetOfList cfg.m uCur) ∧
                    (∀ e ∈ edgeFinsetOfList cfg.m uCur, χCur e = none) ∧
                    l32Cfg.wordBound cfg.n cfg.m cfg.Δ < 2 ^ w⌝ *
                  bipBase h_1 cfg G χCur * Assn.list uPtr_1 uCur *
                  Assn.free scrPtr_1 (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)) *
                $ (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ) *
                Assn.free (uPtr + uCur.length) (cap - uCur.length))) := by
          rw [list_split_pad]
          simp only [Assn.mul_iSup, Assn.iSup_mul]
          refine Assn.le_iSup_of h (Assn.le_iSup_of uPtr (Assn.le_iSup_of scrPtr ?_))
          sep_entail
          exact hmatch₀.subset hsub
        have h1 := hstep_ent h0 _ (by simpa only [mul_assoc] using hmem)
        rw [Assn.credits_mul_apply] at h1
        convert h1 using 1; ring
      refine TriP.exists_pre fun uCur => TriP.exists_pre fun χCur => TriP.exists_pre fun rVal => ?_
      refine TriP.pure_pre fun ⟨hρeq, hk_eq, hule, hdiv, hnd, hlt, hsub, huncol, hext⟩ => ?_
      have hu_pos : 0 < uCur.length := by
        have := congrArg (· 2) hρeq; simp [argRegs] at this; omega
      -- Call `fL32`, then call `fCompactU`
      refine (triP_seq_call hL32d (r := 4) (args := [.reg 0, .reg 1, .reg 2, .reg 3])
        (x := ⟨cfg, G, χCur, uCur⟩) (vs := [h, uPtr, uCur.length, scrPtr])
        (ρ := ρ)
        (c := ((k * iterC + 20 : ℕ) : ℤ) - 4 - (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ : ℤ))
        (F := Assn.free (uPtr + uCur.length) (cap - uCur.length))
        (δ₂ := 0) (evalsArgs_regs4
          (by rw [hρeq]; simp [argRegs]) (by rw [hρeq]; simp [argRegs])
          (by rw [hρeq]; simp [argRegs]) (by rw [hρeq]; simp [argRegs]))
        fun v1 => ?_).mono_bound (by rw [add_zero])
      set ρ₁ := Function.update ρ 4 v1
      have hρ₁_eq : ρ₁ = argRegs [h, uPtr, uCur.length, scrPtr, v1] := by
        funext i; simp only [ρ₁]; rw [hρeq]
        by_cases hi : i = 4
        · subst hi; simp [argRegs]
        · rw [Function.update_of_ne hi]
          have : i ≠ 4 := hi
          rcases i with _ | _ | _ | _ | _ | i <;> simp [argRegs] at this ⊢
      -- Unpack `χ', C` from `lemma32Spec.post` and call `fCompactU`
      refine TriP.mono_pre
        (P := fun ρ' => ⨆ (χ' : Fin cfg.m → Option ℕ) (C : Finset (Fin cfg.m)),
          ⌜v1 = 0 ∧ G.ExtendsTo cfg.Δ χCur χ' C ∧ C ⊆ edgeFinsetOfList cfg.m uCur ∧
            (edgeFinsetOfList cfg.m uCur).card ≤ 20 * cfg.Δ * C.card ∧ 1 ≤ C.card⌝ *
          (⌜ρ' = ρ₁⌝ *
            $ (((k * iterC + 20 : ℕ) : ℤ) - 4 - (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ : ℤ) -
                (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + 2 : ℕ) -
                (bipCompactUCost uCur.length : ℤ)) *
            (((bipCompactUSpec w).withCost fun x _ => bipCompactUCost x.2.2.2.length).pre
                ⟨cfg, G, χ', uCur⟩ [h, uPtr, uCur.length] *
              (Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) *
                Assn.free (uPtr + uCur.length) (cap - uCur.length)))))
        ?_ fun ρ' => ?_
      swap
      · simp only [Spec.withCost, lemma32Spec, bipCompactUSpec]
        intro h0 c0 hx
        obtain ⟨rfl, hx1⟩ := Assn.pure_credits_apply.mp hx
        have hx' : (⨆ (h_1 : ℕ) (uPtr_1 : ℕ) (scrPtr_1 : ℕ) (χ' : Fin cfg.m → Option ℕ)
            (C : Finset (Fin cfg.m)),
            ⌜[h, uPtr, uCur.length, scrPtr] = [h_1, uPtr_1, uCur.length, scrPtr_1] ∧
              v1 = 0 ∧ G.ExtendsTo cfg.Δ χCur χ' C ∧ C ⊆ edgeFinsetOfList cfg.m uCur ∧
              (edgeFinsetOfList cfg.m uCur).card ≤ 20 * cfg.Δ * C.card ∧ 1 ≤ C.card⌝ *
            bipBase h_1 cfg G χ' * Assn.list uPtr_1 uCur *
            Assn.free scrPtr_1 (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) *
            Assn.free (uPtr + uCur.length) (cap - uCur.length)) h0
            (c0 - (((k * iterC + 20 : ℕ) : ℤ) - 4 - (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ : ℤ) -
              ((argsSize [.reg 0, .reg 1, .reg 2, .reg 3] : ℤ) + 2))) := by
          simpa only [Assn.iSup_mul] using hx1
        obtain ⟨h_1, uPtr_1, scrPtr_1, χ', C, hx''⟩ := by
          simpa only [Assn.iSup_apply] using hx'
        obtain ⟨⟨heqs, hv1, hext1, hCsub, hCcard, hC1⟩, hmem⟩ :=
          Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
        simp only [List.cons.injEq, and_true] at heqs
        obtain ⟨rfl, rfl, _, rfl⟩ := heqs
        refine (Assn.iSup_apply _ _ _).mpr ⟨χ', (Assn.iSup_apply _ _ _).mpr ⟨C,
          Assn.pure_mul_apply.mpr ⟨⟨hv1, hext1, hCsub, by rw [Nat.mul_assoc]; exact hCcard, hC1⟩, ?_⟩⟩⟩
        have hle :
            bipBase h cfg G χ' * Assn.list uPtr uCur *
              Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) *
              Assn.free (uPtr + uCur.length) (cap - uCur.length) ≤
            $ ((((k * iterC + 20 : ℕ) : ℤ) - 4 - (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ : ℤ) -
                (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + 2 : ℕ)) * (-1)) *
            (⌜ρ₁ = ρ₁⌝ *
              $ (((k * iterC + 20 : ℕ) : ℤ) - 4 - (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ : ℤ) -
                  (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + 2 : ℕ) -
                  (bipCompactUCost uCur.length : ℤ)) *
              ((⨆ (h_1 : ℕ) (uPtr_1 : ℕ),
                  ⌜[h, uPtr, uCur.length] = [h_1, uPtr_1, uCur.length] ∧
                    (∀ e ∈ uCur, e < cfg.m) ∧ uCur.length + 1 < 2 ^ w⌝ *
                  bipBase h_1 cfg G χ' * Assn.list uPtr_1 uCur) *
                $ (bipCompactUCost uCur.length) *
                (Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) *
                  Assn.free (uPtr + uCur.length) (cap - uCur.length)))) := by
          simp only [Assn.mul_iSup, Assn.iSup_mul]
          refine Assn.le_iSup_of h (Assn.le_iSup_of uPtr ?_)
          sep_entail
        have hres := hle h0 _ (by simpa only [mul_assoc] using hmem)
        rw [Assn.credits_mul_apply] at hres
        convert hres using 1; push_cast; ring
      refine TriP.exists_pre fun χ' => TriP.exists_pre fun C => ?_
      refine TriP.pure_pre fun ⟨_, hext1, hCsub, hCcard, hC1⟩ => ?_
      refine (TriP.of_tri (Tri.call hComp (r := 2) (args := [.reg 0, .reg 1, .reg 2])
        (x := ⟨cfg, G, χ', uCur⟩) (vs := [h, uPtr, uCur.length]) (ρ := ρ₁)
        (c := ((k * iterC + 20 : ℕ) : ℤ) - 4 - (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ : ℤ) -
          (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + 2 : ℕ) -
          (bipCompactUCost uCur.length : ℤ))
        (F := Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) *
          Assn.free (uPtr + uCur.length) (cap - uCur.length))
        (evalsArgs_regs3
          (by rw [hρ₁_eq]; simp [argRegs]) (by rw [hρ₁_eq]; simp [argRegs])
          (by rw [hρ₁_eq]; simp [argRegs])))).conseq (fun _ => Assn.le_mul_gc _) (fun o ρ' => ?_) le_rfl
      -- Postcondition of `fCompactU` implies `Inv k' ρ' * Assn.gc` with `k' < k`
      cases o with
      | returned u => exact callPost_returned_le
      | normal =>
        simp only [outcomePost, Spec.withCost, bipCompactUSpec]
        intro h0 c0 hx
        obtain ⟨uNextLen, hx⟩ := (Assn.iSup_apply _ _ _).mp hx
        obtain ⟨⟨_, hρ'⟩, hx⟩ := Assn.pure_credits_apply.mp hx
        set uNext := filterUncolList χ' uCur
        have hstep := extendsTo_loop_step hmatch₀.1 hsub hCsub hext hext1
        have hUNext_eq : edgeFinsetOfList cfg.m uNext =
            (edgeFinsetOfList cfg.m uCur).filter fun e => χ' e = none :=
          edgeFinsetOfList_filterUncol χ' uCur
        have hnd' : uNext.Nodup := filterUncolList_nodup χ' hnd
        have hlt' : ∀ e ∈ uNext, e < cfg.m := filterUncolList_lt χ' hlt
        have hlen_le : uNext.length ≤ uCur.length := filterUncolList_length_le χ' uCur
        have hcard_cur : (edgeFinsetOfList cfg.m uCur).card = uCur.length :=
          card_edgeFinsetOfList_of_nodup hnd hlt
        have hcard_next : (edgeFinsetOfList cfg.m uNext).card = uNext.length :=
          card_edgeFinsetOfList_of_nodup hnd' hlt'
        have hk'_lt : matchingIters cfg.Δ uNext.length < k := by
          rw [← hk_eq]
          refine matchingIters_step_lt (c := C.card) hΔ1 hu_pos ?_ ?_
          · rw [← hcard_cur, ← hcard_next, hUNext_eq]; exact hstep.2.2
          · rw [← hcard_cur]; exact hCcard
        have huncol' : ∀ e ∈ edgeFinsetOfList cfg.m uNext, χ' e = none := by
          intro e he; rw [hUNext_eq] at he; exact (Finset.mem_filter.mp he).2
        have hcomp_c : bipCompactUCost uCur.length ≤ 95 * (cfg.m / cfg.Δ) + 45 := by
          unfold bipCompactUCost; omega
        have hk_ge1 : 1 ≤ k := by omega
        have hk'_le : matchingIters cfg.Δ uNext.length ≤ k - 1 := by omega
        have hmul_le : matchingIters cfg.Δ uNext.length * iterC + iterC ≤ k * iterC := by
          have : (matchingIters cfg.Δ uNext.length + 1) * iterC ≤ k * iterC :=
            Nat.mul_le_mul_right iterC (by omega)
          simpa [Nat.add_mul, one_mul] using this
        have hiterC_def : iterC = lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ + 95 * (cfg.m / cfg.Δ) + 80 := rfl
        -- Unpack `bipCompactUSpec.post`
        have hx' : (⨆ (h_1 : ℕ) (uPtr_1 : ℕ),
            ⌜[h, uPtr, uCur.length] = [h_1, uPtr_1, uCur.length] ∧ uNextLen = uNext.length⌝ *
            bipBase h_1 cfg G χ' *
            Assn.list uPtr_1 (uNext ++ List.replicate (uCur.length - uNext.length) 0) *
            (Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) *
              Assn.free (uPtr + uCur.length) (cap - uCur.length))) h0
            (c0 - ((((k * iterC + 20 : ℕ) : ℤ) - 4 - (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ : ℤ) -
              (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + 2 : ℕ) -
              (bipCompactUCost uCur.length : ℤ)) -
              ((argsSize [.reg 0, .reg 1, .reg 2] : ℤ) + 1))) := by
          simpa only [Assn.iSup_mul] using hx
        obtain ⟨h_1, uPtr_1, hx''⟩ := by simpa only [Assn.iSup_apply] using hx'
        obtain ⟨⟨heqs, huNextLen⟩, hmem⟩ := Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hx'')
        simp only [List.cons.injEq, and_true] at heqs
        obtain ⟨rfl, rfl, _⟩ := heqs
        have hρ'_regs : ρ' = argRegs [h, uPtr, uNext.length, scrPtr, v1] := by
          rw [hρ', huNextLen, hρ₁_eq]
          funext i
          by_cases hi : i = 2
          · subst hi; simp [argRegs]
          · rw [Function.update_of_ne hi]
            rcases i with _ | _ | _ | _ | _ | i <;> simp [argRegs] at hi ⊢
        have hrejoin := list_rejoin_pad (uPtr := uPtr) hlen_le hule
        have hrearrangement :
            Assn.list uPtr (uNext ++ List.replicate (uCur.length - uNext.length) 0) *
              (Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) *
                Assn.free (uPtr + uCur.length) (cap - uCur.length)) =
            Assn.list uPtr (uNext ++ List.replicate (cap - uNext.length) 0) *
              Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) := by
          rw [← hrejoin]; ac_rfl
        have hle :
            bipBase h cfg G χ' *
              Assn.list uPtr (uNext ++ List.replicate (uCur.length - uNext.length) 0) *
              (Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ) *
                Assn.free (uPtr + uCur.length) (cap - uCur.length)) ≤
            $ (-((((k * iterC + 20 : ℕ) : ℤ) - 4 - (lemma32Cost l32Cfg d' cfg.n cfg.m cfg.Δ : ℤ) -
                  (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + 2 : ℕ) -
                  (bipCompactUCost uCur.length : ℤ)) -
                (argsSize [.reg 0, .reg 1, .reg 2] + 1 : ℕ))) *
              ((⨆ m, ⌜m < k⌝ * Inv m ρ') * Assn.gc) := by
          rw [mul_assoc (bipBase h cfg G χ'), hrearrangement]
          simp only [Inv, argsSize, Expr.size, Assn.mul_iSup, Assn.iSup_mul]
          refine Assn.le_iSup_of (matchingIters cfg.Δ uNext.length)
            (Assn.le_iSup_of uNext (Assn.le_iSup_of χ' (Assn.le_iSup_of v1 ?_)))
          sep_entail
          · exact hUNext_eq ▸ hstep.1
          · exact hUNext_eq ▸ hstep.2.1
        have hfin := hle h0 _ (by simpa only [mul_assoc] using hmem)
        rw [Assn.credits_mul_apply] at hfin
        convert hfin using 1; push_cast; ring
  -- Step 2: sequence `hloop` with `return 0`
  have hret0 : TriP w p
      (fun _ => ⨆ (χ' : Fin cfg.m → Option ℕ),
        ⌜G.ExtendsTo cfg.Δ χ₀ χ' U₀⌝ * ($ 10 * bipBase h cfg G χ' *
          Assn.free uPtr cap * Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)))
      (.ret (.const 0))
      (fun o _ => ((bipExtendMatchingSpec l32Cfg w).withCost fun x _ =>
        bipExtMatchCost l32Cfg d' x.cfg.n x.cfg.m x.cfg.Δ x.uList.length).post
        ⟨cfg, G, χ₀, u₀, cap⟩ [h, uPtr, u₀.length, scrPtr] o.value)
      0 := by
    refine TriP.exists_pre fun χ' => TriP.pure_pre fun hext => TriP.of_regs fun ρ _ => ?_
    refine (triP_ret_const (v := 0) (c := 10)
      (H := bipBase h cfg G χ' * Assn.free uPtr cap *
        Assn.free scrPtr (l32Cfg.scratchSize cfg.n cfg.m cfg.Δ)) (by omega) ?_).mono_pre
      fun ρ' => by sep_entail
    simp only [Spec.withCost, bipExtendMatchingSpec, Outcome.value]
    sep_exists h, uPtr, scrPtr, χ'
  have hseq := TriP.seq_normal hloop hret0
  refine (hseq.mono_bound (by rw [add_zero])).conseq (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _) le_rfl
  have harg0 : argRegs [h, uPtr, u₀.length, scrPtr] = argRegs [h, uPtr, u₀.length, scrPtr, 0] :=
    (argRegs_snoc_zero [h, uPtr, u₀.length, scrPtr]).symm
  have hext0 : G.ExtendsTo cfg.Δ χ₀ χ₀ (U₀ \ U₀) := by
    rw [Finset.sdiff_self]
    exact ⟨hpart₀, fun _ he => absurd he (Finset.notMem_empty _), fun _ _ h => h⟩
  have hcost0 : bipExtMatchCost l32Cfg d' cfg.n cfg.m cfg.Δ u₀.length = k₀ * iterC + 30 := rfl
  simp only [Inv, Assn.mul_iSup, Assn.iSup_mul]
  refine Assn.le_iSup_of u₀ (Assn.le_iSup_of χ₀ (Assn.le_iSup_of 0 ?_))
  sep_entail

end Sec3Top

end Vizing
