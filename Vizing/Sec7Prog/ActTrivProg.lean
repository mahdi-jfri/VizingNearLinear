module

public import Vizing.Sec7Prog.UpdatePathProg

/-!
# Step 1 (`activateTrivialFansProg`) of `Reduce-U-Edges` (`Vizing/Sec7Prog/ActTrivProg.lean`)

Implements and verifies Step 1 of `Reduce-U-Edges` (Section 7.2):

* `reduceInv_congr_pref`, `roundInv_congr_pref`, `reduceDelta_congr_pref`, `liveIds_to_fans`:
  pure congruence and fan-ID-list helpers.
* `activateTrivialFanStepProg` (`OMeets`, `5500 * degBound + 9500`): tests whether fan `fid` is
  trivial (`colEdgeOfColor(cH, u, cLast) == 0`) and activates + deletes it if so.
* `activateTrivialFansProg` (`OMeets`, `(5500 * degBound + 9600) * ℱ.card + 200`): Step 1 of
  `Reduce-U-Edges`, establishing `ReduceInv`, `Invariant7_6`, `st₁.L = 0`, and `ReduceDelta`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing Vizing.DS9 Vizing.FanProg
open scoped WordRAM.Sep

/-! ### Pure `pref`-congruence lemmas and `fanPoolCopyIds` extraction -/

theorem reduceInv_congr_pref {G : EdgeGraph ℕ ℕ} {κ α : ℕ} {st : ReduceState ℕ ℕ}
    {pref' : VizingFan ℕ ℕ → List ℕ}
    (hinv : ReduceInv G κ α st) (heq : ∀ F ∈ st.ℱ, pref' F = st.pref F) :
    ReduceInv G κ α { st with pref := pref' } := by
  refine ⟨hinv.isPartial,
    ⟨fun F hF => by simp only [heq F hF]; exact hinv.inv75.pref_is_prefix F hF,
     fun F₁ h1 F₂ h2 hne => by simp only [heq F₁ h1, heq F₂ h2]; exact hinv.inv75.pref_edge_disjoint F₁ h1 F₂ h2 hne,
     by simp only; rw [hinv.inv75.S_eq_union]; exact Finset.biUnion_congr rfl fun F hF => by rw [heq F hF],
     hinv.inv75.isSeparable, hinv.inv75.card_eq, hinv.inv75.uAvoiding, hinv.inv75.vertexDisjoint⟩,
    hinv.matchesUEdges, hinv.nonTrivial,
    fun F₁ h1 F₂ h2 hne => by simp only [heq F₁ h1]; exact hinv.centers_disjoint_prefs F₁ h1 F₂ h2 hne,
    fun F hF => by simp only [heq F hF]; exact hinv.pref_le_L F hF⟩

theorem roundInv_congr_pref {st : ReduceState ℕ ℕ} {pref' : VizingFan ℕ ℕ → List ℕ}
    {rest : List (VizingFan ℕ ℕ)}
    (hrnd : RoundInv st rest) (heq : ∀ F ∈ st.ℱ, pref' F = st.pref F) :
    RoundInv { st with pref := pref' } rest :=
  ⟨hrnd.1,
   fun F hF hm => by simp only [heq F hF]; exact hrnd.2.1 F hF hm,
   fun F hF hm => by simp only [heq F hF]; exact hrnd.2.2 F hF hm⟩

theorem reduceDelta_congr_pref {G : EdgeGraph ℕ ℕ} {α : ℕ} {st st' : ReduceState ℕ ℕ}
    {pref' : VizingFan ℕ ℕ → List ℕ}
    (hd : ReduceDelta G α st st') :
    ReduceDelta G α st { st' with pref := pref' } :=
  ⟨hd.uEdges_sub, hd.uncolored_le, hd.potential_le, hd.colorCount_le,
   hd.alpha_plus_fans_le, hd.uncolored_sub_le_fans_sub⟩

/-- Convert a nodup list `ls` of all live fan IDs (`ls.toFinset = liveFanIds m fanMap`) into
the corresponding nodup list `fansL` of fans covering `ℱ`. -/
theorem liveIds_to_fans {m : ℕ} {ℱ : Finset (VizingFan ℕ ℕ)}
    {fanMap : ℕ → Option (VizingFan ℕ ℕ)} {ls : List ℕ}
    (hmem : ∀ fid F, fanMap fid = some F → F ∈ ℱ ∧ fid < m)
    (hsurj : ∀ F ∈ ℱ, ∃ fid < m, fanMap fid = some F)
    (hinj : ∀ fid₁ fid₂ F, fanMap fid₁ = some F → fanMap fid₂ = some F → fid₁ = fid₂)
    (hnd : ls.Nodup) (hfin : ls.toFinset = liveFanIds m fanMap) :
    let getFan : ℕ → VizingFan ℕ ℕ := fun fid => (fanMap fid).getD ⟨0, 0, []⟩
    let fansL := ls.map getFan
    fansL.length = ls.length ∧
    fansL.Nodup ∧
    fansL.toFinset = ℱ ∧
    (∀ (i : ℕ) (hi : i < ls.length),
      ls[i] < m ∧ fanMap ls[i] = some (fansL[i]'(by simp [fansL]; exact hi)) ∧
      fansL[i]'(by simp [fansL]; exact hi) ∈ ℱ) := by
  intro getFan fansL
  have hid_spec : ∀ fid ∈ ls, fid < m ∧ ∃ F, fanMap fid = some F ∧ F ∈ ℱ := by
    intro fid hfid
    have hm : fid ∈ liveFanIds m fanMap := hfin ▸ List.mem_toFinset.mpr hfid
    simp only [liveFanIds, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hlt, hsome⟩ := hm
    obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨hlt, F, hF, (hmem fid F hF).1⟩
  have hget_some : ∀ fid ∈ ls, fanMap fid = some (getFan fid) := by
    intro fid hfid
    obtain ⟨_, F, hF, _⟩ := hid_spec fid hfid
    simp only [getFan, hF, Option.getD_some]
  refine ⟨by simp [fansL], ?_, ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on hnd]
    intro a ha b hb heq
    have ha' := hget_some a ha
    have hb' := hget_some b hb
    rw [heq] at ha'
    exact hinj a b _ ha' hb'
  · ext F
    simp only [fansL, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨fid, hfid, rfl⟩
      obtain ⟨_, F', hF', hF'm⟩ := hid_spec fid hfid
      have h1 := hget_some fid hfid; rw [hF'] at h1
      exact (Option.some.inj h1) ▸ hF'm
    · intro hF
      obtain ⟨fid, hlt, hmap⟩ := hsurj F hF
      have hfid : fid ∈ ls := List.mem_toFinset.mp (hfin.symm ▸ by
        simp [liveFanIds, hlt, hmap])
      exact ⟨fid, hfid, by simp [getFan, hmap]⟩
  · intro i hi
    have hm := List.getElem_mem hi
    obtain ⟨hlt, F, hF, hFm⟩ := hid_spec _ hm
    have hgf : fansL[i]'(by simp [fansL]; exact hi) = F := by
      simp [fansL, getFan, hF]
    rw [hgf]
    exact ⟨hlt, hF, hFm⟩

/-! ### `activateTrivialFanStepProg`: test and activate one fan if trivial -/

/-- Test whether fan `fid` is trivial (`colEdgeOfColor(cH, u, cLast) == 0`); if so, activate it
via `activateFanAndDelDamProg` and delete it from `FanPool`. -/
wram_def activateTrivialFanStepProg (fReadField fEdgeOfColor fActDam fFanDel : ℕ)
    (cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf) {
  u := fReadField(fpH, fid, 1)
  cLast := fReadField(fpH, fid, 7)
  r := fEdgeOfColor(cH, u, cLast)
  if r == 0 {
    d1 := fActDam(cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf)
    d2 := fFanDel(fpH, fid)
    return 1
  } else {
    return 0
  }
}

structure ActTrivStepCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  st : ReduceState ℕ ℕ
  idMap : ℕ → Option (UComponent ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  fb : ℕ
  lb : ℕ
  fid : ℕ
  F : VizingFan ℕ ℕ
  cap : ℕ

structure ActTrivStepPre (x : ActTrivStepCtx) : Prop where
  m_eq : x.fpCfg.m = x.cCfg.m
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inp : ReduceInput x.G x.cCfg.κ x.st.χ x.α x.st.U x.st.ℱ
  pref_empty : x.st.pref x.F = []
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  F_mem : x.F ∈ x.st.ℱ

def actTrivStepSpec (w : ℕ) : OSpec DictState ActTrivStepCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧ ActTrivStepPre x⌝ *
      coloringDS w cH x.cCfg x.G x.st.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.st.χ x.st.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.st.ℱ x.fanMap x.st.pref x.st.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      let isTriv := x.F.IsTrivial x.G x.cCfg.κ x.st.χ
      let st' := if isTriv then (activateTrivialFan x.G x.cCfg.κ x.st x.F).1 else x.st
      let fanMap' := if isTriv then Function.update x.fanMap x.fid none else x.fanMap
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧
        r = (if isTriv then 1 else 0)⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G st'.ℱ fanMap' st'.pref st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2

theorem activateTrivialFanStepProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fEdgeOfColor fActDam fFanDel : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (activateTrivialFanStepProg fReadField fEdgeOfColor fActDam fFanDel))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hActDam : OMeets (rdictOracle w dp isPriv) w p fActDam
      ((activateFanDamSpec w).withCost fun x _ =>
        5200 * (x.G.vizing x.cCfg.κ x.χ x.F).2 + 160 * x.F.leaves.length + 3550))
    (hFanDel : OMeets (rdictOracle w dp isPriv) w p fFanDel
      (((fanPoolDeleteSpec w).withCost fun x _ =>
        125 * x.2.2.2.2.2.2.2.2.leaves.length + 450).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((actTrivStepSpec w).withCost fun x _ => 5500 * x.degBound + 9500) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hF_valid := (hPre.inp.uAvoiding x.F hPre.F_mem).1
  have ⟨hdegF, hlenF⟩ := fan_deg_le_of_valid hF_valid hPre.ends_lt hPre.deg_le
  have hu_lt : x.F.center < x.cCfg.n := by
    have h0 := hF_valid.leaf_edges_mem (x.F.leaves[0]'(List.length_pos_iff.mpr hF_valid.nonempty)) (List.getElem_mem _)
    exact hPre.ends_lt _ h0.1 _ (h0.2 ▸ Sym2.mem_mk_left _ _)
  have hcLast_b : 1 ≤ x.F.lastColor ∧ x.F.lastColor ≤ x.cCfg.κ := by
    have hk_pos : 0 < x.F.leaves.length := List.length_pos_iff.mpr hF_valid.nonempty
    rw [x.F.lastColor_eq_getElem hF_valid.nonempty]
    exact (EdgeGraph.mem_miss.mp (hF_valid.leaf_color_miss _ (List.getElem_mem (by omega)))).1
  have hfid_lt := hPre.fid_lt; have hfid_some := hPre.fid_some
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hr1
  have hu_eq : u = x.F.center := (hr1 x.F hfid_some).2.1 rfl
  subst hu_eq
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hr7
  have hc_eq : cLast = x.F.lastColor := (hr7 x.F hfid_some).2.2.2.2.2.2.1 rfl
  subst hc_eq
  sep_step from (x.cCfg, x.G, x.st.χ) with hr0 _
  sep_step
  · -- Trivial (`r == 0`)
    have htriv : x.F.IsTrivial x.G x.cCfg.κ x.st.χ := hr0.mp (by wr_omega)
    have hv_steps : (x.G.vizing x.cCfg.κ x.st.χ x.F).2 = x.F.leaves.length + 1 := by
      simp [EdgeGraph.vizing, htriv]
    obtain ⟨eF, heF_prim, hFeF⟩ := hPre.inp.matchesUEdges.1 x.F hPre.F_mem
    have heF_U : UComponent.edge eF ∈ x.st.U := (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1
    let actCtx : ActivateFanDamCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.st.χ, x.st.U, x.idMap, x.st.ℱ, x.fanMap, x.st.pref, x.st.S,
       x.fb, x.lb, x.fid, x.F, eF, x.cap⟩
    have hactPre : ActivateFanDamPre actCtx :=
      ⟨hPre.m_eq, hPre.inp.isSeparable, hPre.fid_lt, hPre.fid_some, hF_valid, hFeF, heF_U,
       le_trans hlenF hPre.cap_ge⟩
    sep_step from actCtx
    dsimp only [actCtx] at *
    have hpref_e := hPre.pref_empty
    sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb, x.F)
    have hact_eq : (activateTrivialFan x.G x.cCfg.κ x.st x.F).1 =
        ⟨(x.G.vizing x.cCfg.κ x.st.χ x.F).1,
         match EdgeGraph.findComponent (eraseFanUEdge x.st.U x.F)
           (x.G.vizingDamagedQuery x.cCfg.κ x.st.χ x.F).1
           (x.G.vizingDamagedQuery x.cCfg.κ x.st.χ x.F).2 with
         | some g => (eraseFanUEdge x.st.U x.F).erase g
         | none => eraseFanUEdge x.st.U x.F,
         x.st.ℱ.erase x.F, x.st.L, x.st.pref, x.st.S,
         Function.update x.st.removedAt x.F (some x.st.L)⟩ := by
      dsimp only [activateTrivialFan]
      congr 1
      cases EdgeGraph.findComponent (eraseFanUEdge x.st.U x.F)
        (x.G.vizingDamagedQuery x.cCfg.κ x.st.χ x.F).1
        (x.G.vizingDamagedQuery x.cCfg.κ x.st.χ x.F).2 <;> rfl
    simp only [htriv, ↓reduceIte, hact_eq]
    sep_step
  · -- Non-trivial (`r ≠ 0`)
    have hr_ne : r ≠ 0 := by wr_omega
    have hnt : ¬ x.F.IsTrivial x.G x.cCfg.κ x.st.χ := fun h => hr_ne (hr0.mpr h)
    simp only [hnt, ↓reduceIte]
    sep_step

/-! ### `activateTrivialFansProg`: Step 1 of `Reduce-U-Edges` -/

/-- Step 1 of `Reduce-U-Edges`: snapshot all live fan IDs into `snapBuf`, activate and delete
all trivial fans via `activateTrivialFanStepProg`, zero `snapBuf`, and return `λ_α = |ℱ|`. -/
wram_def activateTrivialFansProg (fCopyIds fActTrivStep fZeroBuf1 : ℕ)
    (cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf) {
  cnt := fCopyIds(fpH, snapBuf)
  for t in 0 .. cnt {
    fid := mem[snapBuf + t]
    d := fActTrivStep(cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf)
  }
  d2 := fZeroBuf1(snapBuf, cnt)
  return cnt
}

structure ActTrivFansCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (VizingFan ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  fb : ℕ
  lb : ℕ
  cap : ℕ

structure ActTrivFansPre (x : ActTrivFansCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inp : ReduceInput x.G x.cCfg.κ x.χ x.α x.U x.ℱ

structure ActTrivFansPost (x : ActTrivFansCtx) (st₁ : ReduceState ℕ ℕ) : Prop where
  inv : ReduceInv x.G x.cCfg.κ x.α st₁
  inv76 : Invariant7_6 st₁
  L_zero : st₁.L = 0
  fans_sub : st₁.ℱ ⊆ x.ℱ
  pref_empty : st₁.pref = fun _ => []
  S_empty : st₁.S = ∅
  delta : ReduceDelta x.G x.α (initReduceState x.χ x.U x.ℱ) st₁

def actTrivFansSpec (w : ℕ) : OSpec DictState ActTrivFansCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (snapBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf] ∧ ActTrivFansPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap (fun _ => []) ∅ x.fb x.lb *
      Assn.free snapBuf x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ cnt ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (snapBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (st₁ : ReduceState ℕ ℕ) (idMap₁ : ℕ → Option (UComponent ℕ ℕ))
      (fanMap₁ : ℕ → Option (VizingFan ℕ ℕ)),
      ⌜args = [cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf] ∧
        cnt = x.ℱ.card ∧ ActTrivFansPost x st₁⌝ *
      coloringDS w cH x.cCfg x.G st₁.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st₁.χ st₁.U idMap₁ ds' *
      fanPoolDS w fpH x.fpCfg x.G st₁.ℱ fanMap₁ st₁.pref st₁.S x.fb x.lb *
      Assn.free snapBuf x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2

private structure ActTrivLoopInv (x : ActTrivFansCtx) (ls : List ℕ) (fansL : List (VizingFan ℕ ℕ))
    (t : ℕ) (stC : ReduceState ℕ ℕ) (fanMapC : ℕ → Option (VizingFan ℕ ℕ)) : Prop where
  inp : ReduceInput x.G x.cCfg.κ stC.χ x.α stC.U stC.ℱ
  L_zero : stC.L = 0
  pref_empty : stC.pref = fun _ => []
  S_empty : stC.S = ∅
  fans_sub : stC.ℱ ⊆ x.ℱ
  delta : ReduceDelta x.G x.α (initReduceState x.χ x.U x.ℱ) stC
  done_nt : ∀ F ∈ stC.ℱ, F ∈ fansL.take t → ¬ F.IsTrivial x.G x.cCfg.κ stC.χ
  rem_live : ∀ (i : ℕ) (hi : i < ls.length), t ≤ i →
    fanMapC (ls[i]'hi) = some (fansL.getD i ⟨0, 0, []⟩) ∧
    fansL.getD i ⟨0, 0, []⟩ ∈ stC.ℱ

theorem activateTrivialFansProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIds fActTrivStep fZeroBuf1 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (activateTrivialFansProg fCopyIds fActTrivStep fZeroBuf1))
    (isPriv : ℕ → Bool)
    (hCopyIds : OMeets (rdictOracle w dp isPriv) w p fCopyIds
      (((fanPoolCopyIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState))
    (hActStep : OMeets (rdictOracle w dp isPriv) w p fActTrivStep
      ((actTrivStepSpec w).withCost fun x _ => 5500 * x.degBound + 9500))
    (hZeroBuf1 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf1
      ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((actTrivFansSpec w).withCost fun x _ => (5500 * x.degBound + 9600) * x.ℱ.card + 200) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hfm_mem : ∀ fid F, x.fanMap fid = some F → F ∈ x.ℱ ∧ fid < x.fpCfg.m := by assumption
  have hfm_surj : ∀ F ∈ x.ℱ, ∃ fid < x.fpCfg.m, x.fanMap fid = some F := by assumption
  have hfm_inj : ∀ fid₁ fid₂ F, x.fanMap fid₁ = some F → x.fanMap fid₂ = some F → fid₁ = fid₂ := by
    assumption
  have hlive_card : (liveFanIds x.fpCfg.m x.fanMap).card = x.ℱ.card := by assumption
  have hℱ_le_m : x.ℱ.card ≤ x.cCfg.m := by
    have h1 : (liveFanIds x.fpCfg.m x.fanMap).card ≤ (Finset.range x.fpCfg.m).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [hlive_card, Finset.card_range, hPre.m_eq] at h1; exact h1
  have hrep_eq : Assn.free snapBuf x.cCfg.m = Assn.list snapBuf (List.replicate x.cCfg.m 0) := rfl
  sep_apply hrep_eq
  have hle_rep : x.ℱ.card ≤ (List.replicate x.cCfg.m 0).length := by simp [hℱ_le_m]
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, (fun _ => []), ∅, x.fb, x.lb,
      List.replicate x.cCfg.m 0) with hls_len hls_nd hls_fin
  rw [hls_len]
  set snapL := ls ++ (List.replicate x.cCfg.m 0).drop x.ℱ.card with hsnapL_def
  have hsnap_len : snapL.length = x.cCfg.m := by simp [hsnapL_def, hls_len]; omega
  have hsnap_z : ∀ j, x.ℱ.card ≤ j → j < snapL.length → snapL.getD j 0 = 0 := by
    intro j hj1 hj2; rw [List.getD_eq_getElem _ _ hj2]
    simp only [hsnapL_def, List.getElem_append_right (by omega : ls.length ≤ j),
      List.getElem_drop, List.getElem_replicate]
  obtain ⟨hfans_len, hfans_nd, hfans_fin, hfans_at⟩ :=
    liveIds_to_fans hfm_mem hfm_surj hfm_inj hls_nd hls_fin
  set fansL := ls.map (fun fid => (x.fanMap fid).getD ⟨0, 0, []⟩) with hfansL_def
  have hinit : ActTrivLoopInv x ls fansL 0 (initReduceState x.χ x.U x.ℱ) x.fanMap :=
    { inp := hPre.inp
      L_zero := rfl
      pref_empty := rfl
      S_empty := rfl
      fans_sub := Finset.Subset.refl _
      delta := ReduceDelta.refl _ _ _
      done_nt := fun _ _ h => by simp at h
      rem_live := fun i hi _ => by
        have h1 := hfans_at i hi
        have hgd : fansL.getD i ⟨0, 0, []⟩ = fansL[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        rw [hgd]; exact ⟨h1.2.1, h1.2.2⟩ }
  sep_for (fun t (st : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × (ℕ → Option (VizingFan ℕ ℕ)) × DictState × ℕ × ℕ) =>
    ⟨[cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf, x.ℱ.card, t,
        st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2, 0],
      st.2.2.2.2.2.1,
      ActTrivLoopInv x ls fansL t (initReduceState st.1 st.2.1 st.2.2.1) st.2.2.2.2.1,
      (5500 * x.degBound + 9530) * (x.ℱ.card - t) + 25 * x.ℱ.card + 60,
      [coloringDS w cH x.cCfg x.G st.1 st.2.2.2.2.2.1,
       uCompDS w uH x.cCfg x.uCfg x.G st.1 st.2.1 st.2.2.2.1 st.2.2.2.2.2.1,
       fanPoolDS w fpH x.fpCfg x.G st.2.2.1 st.2.2.2.2.1 (fun _ => []) ∅ x.fb x.lb,
       Assn.list snapBuf snapL,
       Assn.free vBuf x.cap, Assn.free eBuf x.cap, Assn.free cBuf x.cap,
       Assn.free outBuf 2]⟩)
    with ⟨χC, UC, ℱC, idMapC, fanMapC, dsC, fidTmp, dTmp⟩
  · -- Loop body: `t < x.ℱ.card`
    set stC : ReduceState ℕ ℕ := initReduceState χC UC ℱC
    have hinvC : ActTrivLoopInv x ls fansL t stC fanMapC := by assumption
    have ht_ls : t < ls.length := by omega
    have hfid_snap : snapL[t]'(by omega) = ls[t]'ht_ls := by
      simp [hsnapL_def, List.getElem_append_left ht_ls]
    have hfid_lt : ls[t]'ht_ls < x.fpCfg.m := (hfans_at t ht_ls).1
    have ⟨hfm_t, hF_mem_t⟩ := hinvC.rem_live t ht_ls le_rfl
    set F_t := fansL.getD t ⟨0, 0, []⟩
    have hFt_eq : F_t = fansL[t]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    sep_step; rw [hfid_snap]
    let stepCtx : ActTrivStepCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.α, stC, idMapC, fanMapC, x.fb, x.lb,
       ls[t]'ht_ls, F_t, x.cap⟩
    have hstepPre : ActTrivStepPre stepCtx :=
      ⟨hPre.m_eq, hPre.ends_lt, hPre.deg_le, hPre.cap_ge, hinvC.inp,
       by rw [hinvC.pref_empty], hfid_lt, hfm_t, hF_mem_t⟩
    have htake1 : fansL.take (t + 1) = fansL.take t ++ [F_t] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega : t < fansL.length), Option.toList_some, hFt_eq]
    set stNext := if F_t.IsTrivial x.G x.cCfg.κ stC.χ then (activateTrivialFan x.G x.cCfg.κ stC F_t).1 else stC
    have hstNext_pref : stNext.pref = fun _ => [] := by
      dsimp only [stNext]; split_ifs with htriv
      · exact (activateTrivialFan_preserves hinvC.inp hF_mem_t htriv).2.2.2.2.1.trans hinvC.pref_empty
      · exact hinvC.pref_empty
    have hstNext_S : stNext.S = ∅ := by
      dsimp only [stNext]; split_ifs with htriv
      · exact (activateTrivialFan_preserves hinvC.inp hF_mem_t htriv).2.2.2.2.2.1.trans hinvC.S_empty
      · exact hinvC.S_empty
    have hnext_inv : ActTrivLoopInv x ls fansL (t + 1)
        (initReduceState stNext.χ stNext.U stNext.ℱ)
        (if F_t.IsTrivial x.G x.cCfg.κ stC.χ then Function.update fanMapC (ls[t]'ht_ls) none else fanMapC) := by
      dsimp only [stNext]
      by_cases htriv : F_t.IsTrivial x.G x.cCfg.κ stC.χ
      · simp only [htriv, ↓reduceIte]
        have hpres := activateTrivialFan_preserves hinvC.inp hF_mem_t htriv
        have hdel := activateTrivialFan_delta hinvC.inp hF_mem_t htriv
        have hdel_tot := hinvC.delta.trans hdel
        have hdel_init : ReduceDelta x.G x.α (initReduceState x.χ x.U x.ℱ)
            (initReduceState (activateTrivialFan x.G x.cCfg.κ stC F_t).1.χ
              (activateTrivialFan x.G x.cCfg.κ stC F_t).1.U
              (activateTrivialFan x.G x.cCfg.κ stC F_t).1.ℱ) :=
          ⟨hdel_tot.uEdges_sub, hdel_tot.uncolored_le, hdel_tot.potential_le, hdel_tot.colorCount_le,
           hdel_tot.alpha_plus_fans_le, hdel_tot.uncolored_sub_le_fans_sub⟩
        refine ⟨hpres.1, rfl, rfl, rfl,
          Finset.Subset.trans (hpres.2.1 ▸ Finset.erase_subset _ _) hinvC.fans_sub,
          hdel_init, ?_, ?_⟩
        · intro F' hF' hm
          rw [htake1, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm_prev | rfl
          · intro htriv'
            have htriv_old := (hpres.2.2.2.2.2.2 F' hF').mp htriv'
            exact hinvC.done_nt F' (Finset.mem_of_mem_erase (hpres.2.1 ▸ hF')) hm_prev htriv_old
          · exact absurd rfl (Finset.mem_erase.mp (hpres.2.1 ▸ hF')).1
        · intro i hi hti
          have hne_idx : i ≠ t := by omega
          have hne_id : ls[i]'hi ≠ ls[t]'ht_ls := fun heq => hne_idx (by
            have hfin := (List.nodup_iff_injective_getElem.mp hls_nd)
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨t, ht_ls⟩) heq
            exact congrArg Fin.val hfin)
          have hne_F : fansL.getD i ⟨0, 0, []⟩ ≠ F_t := fun heq => hne_idx (by
            rw [List.getD_eq_getElem _ _ (by omega), hFt_eq] at heq
            have hfin := (List.nodup_iff_injective_getElem.mp hfans_nd)
              (a₁ := ⟨i, by omega⟩) (a₂ := ⟨t, by omega⟩) heq
            exact congrArg Fin.val hfin)
          have hprev := hinvC.rem_live i hi (by omega)
          refine ⟨by rw [Function.update_of_ne hne_id]; exact hprev.1,
            by rw [hpres.2.1]; exact Finset.mem_erase.mpr ⟨hne_F, hprev.2⟩⟩
      · simp only [htriv, ↓reduceIte]
        refine ⟨hinvC.inp, rfl, rfl, rfl, hinvC.fans_sub,
          hinvC.delta, ?_, fun i hi hti => hinvC.rem_live i hi (by omega)⟩
        intro F' hF' hm
        rw [htake1, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm_prev | rfl
        · exact hinvC.done_nt F' hF' hm_prev
        · exact htriv
    sep_step from stepCtx
    dsimp only [stepCtx]
    have hdiff : (5500 * (x.degBound : ℤ) + 9530) * ((x.ℱ.card : ℤ) - t) -
        (5500 * x.degBound + 9530) * ((x.ℱ.card : ℤ) - ((t + 1 : ℕ) : ℤ)) =
        5500 * x.degBound + 9530 := by push_cast; ring
    omega
  · -- After loop: zero `snapBuf` and package `ActTrivFansPost`
    set stC : ReduceState ℕ ℕ := initReduceState χC UC ℱC
    have hinvEnd : ActTrivLoopInv x ls fansL x.ℱ.card stC fanMapC := by assumption
    have htake_all : fansL.take x.ℱ.card = fansL := List.take_of_length_le (by omega)
    have hnt_all : ∀ F ∈ stC.ℱ, ¬ F.IsTrivial x.G x.cCfg.κ stC.χ := fun F hF => by
      apply hinvEnd.done_nt F hF
      rw [htake_all]; exact List.mem_toFinset.mp (hfans_fin.symm ▸ hinvEnd.fans_sub hF)
    have hredInv : ReduceInv x.G x.cCfg.κ x.α stC :=
      ⟨hinvEnd.inp.isPartial,
       ⟨fun _ _ => by simp [hinvEnd.pref_empty],
        fun _ _ _ _ _ => by simp [hinvEnd.pref_empty],
        by ext e; simp [hinvEnd.S_empty, hinvEnd.pref_empty],
        hinvEnd.inp.isSeparable,
        hinvEnd.inp.matchesUEdges.card_eq hinvEnd.inp.vertexDisjoint,
        hinvEnd.inp.uAvoiding, hinvEnd.inp.vertexDisjoint⟩,
       hinvEnd.inp.matchesUEdges, hnt_all,
       fun F₁ h1 F₂ h2 hne => by
         simp only [hinvEnd.pref_empty, walkVerticesFrom, List.mem_singleton]
         intro heq
         exact Finset.disjoint_left.mp (hinvEnd.inp.vertexDisjoint.disjoint_vertexSet h1 h2 hne)
           (by simp : F₁.center ∈ F₁.vertexSet) (by simp [heq]),
       fun _ _ => by simp [hinvEnd.pref_empty]⟩
    have hinv76 : Invariant7_6 stC := fun _ _ => by simp [hinvEnd.pref_empty, hinvEnd.L_zero]
    have hpost : ActTrivFansPost x stC :=
      ⟨hredInv, hinv76, hinvEnd.L_zero, hinvEnd.fans_sub, hinvEnd.pref_empty, hinvEnd.S_empty,
       hinvEnd.delta⟩
    have hle_snap : x.ℱ.card ≤ snapL.length := by omega
    sep_step from (snapL, x.ℱ.card)
    rw [hsnap_len]
    sep_step
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of fpH
        (Assn.le_iSup_of snapBuf (Assn.le_iSup_of vBuf (Assn.le_iSup_of eBuf
          (Assn.le_iSup_of cBuf (Assn.le_iSup_of outBuf
            (Assn.le_iSup_of stC (Assn.le_iSup_of idMapC (Assn.le_iSup_of fanMapC le_rfl)))))))))))
      le_rfl)
    sep_entail

end Vizing.Sec7Prog
