module

public import Vizing.Sec8Prog.PrimeHelpers
public import Vizing.Sec8Prog.PhiOps
public import Vizing.DS9.UCompDelete

/-!
# Cleaning and insertion phase of `Prime-U-Fans` (Algorithm 7, Lines 55–57)

Implements and verifies the post-flip cleanup and primed u-fan insertion step of
`Prime-U-Fans` (`color-ufans.tex:55-57`, `Vizing/ColorUFans/PrimeStep.lean`):

* `primeDeleteQuery`: `Find-Component_U(x, c)` followed by `Vizing.DS9.uDeleteById` if
  present, filtering `U` by `g.colorAt x ≠ some c` in `O_dict(1)` steps.
* `primeDeleteEnd`: conditional endpoint cleanup for a path of length `len` ending at `y`
  with color pair `(a, b)`, calling `primeDeleteQuery` with `removedColorAtEnd a b len`
  when `0 < len`.
* `primeCleanAndInsert`: deletes `f`, the `≤ 3` conflict components at `(u, α')`, `(v, β')`,
  `(w, β')`, and the `≤ 3` damaged endpoint components of `Pu`, `Pv`, `Pw` (skipping `Pw`
  when `yv = w`), commits the new primed u-fan `f' = (u, v, w, e1, e2, α', β')` into
  `UCompDS` via `uInsertFanCommit`, and inserts `f'` into `phiDS` via `phiInsert`.
  Proves exact agreement with `primeUFansStepK`'s `insert f' Uclean` and `insert f' Φ`
  via `primeUFansStepK_uclean_iff` and `primeDeletedPred_not_mem_primed`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.EdgeGraph

namespace Vizing.Sec8Prog

/-! ### `UCompInv` helpers -/

private theorem erase_eq_filter_colorAt {G : EdgeGraph ℕ ℕ} {κ x c : ℕ}
    {U : Finset (UComponent ℕ ℕ)} (hS : IsStructurallySeparable G κ U)
    {g : UComponent ℕ ℕ} (hgU : g ∈ U) (hgc : g.colorAt x = some c) :
    U.erase g = U.filter (fun g' => g'.colorAt x ≠ some c) := by
  ext g'
  simp only [Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨hne, hg'U⟩
    refine ⟨hg'U, fun h => hne (hS.2.2 x g' hg'U g hgU c h hgc)⟩
  · rintro ⟨hg'U, hne⟩
    refine ⟨fun h => hne (h ▸ hgc), hg'U⟩

private theorem psi_none_of_forall_colorAt {cCfg : ColoringCfg} {uCfg : UCompCfg}
    {G : EdgeGraph ℕ ℕ} {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {ds : DictState} {freshId freeTop : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL)
    {x c : ℕ} (hnone : ∀ g ∈ U, g.colorAt x ≠ some c) :
    ds (keyPsi x c) = none := by
  by_contra h
  obtain ⟨id, hid⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨g, hgid, hgc⟩ := (hI.psiDict x c).1 id hid
  exact hnone g (hI.id_mem_U id g hgid) hgc

/-! ### `primeDeleteQuery`: query `(x, c)` and delete matching u-component if present -/

/-- Query `Find-Component_U(x, c)` and delete the matching u-component (if any) from `U`. -/
wram_def primeDeleteQuery (fFind fDel : ℕ) (cH, uH, x, c) {
  r := fFind(uH, x, c)
  if 0 < r {
    d := fDel(cH, uH, r - 1)
  }
  return 0
}

/-- Specification of `primeDeleteQuery`: removes the unique component in `U` (if any) assigning
color `c` at vertex `x`, leaving all other live IDs unchanged in `idMap`. -/
def primeDeleteQuerySpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (x : ℕ) (c : ℕ),
      ⌜args = [cH, uH, x, c] ∧ x < cCfg.n ∧ 1 ≤ c ∧ c ≤ cCfg.κ⌝ *
      coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (x : ℕ) (c : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      let U' := U.filter (fun g => g.colorAt x ≠ some c)
      ⌜args = [cH, uH, x, c] ∧ v = 0 ∧
        (∀ j g, idMap j = some g → g ∈ U' → idMap' j = some g) ∧
        (∀ j, idMap' j ≠ none → idMap' j = idMap j) ∧
        DictPreservesNonPsi ds ds'⌝ *
      coloringDS w cH cCfg G χ ds' * uCompDS w uH cCfg uCfg G χ U' idMap' ds'

theorem primeDeleteQuery_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fFind fDel cDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (primeDeleteQuery fFind fDel))
    (isPriv : ℕ → Bool)
    (hFind : OMeets (rdictOracle w dp isPriv) w p fFind
      ((uFindComponentSpec w).withCost fun _ _ => 55))
    (hDel : OMeets (rdictOracle w dp isPriv) w p fDel
      ((uDeleteByIdSpec w).withCost fun _ _ => cDel)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((primeDeleteQuerySpec w).withCost fun _ _ => cDel + 90) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hx hc1 hc2
  sep_words
  have hWc : ColoringWordOk w cCfg := by assumption
  have hc_lt : c < 2 ^ w := by have := hWc.κ_lt; omega
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hWu : UCompWordOk w cCfg uCfg := h_1
  have hsep : IsStructurallySeparable G cCfg.κ U := hI.struct_sep
  sep_apply uCompDS_intro hI hWu
  sep_step from (cCfg, uCfg, G, χ, U, idMap) with _ hr_pos hr_zero hr
  subst hr
  sep_step
  · -- `0 < r`: delete slot `r - 1`
    obtain ⟨g, hmap_g, hgU, hgc, hid_lt⟩ := hr_pos hcond
    sep_step from (cCfg, uCfg, G, χ, U, idMap) with _ _ hpres
    rw [hmap_g]
    dsimp only
    rw [erase_eq_filter_colorAt hsep hgU hgc]
    sep_run
    · intro j g' hj hg'
      rw [Function.update_apply]
      split_ifs with hjeq
      · subst hjeq; rw [hmap_g] at hj; cases hj
        exact absurd hgc (Finset.mem_filter.mp hg').2
      · exact hj
    · intro j hj
      rw [Function.update_apply] at hj ⊢
      split_ifs at hj ⊢ with hjeq
      · exact absurd rfl hj
      · rfl
  · -- `r = 0`: nothing to delete
    have hr0 : (ds (keyPsi x c)).elim 0 (· + 1) = 0 := by omega
    have hfilt : U.filter (fun g => g.colorAt x ≠ some c) = U :=
      Finset.filter_true_of_mem fun g hg => hr_zero hr0 g hg
    rw [← hfilt]
    sep_run

/-! ### `primeDeleteEnd`: conditional endpoint cleanup for a flipped path -/

/-- If `0 < len`, delete the u-component in `U` (if any) assigning `removedColorAtEnd a b len`
at vertex `y`. -/
wram_def primeDeleteEnd (fDelQ : ℕ) (cH, uH, len, y, a, b) {
  if 0 < len {
    rem := len % 2
    if rem == 1 {
      d := fDelQ(cH, uH, y, b)
      return 0
    }
    d := fDelQ(cH, uH, y, a)
  }
  return 0
}

/-- Specification of `primeDeleteEnd`. -/
def primeDeleteEndSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (len : ℕ) (y : ℕ) (a : ℕ) (b : ℕ),
      ⌜args = [cH, uH, len, y, a, b] ∧
        y < cCfg.n ∧ 1 ≤ a ∧ a ≤ cCfg.κ ∧ 1 ≤ b ∧ b ≤ cCfg.κ ∧ 2 < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (len : ℕ) (y : ℕ) (a : ℕ) (b : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      let U' := U.filter (fun g => ¬ (0 < len ∧ g.colorAt y = some (removedColorAtEnd a b len)))
      ⌜args = [cH, uH, len, y, a, b] ∧ v = 0 ∧
        (∀ j g, idMap j = some g → g ∈ U' → idMap' j = some g) ∧
        (∀ j, idMap' j ≠ none → idMap' j = idMap j) ∧
        DictPreservesNonPsi ds ds'⌝ *
      coloringDS w cH cCfg G χ ds' * uCompDS w uH cCfg uCfg G χ U' idMap' ds'

theorem primeDeleteEnd_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fDelQ cDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (primeDeleteEnd fDelQ))
    (isPriv : ℕ → Bool)
    (hDelQ : OMeets (rdictOracle w dp isPriv) w p fDelQ
      ((primeDeleteQuerySpec w).withCost fun _ _ => cDel + 90)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((primeDeleteEndSpec w).withCost fun _ _ => cDel + 130) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hy ha1 ha2 hb1 hb2 hw2
  sep_words
  sep_step
  · -- `0 < len`
    sep_step; sep_step; sep_step; sep_step
    · -- `len % 2 = 1`: `b = removedColorAtEnd a b len`
      have hrc : removedColorAtEnd a b len = b := by simp [removedColorAtEnd, hcond_1]
      sep_step
      sep_step from (cCfg, uCfg, G, χ, U, idMap) with hkeep hsub hpres
      have hUeq : U.filter (fun g => g.colorAt y ≠ some b) =
          U.filter (fun g => ¬ (0 < len ∧ g.colorAt y = some (removedColorAtEnd a b len))) := by
        ext g; simp [hcond, hrc]
      rw [hUeq] at hkeep ⊢
      sep_run
    · -- `len % 2 ≠ 1`: `a = removedColorAtEnd a b len`
      have hrc : removedColorAtEnd a b len = a := by simp [removedColorAtEnd, hcond_1]
      sep_step
      sep_step from (cCfg, uCfg, G, χ, U, idMap) with hkeep hsub hpres
      have hUeq : U.filter (fun g => g.colorAt y ≠ some a) =
          U.filter (fun g => ¬ (0 < len ∧ g.colorAt y = some (removedColorAtEnd a b len))) := by
        ext g; simp [hcond, hrc]
      rw [hUeq] at hkeep ⊢
      sep_run
  · -- `len = 0`: no-op
    have hUeq : U.filter (fun g => ¬ (0 < len ∧ g.colorAt y = some (removedColorAtEnd a b len))) = U := by
      ext g; simp [show ¬ (0 < len) by omega]
    rw [← hUeq]
    sep_run

/-! ### `primeCleanAndInsert`: full post-flip cleanup and primed u-fan insertion -/

/-- Post-flip cleanup and insertion of the primed u-fan `f' = (u, v, w, e1, e2, α', β')` into
`UCompDS` and `phiDS` (Algorithm 7, Lines 55–57, with the repaired conflict deletions). -/
wram_def primeCleanAndInsert (fDel fDelQ fDelEnd fInsCommit fPhiIns : ℕ)
    (cH, uH, phiH, inPhi, id, recBuf, metaOut, α', β') {
  d := fDel(cH, uH, id)
  u := mem[recBuf + 1]
  v := mem[recBuf + 2]
  wv := mem[recBuf + 3]
  d := fDelQ(cH, uH, u, α')
  d := fDelQ(cH, uH, v, β')
  d := fDelQ(cH, uH, wv, β')
  lenU := mem[metaOut]
  yu := mem[metaOut + 1]
  γ := mem[recBuf + 6]
  d := fDelEnd(cH, uH, lenU, yu, α', γ)
  lenV := mem[metaOut + 2]
  yv := mem[metaOut + 3]
  δ := mem[recBuf + 7]
  d := fDelEnd(cH, uH, lenV, yv, β', δ)
  if yv == wv {
  } else {
    lenW := mem[metaOut + 4]
    yw := mem[metaOut + 5]
    d := fDelEnd(cH, uH, lenW, yw, β', δ)
  }
  e1 := mem[recBuf + 4]
  e2 := mem[recBuf + 5]
  newId1 := fInsCommit(uH, u, v, wv, e1, e2, α', β')
  d := fPhiIns(phiH, inPhi, newId1 - 1, u, v, wv)
  return 0
}

private theorem filter_image_fan_clean {V E : Type*} [DecidableEq V] [DecidableEq E]
    (S : Finset (UFan V E)) (f : UFan V E)
    (α' β' : ℕ) (yu yv yw : V) (lenU lenV lenW : ℕ)
    (P : UFan V E → Prop) [DecidablePred P]
    (hP : ∀ g ∈ S, P g ↔ ¬ primeDeletedPred f α' β' yu yv yw lenU lenV lenW g) :
    let U0 := S.image UComponent.fan
    let U1 := U0.erase (.fan f)
    let U2 := U1.filter fun g => g.colorAt f.center ≠ some α'
    let U3 := U2.filter fun g => g.colorAt f.leaf₁ ≠ some β'
    let U4 := U3.filter fun g => g.colorAt f.leaf₂ ≠ some β'
    let U5 := U4.filter fun g => ¬ (0 < lenU ∧ g.colorAt yu = some (removedColorAtEnd α' f.alpha lenU))
    let U6 := U5.filter fun g => ¬ (0 < lenV ∧ g.colorAt yv = some (removedColorAtEnd β' f.beta lenV))
    let U7 := if yv = f.leaf₂ then U6 else
      U6.filter fun g => ¬ (0 < lenW ∧ g.colorAt yw = some (removedColorAtEnd β' f.beta lenW))
    U7 = (S.filter P).image UComponent.fan := by
  dsimp only
  ext x
  by_cases hyv : yv = f.leaf₂
  · rw [ite_eq_left_iff.mpr (fun h => absurd hyv h)]
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨hne, ⟨g, hgS, rfl⟩⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
      refine ⟨g, ⟨hgS, (hP g hgS).mpr ?_⟩, rfl⟩
      simp only [primeDeletedPred, not_or]
      exact ⟨fun h => hne (congrArg UComponent.fan h), h1, h2, h3, h4, h5, fun h => h.1 hyv⟩
    · rintro ⟨g, ⟨hgS, hPg⟩, rfl⟩
      have hnot := (hP g hgS).mp hPg
      simp only [primeDeletedPred, not_or] at hnot
      obtain ⟨hne, h1, h2, h3, h4, h5, _⟩ := hnot
      exact ⟨⟨⟨⟨⟨⟨fun h => hne (UComponent.fan.inj h), ⟨g, hgS, rfl⟩⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hyv)]
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨hne, ⟨g, hgS, rfl⟩⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨g, ⟨hgS, (hP g hgS).mpr ?_⟩, rfl⟩
      simp only [primeDeletedPred, not_or]
      exact ⟨fun h => hne (congrArg UComponent.fan h), h1, h2, h3, h4, h5,
        fun ⟨_, hlen, hc⟩ => h6 ⟨hlen, hc⟩⟩
    · rintro ⟨g, ⟨hgS, hPg⟩, rfl⟩
      have hnot := (hP g hgS).mp hPg
      simp only [primeDeletedPred, not_or] at hnot
      obtain ⟨hne, h1, h2, h3, h4, h5, h6⟩ := hnot
      exact ⟨⟨⟨⟨⟨⟨⟨fun h => hne (UComponent.fan.inj h), ⟨g, hgS, rfl⟩⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩,
        fun ⟨hlen, hc⟩ => h6 ⟨hyv, hlen, hc⟩⟩

/-- Specification of `primeCleanAndInsert`: given the post-flip coloring `χ'` from the success
branch of `primeUFansStepK`, updates `UCompDS` and `phiDS` to the exact post-state of
`primeUFansStepK` (`insert f' Uclean` and `insert f' st.primed`). -/
def primeCleanAndInsertSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × PrimeState ℕ ℕ ×
      (ℕ → Option (UComponent ℕ ℕ)) × UFan ℕ ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, st, idMap, fan, α, β) args ds =>
    let ab := primeColorPair α β fan.alpha fan.beta
    let Pu := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨0, by omega⟩
    let Pv := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨1, by omega⟩
    let Pw := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨2, by omega⟩
    let yu := G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨0, by omega⟩
    let yv := G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨1, by omega⟩
    let yw := G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨2, by omega⟩
    let χ₁ := flipPath st.coloring ab.1 fan.alpha Pu
    let χ₂ := flipPath χ₁ ab.2 fan.beta Pv
    let χ' := if yv = fan.leaf₂ then χ₂ else flipPath χ₂ ab.2 fan.beta Pw
    ⨆ (cH : ℕ) (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (id : ℕ) (recBuf : ℕ) (metaOut : ℕ),
      ⌜args = [cH, uH, phiH, inPhi, id, recBuf, metaOut, ab.1, ab.2] ∧
        G.PrimeInvK cCfg.κ α β st ∧
        fan ∈ st.ufans ∧
        Disjoint (G.primeTouchedVertices cCfg.κ st.coloring α β fan) (ufanVertices st.primed) ∧
        id < cCfg.m ∧ idMap id = some (.fan fan) ∧
        fan.center < cCfg.n ∧ fan.leaf₁ < cCfg.n ∧ fan.leaf₂ < cCfg.n ∧
        yu < cCfg.n ∧ yv < cCfg.n ∧ yw < cCfg.n ∧
        2 < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ' ds *
      uCompDS w uH cCfg uCfg G χ' (st.ufans.image UComponent.fan) idMap ds *
      phiDS w phiH inPhi cCfg.m cCfg.n idMap st.primed *
      Assn.list recBuf (compRecord (some (.fan fan))) *
      Assn.list metaOut [Pu.length, yu, Pv.length, yv, Pw.length, yw]
  post := fun (cCfg, uCfg, G, st, idMap, fan, α, β) args ds v ds' =>
    let ab := primeColorPair α β fan.alpha fan.beta
    let Pu := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨0, by omega⟩
    let Pv := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨1, by omega⟩
    let Pw := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨2, by omega⟩
    let yu := G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨0, by omega⟩
    let yv := G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨1, by omega⟩
    let yw := G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨2, by omega⟩
    let χ₁ := flipPath st.coloring ab.1 fan.alpha Pu
    let χ₂ := flipPath χ₁ ab.2 fan.beta Pv
    let χ' := if yv = fan.leaf₂ then χ₂ else flipPath χ₂ ab.2 fan.beta Pw
    let f' : UFan ℕ ℕ := ⟨fan.center, fan.leaf₁, fan.leaf₂, fan.edge₁, fan.edge₂, ab.1, ab.2⟩
    let Uclean := st.ufans.filter fun g =>
      g ≠ fan ∧ G.IsUFan cCfg.κ χ' g ∧
      g.colorAt fan.center ≠ some ab.1 ∧
      g.colorAt fan.leaf₁ ≠ some ab.2 ∧
      g.colorAt fan.leaf₂ ≠ some ab.2
    ⨆ (cH : ℕ) (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (id : ℕ) (recBuf : ℕ) (metaOut : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, phiH, inPhi, id, recBuf, metaOut, ab.1, ab.2] ∧ v = 0 ∧
        DictPreservesNonPsi ds ds'⌝ *
      coloringDS w cH cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' ((insert f' Uclean).image UComponent.fan) idMap' ds' *
      phiDS w phiH inPhi cCfg.m cCfg.n idMap' (insert f' st.primed) *
      Assn.list recBuf (compRecord (some (.fan fan))) *
      Assn.list metaOut [Pu.length, yu, Pv.length, yv, Pw.length, yw]

private def primeCleanFinishStmt (fInsCommit fPhiIns : ℕ) : Stmt :=
  .seq (.assign 21 (.load (.bin .add (.reg 5) (.const 4))))
  (.seq (.assign 22 (.load (.bin .add (.reg 5) (.const 5))))
  (.seq (.call 23 fInsCommit [.reg 1, .reg 10, .reg 11, .reg 12, .reg 21, .reg 22, .reg 7, .reg 8])
  (.seq (.call 9 fPhiIns [.reg 2, .reg 3, .bin .sub (.reg 23) (.const 1), .reg 10, .reg 11, .reg 12])
  (.ret (.const 0)))))

private theorem primeCleanFinish_ose {w : ℕ} {dp : RDictProcs} {p : Program}
    {fInsCommit fPhiIns : ℕ} (isPriv : ℕ → Bool)
    (hInsCommit : OMeets (rdictOracle w dp isPriv) w p fInsCommit
      ((uInsertFanCommitSpec w).withCost fun _ _ => 880))
    (hPhiIns : OMeets (rdictOracle w dp isPriv) w p fPhiIns
      (((phiInsertSpec w).withCost fun _ _ => 110).toOSpec DictState))
    {names : List String}
    {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {χ' : ℕ → Option ℕ} {Uclean : Finset (UFan ℕ ℕ)} {primed : Finset (UFan ℕ ℕ)}
    {idMap idMap7 : ℕ → Option (UComponent ℕ ℕ)}
    {fan : UFan ℕ ℕ} {ab1 ab2 : ℕ} {metaL : List ℕ} {ds ds7 : DictState}
    {cH uH phiH inPhi id recBuf metaOut d0 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 : ℕ}
    {cr : ℤ}
    (huv : fan.center ≠ fan.leaf₁) (huw : fan.center ≠ fan.leaf₂) (hvw : fan.leaf₁ ≠ fan.leaf₂)
    (hend1 : G.ends fan.edge₁ = s(fan.center, fan.leaf₁))
    (hend2 : G.ends fan.edge₂ = s(fan.center, fan.leaf₂))
    (hab_ne : ab1 ≠ ab2) (hα'1 : 1 ≤ ab1) (hα'2 : ab1 ≤ cCfg.κ)
    (hβ'1 : 1 ≤ ab2) (hβ'2 : ab2 ≤ cCfg.κ)
    (hu : fan.center < cCfg.n) (hv : fan.leaf₁ < cCfg.n) (hwv : fan.leaf₂ < cCfg.n)
    (he1_lt : fan.edge₁ < cCfg.m) (he2_lt : fan.edge₂ < cCfg.m)
    (hw2 : 2 < 2 ^ w)
    (hdisj_f' : ∀ g ∈ primed, Disjoint (⟨fan.center, fan.leaf₁, fan.leaf₂, fan.edge₁, fan.edge₂, ab1, ab2⟩ : UFan ℕ ℕ).vertices g.vertices)
    (hpres7 : DictPreservesNonPsi ds ds7)
    (hun1 : ∀ g ∈ Uclean.image UComponent.fan, fan.edge₁ ∉ g.edges)
    (hun2 : ∀ g ∈ Uclean.image UComponent.fan, fan.edge₂ ∉ g.edges)
    (hcu : ∀ g ∈ Uclean.image UComponent.fan, g.colorAt fan.center ≠ some ab1)
    (hcv : ∀ g ∈ Uclean.image UComponent.fan, g.colorAt fan.leaf₁ ≠ some ab2)
    (hcw : ∀ g ∈ Uclean.image UComponent.fan, g.colorAt fan.leaf₂ ≠ some ab2)
    (hagree_primed : ∀ j g, g ∈ primed → idMap j = some (.fan g) → idMap7 j = some (.fan g))
    (hcr : (1050 : ℤ) ≤ cr) :
    let f' : UFan ℕ ℕ := ⟨fan.center, fan.leaf₁, fan.leaf₂, fan.edge₁, fan.edge₂, ab1, ab2⟩
    OSE (rdictOracle w dp isPriv) w p names
      [cH, uH, phiH, inPhi, id, recBuf, metaOut, ab1, ab2,
        d0, fan.center, fan.leaf₁, fan.leaf₂, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23]
      ds7 cr
      [phiDS w phiH inPhi cCfg.m cCfg.n idMap primed,
       Assn.list recBuf (compRecord (some (.fan fan))),
       Assn.list metaOut metaL,
       coloringDS w cH cCfg G χ' ds7,
       uCompDS w uH cCfg uCfg G χ' (Uclean.image UComponent.fan) idMap7 ds7]
      (primeCleanFinishStmt fInsCommit fPhiIns)
      (fun o _ ds' =>
        ⨆ (cH' : ℕ) (uH' : ℕ) (phiH' : ℕ) (inPhi' : ℕ) (id' : ℕ) (recBuf' : ℕ) (metaOut' : ℕ)
          (idMap' : ℕ → Option (UComponent ℕ ℕ)),
          ⌜[cH, uH, phiH, inPhi, id, recBuf, metaOut, ab1, ab2] =
            [cH', uH', phiH', inPhi', id', recBuf', metaOut', ab1, ab2] ∧ o.value = 0 ∧
            DictPreservesNonPsi ds ds'⌝ *
          coloringDS w cH' cCfg G χ' ds' *
          uCompDS w uH' cCfg uCfg G χ' ((insert f' Uclean).image UComponent.fan) idMap' ds' *
          phiDS w phiH' inPhi' cCfg.m cCfg.n idMap' (insert f' primed) *
          Assn.list recBuf' (compRecord (some (.fan fan))) *
          Assn.list metaOut' metaL) := by
  intro f'
  unfold primeCleanFinishStmt
  have hrec4 : ∀ h, (compRecord (some (.fan fan)))[4]'h = fan.edge₁ := fun _ => rfl
  have hrec5 : ∀ h, (compRecord (some (.fan fan)))[5]'h = fan.edge₂ := fun _ => rfl
  sep_words
  sep_step; simp only [hrec4] at hx ⊢; subst hx
  sep_step; simp only [hrec5] at hx ⊢; subst hx
  sep_apply uCompDS_eq w uH cCfg uCfg G χ' (Uclean.image UComponent.fan) idMap7 ds7
  have hI7 : UCompInv cCfg uCfg G (Uclean.image UComponent.fan) idMap7 ds7
      freshId freeTop compRecL freeL ownerL := by assumption
  have hWu7 : UCompWordOk w cCfg uCfg := by assumption
  have hpsi_u := psi_none_of_forall_colorAt hI7 hcu
  have hpsi_v := psi_none_of_forall_colorAt hI7 hcv
  have hpsi_w := psi_none_of_forall_colorAt hI7 hcw
  sep_apply uCompDS_intro hI7 hWu7
  sep_step from (cCfg, uCfg, G, χ', Uclean.image UComponent.fan, idMap7) with hid_lt_m hid_none hpres8
  sep_apply coloringDS_of_preservesNonPsi hpres8
  have hagree_all : ∀ j g, g ∈ primed →
      idMap j = some (.fan g) → Function.update idMap7 id_1 (some (.fan f')) j = some (.fan g) := by
    intro j g hgP hj
    have hj7 := hagree_primed j g hgP hj
    rw [Function.update_apply]
    split_ifs with hjeq
    · subst hjeq; rw [hid_none] at hj7; cases hj7
    · exact hj7
  sep_apply phiDS_of_idMap_agree
    (idMap' := Function.update idMap7 id_1 (some (.fan f')))
    (hagree := hagree_all)
  have hmap_new : Function.update idMap7 id_1 (some (.fan f')) id_1 = some (.fan f') :=
    Function.update_self _ _ _
  have hsub_eq : id_1 + 1 - 1 = id_1 := Nat.add_sub_cancel id_1 1
  sep_step from (cCfg.m, cCfg.n, Function.update idMap7 id_1 (some (.fan f')), primed, f')
  rw [show insert (.fan f') (Uclean.image UComponent.fan) =
      (insert f' Uclean).image UComponent.fan by rw [Finset.image_insert]]
  sep_run
  exact hpres7.trans hpres8

theorem primeCleanAndInsert_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fDel fDelQ fDelEnd fInsCommit fPhiIns cDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (primeCleanAndInsert fDel fDelQ fDelEnd fInsCommit fPhiIns))
    (isPriv : ℕ → Bool)
    (hDel : OMeets (rdictOracle w dp isPriv) w p fDel
      ((uDeleteByIdSpec w).withCost fun _ _ => cDel))
    (hDelQ : OMeets (rdictOracle w dp isPriv) w p fDelQ
      ((primeDeleteQuerySpec w).withCost fun _ _ => cDel + 90))
    (hDelEnd : OMeets (rdictOracle w dp isPriv) w p fDelEnd
      ((primeDeleteEndSpec w).withCost fun _ _ => cDel + 130))
    (hInsCommit : OMeets (rdictOracle w dp isPriv) w p fInsCommit
      ((uInsertFanCommitSpec w).withCost fun _ _ => 880))
    (hPhiIns : OMeets (rdictOracle w dp isPriv) w p fPhiIns
      (((phiInsertSpec w).withCost fun _ _ => 110).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((primeCleanAndInsertSpec w).withCost fun _ _ => 7 * cDel + 1900) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, st, idMap, fan, α, β⟩ with
    hinv hfU hdisj hid hmap hu hv hwv hyu hyv hyw hw2
  sep_words
  have hE : G.edges = Finset.range cCfg.m := by assumption
  set ab := primeColorPair α β fan.alpha fan.beta
  set Pu := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨0, by omega⟩
  set Pv := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨1, by omega⟩
  set Pw := G.primeSlotPath cCfg.κ st.coloring α β fan ⟨2, by omega⟩
  set yu := G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨0, by omega⟩
  set yv := G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨1, by omega⟩
  set yw := G.primeSlotEnd cCfg.κ st.coloring α β fan ⟨2, by omega⟩
  set χ₁ := flipPath st.coloring ab.1 fan.alpha Pu
  set χ₂ := flipPath χ₁ ab.2 fan.beta Pv
  set χ' := if yv = fan.leaf₂ then χ₂ else flipPath χ₂ ab.2 fan.beta Pw
  set f' : UFan ℕ ℕ := ⟨fan.center, fan.leaf₁, fan.leaf₂, fan.edge₁, fan.edge₂, ab.1, ab.2⟩
  set Uclean := st.ufans.filter fun g =>
    g ≠ fan ∧ G.IsUFan cCfg.κ χ' g ∧
    g.colorAt fan.center ≠ some ab.1 ∧
    g.colorAt fan.leaf₁ ≠ some ab.2 ∧
    g.colorAt fan.leaf₂ ≠ some ab.2
  have ⟨hα, hβ, hαβ, _, hsep, hprimed, _⟩ := hinv
  have hf_valid : G.IsUFan cCfg.κ st.coloring fan := hsep.1 (.fan fan) (Finset.mem_image_of_mem _ hfU)
  obtain ⟨huv, huw, hvw, hγδ, he1G, hend1, _, he2G, hend2, _, hma, hmb1, _⟩ := hf_valid
  have hab_mem : ab.1 ∈ Finset.Icc 1 cCfg.κ ∧ ab.2 ∈ Finset.Icc 1 cCfg.κ := by
    rcases primeColorPair_cases α β fan.alpha fan.beta with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by rwa [h1], by rwa [h2]⟩
  have hab_ne : ab.1 ≠ ab.2 := primeColorPair_ne hαβ fan.alpha fan.beta
  have hα'1 : 1 ≤ ab.1 := (Finset.mem_Icc.mp hab_mem.1).1
  have hα'2 : ab.1 ≤ cCfg.κ := (Finset.mem_Icc.mp hab_mem.1).2
  have hβ'1 : 1 ≤ ab.2 := (Finset.mem_Icc.mp hab_mem.2).1
  have hβ'2 : ab.2 ≤ cCfg.κ := (Finset.mem_Icc.mp hab_mem.2).2
  have hγ_Icc : 1 ≤ fan.alpha ∧ fan.alpha ≤ cCfg.κ := (EdgeGraph.mem_miss.mp hma).1
  have hδ_Icc : 1 ≤ fan.beta ∧ fan.beta ≤ cCfg.κ := (EdgeGraph.mem_miss.mp hmb1).1
  have he1_lt : fan.edge₁ < cCfg.m := by rw [hE, Finset.mem_range] at he1G; exact he1G
  have he2_lt : fan.edge₂ < cCfg.m := by rw [hE, Finset.mem_range] at he2G; exact he2G
  classical
  have hUclean_pred :
      (st.ufans.filter fun g => ¬ primeDeletedPred fan ab.1 ab.2 yu yv yw Pu.length Pv.length Pw.length g) =
      Uclean := by
    ext g
    simp only [Finset.mem_filter, Uclean]
    constructor
    · rintro ⟨hgU, hnot⟩
      exact ⟨hgU, (primeUFansStepK_uclean_iff hinv hfU hgU).mpr hnot⟩
    · rintro ⟨hgU, hok⟩
      exact ⟨hgU, (primeUFansStepK_uclean_iff hinv hfU hgU).mp hok⟩
  have hprimed_sub_Uclean : st.primed ⊆ Uclean := by
    intro g hgP
    rw [← hUclean_pred, Finset.mem_filter]
    exact ⟨hprimed.1 hgP, primeDeletedPred_not_mem_primed hdisj hgP⟩
  have hdisj_f' : ∀ g ∈ st.primed, Disjoint f'.vertices g.vertices := by
    intro g hgP
    refine Finset.disjoint_left.mpr fun x hxf' hxg => ?_
    have hxT : x ∈ G.primeTouchedVertices cCfg.κ st.coloring α β fan := by
      simp only [UFan.vertices, f', Finset.mem_insert, Finset.mem_singleton] at hxf'
      simp only [primeTouchedVertices, Finset.mem_insert, Finset.mem_singleton]
      rcases hxf' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    exact Finset.disjoint_left.mp hdisj hxT (Finset.mem_biUnion.mpr ⟨g, hgP, hxg⟩)
  have hrec1 : ∀ h, (compRecord (some (.fan fan)))[1]'h = fan.center := fun _ => rfl
  have hrec2 : ∀ h, (compRecord (some (.fan fan)))[2]'h = fan.leaf₁ := fun _ => rfl
  have hrec3 : ∀ h, (compRecord (some (.fan fan)))[3]'h = fan.leaf₂ := fun _ => rfl
  have hrec4 : ∀ h, (compRecord (some (.fan fan)))[4]'h = fan.edge₁ := fun _ => rfl
  have hrec5 : ∀ h, (compRecord (some (.fan fan)))[5]'h = fan.edge₂ := fun _ => rfl
  have hrec6 : ∀ h, (compRecord (some (.fan fan)))[6]'h = fan.alpha := fun _ => rfl
  have hrec7 : ∀ h, (compRecord (some (.fan fan)))[7]'h = fan.beta := fun _ => rfl
  -- Step 1: delete `f` by `id`
  sep_step from (cCfg, uCfg, G, χ', st.ufans.image UComponent.fan, idMap) with _ hpres1
  rw [hmap]; dsimp only
  -- Step 2: read `u, v, wv` and delete conflict queries
  sep_step; simp only [hrec1] at hu_1 ⊢; subst hu_1
  sep_step; simp only [hrec2] at hv_1 ⊢; subst hv_1
  sep_step; simp only [hrec3] at hwv_1 ⊢; subst hwv_1
  sep_step from (cCfg, uCfg, G, χ', (st.ufans.image UComponent.fan).erase (.fan fan), Function.update idMap id none) with hkeep2 hsub2 hpres2
  sep_step from (cCfg, uCfg, G, χ', _, idMap') with hkeep3 hsub3 hpres3
  sep_step from (cCfg, uCfg, G, χ', _, idMap'_1) with hkeep4 hsub4 hpres4
  -- Step 3: delete damaged endpoint components for `Pu`, `Pv`, and (if `yv ≠ w`) `Pw`
  sep_step; simp only [List.getElem_cons_zero] at hlenU ⊢; subst hlenU
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hyu_1 ⊢; subst hyu_1
  sep_step; simp only [hrec6] at hγ ⊢; subst hγ
  sep_step from (cCfg, uCfg, G, χ', _, idMap'_2) with hkeep5 hsub5 hpres5
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenV ⊢; subst hlenV
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hyv_1 ⊢; subst hyv_1
  sep_step; simp only [hrec7] at hδ ⊢; subst hδ
  sep_step from (cCfg, uCfg, G, χ', _, idMap'_3) with hkeep6 hsub6 hpres6
  -- Helper to complete Steps 4 & 5 from `Uclean.image UComponent.fan`
  have hfinish_clean : ∀ (U7 : Finset (UComponent ℕ ℕ)) (idMap7 : ℕ → Option (UComponent ℕ ℕ))
      (ds7 : DictState),
      U7 = Uclean.image UComponent.fan →
      (∀ j g, idMap j = some g → g ∈ U7 → idMap7 j = some g) →
      DictPreservesNonPsi ds ds7 →
      (∀ g ∈ U7, fan.edge₁ ∉ g.edges) ∧ (∀ g ∈ U7, fan.edge₂ ∉ g.edges) ∧
      (∀ g ∈ U7, g.colorAt fan.center ≠ some ab.1) ∧
      (∀ g ∈ U7, g.colorAt fan.leaf₁ ≠ some ab.2) ∧
      (∀ g ∈ U7, g.colorAt fan.leaf₂ ≠ some ab.2) ∧
      (∀ j g, g ∈ st.primed → idMap j = some (.fan g) → idMap7 j = some (.fan g)) := by
    intro U7 idMap7 ds7 hU7 hkeep7 _
    subst hU7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨gf, hgf, rfl⟩ := Finset.mem_image.mp hg
      have hgf' := Finset.mem_filter.mp hgf
      have hdisj_e := hsep.2.1 (.fan gf) (Finset.mem_image_of_mem _ hgf'.1)
        (.fan fan) (Finset.mem_image_of_mem _ hfU) (fun h => hgf'.2.1 (UComponent.fan.inj h))
      exact fun hm => Finset.disjoint_left.mp hdisj_e hm (Finset.mem_insert_self _ _)
    · intro g hg
      obtain ⟨gf, hgf, rfl⟩ := Finset.mem_image.mp hg
      have hgf' := Finset.mem_filter.mp hgf
      have hdisj_e := hsep.2.1 (.fan gf) (Finset.mem_image_of_mem _ hgf'.1)
        (.fan fan) (Finset.mem_image_of_mem _ hfU) (fun h => hgf'.2.1 (UComponent.fan.inj h))
      exact fun hm => Finset.disjoint_left.mp hdisj_e hm
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · intro g hg; obtain ⟨gf, hgf, rfl⟩ := Finset.mem_image.mp hg
      exact (Finset.mem_filter.mp hgf).2.2.2.1
    · intro g hg; obtain ⟨gf, hgf, rfl⟩ := Finset.mem_image.mp hg
      exact (Finset.mem_filter.mp hgf).2.2.2.2.1
    · intro g hg; obtain ⟨gf, hgf, rfl⟩ := Finset.mem_image.mp hg
      exact (Finset.mem_filter.mp hgf).2.2.2.2.2
    · intro j g hgP hj
      exact hkeep7 j (.fan g) hj (Finset.mem_image_of_mem _ (hprimed_sub_Uclean hgP))
  sep_step
  · -- Branch `yv = fan.leaf₂`: skip `Pw`
    have hU7_eq := filter_image_fan_clean st.ufans fan ab.1 ab.2 yu yv yw Pu.length Pv.length Pw.length
      (fun g => g ≠ fan ∧ G.IsUFan cCfg.κ χ' g ∧ g.colorAt fan.center ≠ some ab.1 ∧
        g.colorAt fan.leaf₁ ≠ some ab.2 ∧ g.colorAt fan.leaf₂ ≠ some ab.2)
      (fun g hg => primeUFansStepK_uclean_iff hinv hfU hg)
    dsimp only at hU7_eq
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at hU7_eq
    change _ = Uclean.image UComponent.fan at hU7_eq
    have hkeep7 : ∀ j g, idMap j = some g → g ∈ Uclean.image UComponent.fan → idMap'_4 j = some g := by
      intro j g hj hg
      rw [← hU7_eq] at hg
      have hg5 := (Finset.mem_filter.mp hg).1
      have hg4 := (Finset.mem_filter.mp hg5).1
      have hg3 := (Finset.mem_filter.mp hg4).1
      have hg2 := (Finset.mem_filter.mp hg3).1
      have hg1 := (Finset.mem_filter.mp hg2).1
      have hj1 : Function.update idMap id none j = some g := by
        rw [Function.update_apply]
        split_ifs with hjeq
        · subst hjeq; rw [hmap] at hj; cases hj; exact absurd rfl (Finset.mem_erase.mp hg1).1
        · exact hj
      exact hkeep6 j g (hkeep5 j g (hkeep4 j g (hkeep3 j g (hkeep2 j g hj1 hg2) hg3) hg4) hg5) hg
    have hpres7 : DictPreservesNonPsi ds ds_6 :=
      ((((hpres1.trans hpres2).trans hpres3).trans hpres4).trans hpres5).trans hpres6
    obtain ⟨hun1, hun2, hcu, hcv, hcw, hagree_primed⟩ :=
      hfinish_clean (Uclean.image UComponent.fan) idMap'_4 ds_6 rfl hkeep7 hpres7
    rw [hU7_eq]
    sep_step
    refine primeCleanFinish_ose isPriv hInsCommit hPhiIns huv huw hvw hend1 hend2
      hab_ne hα'1 hα'2 hβ'1 hβ'2 hu hv hwv he1_lt he2_lt hw2 hdisj_f' hpres7
      hun1 hun2 hcu hcv hcw hagree_primed (by omega)
  · -- Branch `yv ≠ fan.leaf₂`: also delete `Pw` endpoint
    sep_step; sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenW ⊢; subst hlenW
    sep_step; sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hyw_1 ⊢; subst hyw_1
    sep_step from (cCfg, uCfg, G, χ', _, idMap'_4) with hkeep7_step hsub7 hpres7_step
    have hU7_eq := filter_image_fan_clean st.ufans fan ab.1 ab.2 yu yv yw Pu.length Pv.length Pw.length
      (fun g => g ≠ fan ∧ G.IsUFan cCfg.κ χ' g ∧ g.colorAt fan.center ≠ some ab.1 ∧
        g.colorAt fan.leaf₁ ≠ some ab.2 ∧ g.colorAt fan.leaf₂ ≠ some ab.2)
      (fun g hg => primeUFansStepK_uclean_iff hinv hfU hg)
    dsimp only at hU7_eq
    rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at hU7_eq
    change _ = Uclean.image UComponent.fan at hU7_eq
    have hkeep7 : ∀ j g, idMap j = some g → g ∈ Uclean.image UComponent.fan → idMap'_5 j = some g := by
      intro j g hj hg
      rw [← hU7_eq] at hg
      have hg6 := (Finset.mem_filter.mp hg).1
      have hg5 := (Finset.mem_filter.mp hg6).1
      have hg4 := (Finset.mem_filter.mp hg5).1
      have hg3 := (Finset.mem_filter.mp hg4).1
      have hg2 := (Finset.mem_filter.mp hg3).1
      have hg1 := (Finset.mem_filter.mp hg2).1
      have hj1 : Function.update idMap id none j = some g := by
        rw [Function.update_apply]
        split_ifs with hjeq
        · subst hjeq; rw [hmap] at hj; cases hj; exact absurd rfl (Finset.mem_erase.mp hg1).1
        · exact hj
      exact hkeep7_step j g
        (hkeep6 j g (hkeep5 j g (hkeep4 j g (hkeep3 j g (hkeep2 j g hj1 hg2) hg3) hg4) hg5) hg6) hg
    have hpres7 : DictPreservesNonPsi ds ds_7 :=
      (((((hpres1.trans hpres2).trans hpres3).trans hpres4).trans hpres5).trans hpres6).trans hpres7_step
    obtain ⟨hun1, hun2, hcu, hcv, hcw, hagree_primed⟩ :=
      hfinish_clean (Uclean.image UComponent.fan) idMap'_5 ds_7 rfl hkeep7 hpres7
    rw [hU7_eq]
    refine primeCleanFinish_ose isPriv hInsCommit hPhiIns huv huw hvw hend1 hend2
      hab_ne hα'1 hα'2 hβ'1 hβ'2 hu hv hwv he1_lt he2_lt hw2 hdisj_f' hpres7
      hun1 hun2 hcu hcv hcw hagree_primed (by omega)

end Vizing.Sec8Prog
