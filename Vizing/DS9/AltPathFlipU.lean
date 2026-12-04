module

public import Vizing.DS9.UCompOps
public import Vizing.DS9.AltPathProg

/-!
# Synchronized alternating-path flipping on `(ColoringDS, UCompDS)`

Provides the `UCompDS`-synchronized counterparts of `altPathFlip` and `altPathFlipBuf`
(`Vizing/DS9/AltPathProg.lean`, `Vizing/DS9/AltPathFlip.lean`):

* `altPathFlipBufULoops (fUColSet) (cH, uH, buf, len, c0, c1)`: 2-pass uncolor/recolor helper
  called by `altPathFlipBufU`.
* `altPathFlipBufU (fGet, fLoops) (cH, uH, buf, len, a, b)`: flips a maximal `{a, b}`-alternating
  path stored in `buf[0 .. len - 1]`, updating both `coloringDS` and `uCompDS` in `O(|P| + 1)`
  oracle time (`5200 * |P| + 180`).
* `altPathFlipU (fEdgeOfColor, fOtherEnd, fUColSet) (cH, uH, x0, a, b, outBuf)`: 1-pass
  zero-scratch alternating-path flip from `x0`, updating both `coloringDS` and `uCompDS` in
  `O(|P| + 1)` oracle time (`5200 * |P| + 2750`), writing `(y, |P|)` into `outBuf[0..1]` and
  returning `y = G.maxAltPathEnd cfg.κ χ a b x0`.

Neither procedure requires `G.IsSeparable`, so callers can flip an alternating path first and then
delete damaged u-components via `uFindComponent` + `uDeleteById`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### `altPathFlipBufU`: 2-pass buffer-backed alternating-path flip on `(ColoringDS, UCompDS)` -/

/-- 2-pass uncolor-then-recolor helper for `altPathFlipBufU` once the starting color pair
`(c0, c1)` is known. -/
wram_def altPathFlipBufULoops (fUColSet : ℕ) (cH, uH, buf, len, c0, c1) {
  for i in 0 .. len {
    e := mem[buf + i]
    r := fUColSet(cH, uH, e, 0)
  }
  cur := c1
  nxt := c0
  for j in 0 .. len {
    e := mem[buf + j]
    r := fUColSet(cH, uH, e, cur)
    tmp := cur
    cur := nxt
    nxt := tmp
  }
  return 0
}

/-- Specification of `altPathFlipBufULoops`. -/
def altPathFlipBufULoopsSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b, c₁, c₂) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (buf : ℕ),
      ⌜args = [cH, uH, buf, P.length, c₁, c₂] ∧
        1 ≤ a ∧ a ≤ cCfg.κ ∧ 1 ≤ b ∧ b ≤ cCfg.κ ∧ a ≠ b ∧
        ((c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a)) ∧
        G.IsMaxAltPath cCfg.κ χ a b P ∧ EdgeGraph.AltColors χ c₁ c₂ P ∧
        P.length ≤ bufL.length ∧ bufL.take P.length = P⌝ *
      coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list buf bufL
  post := fun (cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b, c₁, c₂) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (buf : ℕ),
      ⌜args = [cH, uH, buf, P.length, c₁, c₂] ∧ v = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G (flipPath χ a b P) ds' *
      uCompDS w uH cCfg uCfg G (flipPath χ a b P) U idMap ds' * Assn.list buf bufL

theorem altPathFlipBufULoops_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUColSet : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (altPathFlipBufULoops fUColSet))
    (isPriv : ℕ → Bool)
    (hSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((altPathFlipBufULoopsSpec w).withCost fun x _ =>
        5150 * x.2.2.2.2.2.2.2.1.length + 100) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b, c₁, c₂⟩ with
    ha1 ha2 hb1 hb2 hab hc12 hP halt hlen_buf htake_buf
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  obtain ⟨x0, y, hP_from⟩ := hP
  have hnd : P.Nodup := hP_from.1.1.nodup
  obtain ⟨vs, hwalk, _, _, _⟩ := hP_from.1.1
  have hflip_proper : G.IsPartialColoring cCfg.κ (flipPath χ a b P) :=
    hP_from.flipPath_isPartialColoring hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
      (Finset.mem_Icc.mpr ⟨hb1, hb2⟩)
  have hc1_bounds : 1 ≤ c₁ ∧ c₁ ≤ cCfg.κ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hc2_bounds : 1 ≤ c₂ ∧ c₂ ≤ cCfg.κ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hbuf_eq : ∀ (k : ℕ) (hk : k < P.length), bufL[k]'(by omega) = P[k]'hk := by
    intro k hk
    have h1 : (bufL.take P.length)[k]'(by simp; omega) = P[k]'hk := by simp [htake_buf]
    simpa [List.getElem_take] using h1
  have hbuf0 : χ = bufUncolState χ P 0 := by funext e; simp [bufUncolState]
  rw [hbuf0]
  sep_for (fun i (s : DictState × ℕ × ℕ) =>
    ⟨[cH, uH, buf, P.length, c₁, c₂, i, s.2.1, s.2.2, 0, 0, 0, 0],
      s.1,
      i ≤ P.length ∧ DictPreservesNonPhi ds s.1,
      2560 * (P.length - i) + 2580 * P.length + 50,
      [coloringDS w cH cCfg G (bufUncolState χ P i) s.1,
       uCompDS w uH cCfg uCfg G (bufUncolState χ P i) U idMap s.1,
       Assn.list buf bufL]⟩)
    with ⟨ds1, etmp, rtmp⟩
  · have hei_eq : ∀ h, bufL[i]'h = P[i]'hhi := fun _ => hbuf_eq i hhi
    have hei_mem : P[i]'hhi ∈ G.edges := (hwalk.step i hhi).1
    sep_step; simp only [hei_eq]
    sep_step from (cCfg, uCfg, G, bufUncolState χ P i, U, idMap)
    · simp only [↓reduceIte, bufUncolState_step hhi]
    · simp only [↓reduceIte, bufUncolState_step hhi]
    · have hdp1 : DictPreservesNonPhi ds ds1 := by assumption
      have hdp_step : DictPreservesNonPhi ds1 ds_1 := by assumption
      exact hdp1.trans hdp_step
  · have hbridge : bufUncolState χ P P.length = bufRecolState χ a b P 0 := by
      funext e; simp [bufUncolState, bufRecolState]
    rw [hbridge]
    sep_step; sep_step
    sep_for (fun j (s : DictState × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[cH, uH, buf, P.length, c₁, c₂, P.length, s.2.1, s.2.2.1,
          s.2.2.2.1, s.2.2.2.2.1, j, s.2.2.2.2.2],
        s.1,
        j ≤ P.length ∧ DictPreservesNonPhi ds s.1 ∧
          s.2.2.2.1 = (if j % 2 = 0 then c₂ else c₁) ∧
          s.2.2.2.2.1 = (if j % 2 = 0 then c₁ else c₂),
        2560 * (P.length - j) + 20,
        [coloringDS w cH cCfg G (bufRecolState χ a b P j) s.1,
         uCompDS w uH cCfg uCfg G (bufRecolState χ a b P j) U idMap s.1,
         Assn.list buf bufL]⟩)
      with ⟨ds2, etmp2, rtmp2, curV, nxtV, tmpV⟩
    · have hej_eq : ∀ h, bufL[j]'h = P[j]'hhi := fun _ => hbuf_eq j hhi
      have hej_mem : P[j]'hhi ∈ G.edges := (hwalk.step j hhi).1
      have hdp2 : DictPreservesNonPhi ds ds2 := by assumption
      have hcur_eq : curV = (if j % 2 = 0 then c₂ else c₁) := by assumption
      have hnxt_eq : nxtV = (if j % 2 = 0 then c₁ else c₂) := by assumption
      have hcur1 : 1 ≤ curV := by rw [hcur_eq]; split_ifs <;> omega
      have hcur2 : curV ≤ cCfg.κ := by rw [hcur_eq]; split_ifs <;> omega
      have hnone_j : bufRecolState χ a b P j P[j] = none := by
        have hnot_take : P[j]'hhi ∉ P.take j := by
          intro hm; obtain ⟨l, hl, hleq⟩ := List.getElem_of_mem hm
          have hl' : l < j := by simp only [List.length_take] at hl; omega
          have hle' : P[l]'(by omega) = P[j]'hhi := by simpa [List.getElem_take] using hleq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨l, by omega⟩) (a₂ := ⟨j, hhi⟩) hle')
          dsimp at this; omega
        simp [bufRecolState, hnot_take, List.getElem_mem hhi]
      have hstep_j : Function.update (bufRecolState χ a b P j) P[j] (some curV) =
          bufRecolState χ a b P (j + 1) := by
        rw [hcur_eq]; exact bufRecolState_step hc12 halt hhi
      have hmiss_j : 1 ≤ curV → bufRecolState χ a b P j P[j] ≠ some curV →
          ∀ x ∈ G.ends P[j], curV ∈ G.miss cCfg.κ (bufRecolState χ a b P j) x :=
        fun _ _ => miss_of_update_some_proper (hstep_j.symm ▸ bufRecolState_proper hflip_proper (j + 1))
          hej_mem hnone_j
      sep_step; simp only [hej_eq]
      sep_step from (cCfg, uCfg, G, bufRecolState χ a b P j, U, idMap)
      simp only [show curV ≠ 0 by omega, ↓reduceIte, hstep_j]
      have hdp2' : DictPreservesNonPhi ds ds_1 := hdp2.trans (by assumption)
      sep_run
      · rw [hnxt_eq]; by_cases hp : j % 2 = 0
        · have hp1 : (j + 1) % 2 = 1 := by omega
          simp only [hp, hp1, one_ne_zero, ↓reduceIte]
        · have hp1 : (j + 1) % 2 = 0 := by omega
          simp only [hp, hp1, ↓reduceIte]
      · rw [hcur_eq]; by_cases hp : j % 2 = 0
        · have hp1 : (j + 1) % 2 = 1 := by omega
          simp only [hp, hp1, one_ne_zero, ↓reduceIte]
        · have hp1 : (j + 1) % 2 = 0 := by omega
          simp only [hp, hp1, ↓reduceIte]
    · have hfin : bufRecolState χ a b P P.length = flipPath χ a b P := by
        funext e; simp [bufRecolState, flipPath]
        by_cases h : e ∈ P <;> simp [h]
      rw [hfin]
      sep_run

/-- Flip a maximal `{a, b}`-alternating path stored in `buf[0 .. len - 1]`, updating both
`ColoringDS` and `UCompDS`. -/
wram_def altPathFlipBufU (fGet fLoops : ℕ) (cH, uH, buf, len, a, b) {
  if len == 0 {
    return 0
  }
  e0 := mem[buf]
  c0 := fGet(cH, e0)
  if c0 == a {
    c1 := b
  } else {
    c1 := a
  }
  r := fLoops(cH, uH, buf, len, c0, c1)
  return r
}

/-- Specification of `altPathFlipBufU`: flips any maximal `{a, b}`-alternating path `P` stored in
`buf[0 .. len - 1]` in `O(|P| + 1)` oracle time, synchronizing both `coloringDS` and `uCompDS`
and preserving non-`φ'` dictionary entries. -/
def altPathFlipBufUSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (buf : ℕ),
      ⌜args = [cH, uH, buf, P.length, a, b] ∧
        1 ≤ a ∧ a ≤ cCfg.κ ∧ 1 ≤ b ∧ b ≤ cCfg.κ ∧ a ≠ b ∧
        G.IsMaxAltPath cCfg.κ χ a b P ∧
        P.length ≤ bufL.length ∧ bufL.take P.length = P⌝ *
      coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list buf bufL
  post := fun (cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (buf : ℕ),
      ⌜args = [cH, uH, buf, P.length, a, b] ∧ v = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G (flipPath χ a b P) ds' *
      uCompDS w uH cCfg uCfg G (flipPath χ a b P) U idMap ds' * Assn.list buf bufL

theorem altPathFlipBufU_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fGet fLoops : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (altPathFlipBufU fGet fLoops))
    (isPriv : ℕ → Bool)
    (hGet : OMeets (rdictOracle w dp isPriv) w p fGet
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hLoops : OMeets (rdictOracle w dp isPriv) w p fLoops
      ((altPathFlipBufULoopsSpec w).withCost fun x _ =>
        5150 * x.2.2.2.2.2.2.2.1.length + 100)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((altPathFlipBufUSpec w).withCost fun x _ => 5200 * x.2.2.2.2.2.2.2.1.length + 180) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b⟩ with ha1 ha2 hb1 hb2 hab hP hlen_buf htake_buf
  sep_words
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have ⟨x0, y, hP_from⟩ := hP
  obtain ⟨vs, hwalk, _, _, _⟩ := hP_from.1.1
  have hbuf_eq : ∀ (k : ℕ) (hk : k < P.length), bufL[k]'(by omega) = P[k]'hk := by
    intro k hk
    have h1 : (bufL.take P.length)[k]'(by simp; omega) = P[k]'hk := by simp [htake_buf]
    simpa [List.getElem_take] using h1
  sep_step
  · have hnil : P = [] := List.eq_nil_of_length_eq_zero hcond
    rw [hnil, flipPath_nil]
    sep_run
  · have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos : 0 < P.length := by omega
    obtain ⟨c₁, c₂, hc12, halt, _⟩ := isMaxAltPathFrom_start_colors hP_from hne
    have he0_eq : ∀ h, bufL[0]'h = P[0]'hpos := fun _ => hbuf_eq 0 hpos
    have he0_lt : P[0]'hpos < cCfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hpos).1)
    have hc0_eq : χ P[0] = some c₁ := by simpa using halt 0 hpos
    have hc0_getD : (χ P[0]).getD 0 = c₁ := by simp [hc0_eq]
    sep_step; sep_step; simp only [he0_eq]
    sep_step from (cCfg, G, χ, ds) with _ _ hc0_val
    rw [hc0_getD] at hc0_val
    rcases hc0_val.symm with rfl
    sep_step
    · have hcb : b = c₂ := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hcond_1.symm hab
      sep_step; rw [hcb]
      sep_step from (cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b, c₁, c₂)
      sep_step
    · have hca : a = c₂ := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hcond_1
        · rfl
      sep_step; rw [hca]
      sep_step from (cCfg, uCfg, G, χ, U, idMap, bufL, P, a, b, c₁, c₂)
      sep_step

/-! ### `altPathFlipU`: 1-pass zero-scratch alternating-path flip on `(ColoringDS, UCompDS)` -/

/-- 1-pass zero-scratch maximal `{a, b}`-alternating path flip from `x0`, updating both
`ColoringDS` and `UCompDS`, writing `(y, |P|)` to `outBuf[0..1]` and returning `y`. -/
wram_def altPathFlipU (fEdgeOfColor fOtherEnd fUColSet : ℕ) (cH, uH, x0, a, b, outBuf) {
  r := fEdgeOfColor(cH, x0, a)
  if 0 < r {
    prevCol := a
    curCol := b
  } else {
    r := fEdgeOfColor(cH, x0, b)
    prevCol := b
    curCol := a
  }
  if r == 0 {
    mem[outBuf] := x0
    mem[outBuf + 1] := 0
    return x0
  }
  prevE := r - 1
  x := fOtherEnd(cH, prevE, x0)
  dummy := fUColSet(cH, uH, prevE, 0)
  len := 1
  r := fEdgeOfColor(cH, x, curCol)
  while 0 < r {
    eNext := r - 1
    xNext := fOtherEnd(cH, eNext, x)
    dummy := fUColSet(cH, uH, eNext, 0)
    dummy := fUColSet(cH, uH, prevE, curCol)
    prevE := eNext
    x := xNext
    tmp := prevCol
    prevCol := curCol
    curCol := tmp
    len := len + 1
    r := fEdgeOfColor(cH, x, curCol)
  }
  dummy := fUColSet(cH, uH, prevE, curCol)
  mem[outBuf] := x
  mem[outBuf + 1] := len
  return x
}

/-- Specification of `altPathFlipU`: flips `P = G.maxAltPath cCfg.κ χ a b x0` in 1 pass with
zero scratch space, updating both `coloringDS` and `uCompDS`, preserving non-`φ'` dictionary
entries, writing `(G.maxAltPathEnd cCfg.κ χ a b x0, P.length)` into `outBuf[0..1]`, and
returning `G.maxAltPathEnd cCfg.κ χ a b x0`. -/
def altPathFlipUSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, x0, a, b, v0, v1) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, x0, a, b, outBuf] ∧
        x0 < cCfg.n ∧ 1 ≤ a ∧ a ≤ cCfg.κ ∧ 1 ≤ b ∧ b ≤ cCfg.κ ∧ a ≠ b ∧
        (a ∈ G.miss cCfg.κ χ x0 ∨ b ∈ G.miss cCfg.κ χ x0)⌝ *
      coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds *
      (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (cCfg, uCfg, G, χ, U, idMap, x0, a, b, _, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (outBuf : ℕ),
      let P := G.maxAltPath cCfg.κ χ a b x0
      let y := G.maxAltPathEnd cCfg.κ χ a b x0
      ⌜args = [cH, uH, x0, a, b, outBuf] ∧ v = y ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G (flipPath χ a b P) ds' *
      uCompDS w uH cCfg uCfg G (flipPath χ a b P) U idMap ds' *
      (outBuf ↦ y) * (outBuf + 1 ↦ P.length)

/-- Loop invariant for `altPathFlipU`. -/
private structure FlipULoopInv (cCfg : ColoringCfg) (P vs : List ℕ) (ds0 : DictState)
    (c₁ c₂ k prevE xv prevCol curCol rv : ℕ) (dsCur : DictState) : Prop where
  k_ge : 1 ≤ k
  k_le : k ≤ P.length
  prevE_eq : prevE = P.getD (k - 1) 0
  x_eq : xv = vs.getD k 0
  x_lt : xv < cCfg.n
  prevCol_eq : prevCol = if (k - 1) % 2 = 0 then c₁ else c₂
  curCol_eq : curCol = if k % 2 = 0 then c₁ else c₂
  rv_eq : rv = if k < P.length then P.getD k 0 + 1 else 0
  pres : DictPreservesNonPhi ds0 dsCur

/-- Shared continuation proof for `altPathFlipU` when `P ≠ []`. -/
private theorem altPathFlipU_nonempty_body {w : ℕ} {dp : RDictProcs}
    {p : Program} {fEdgeOfColor fOtherEnd fUColSet : ℕ}
    (hw : 15 < 2 ^ w) (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {cH uH x0 a b outBuf v0 v1 c₁ c₂ : ℕ} {ds : DictState} {P vs : List ℕ}
    (hproper : G.IsPartialColoring cCfg.κ χ) (hW : ColoringWordOk w cCfg)
    (hE : G.edges = Finset.range cCfg.m)
    (ha1 : 1 ≤ a) (ha2 : a ≤ cCfg.κ) (hb1 : 1 ≤ b) (hb2 : b ≤ cCfg.κ) (hab : a ≠ b)
    (hP_eq : P = G.maxAltPath cCfg.κ χ a b x0)
    (hP_spec : G.IsMaxAltPathFrom cCfg.κ χ a b x0 (G.maxAltPathEnd cCfg.κ χ a b x0) P)
    (hwalk : G.WalkVertices P vs) (hhead : vs.head? = some x0)
    (hlast : vs.getLast? = some (G.maxAltPathEnd cCfg.κ χ a b x0)) (hvs_nd : vs.Nodup)
    (hP_ne : P ≠ []) (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (halt : EdgeGraph.AltColors χ c₁ c₂ P)
    {z : ℤ} (hz : (5200 * P.length + 2630 : ℤ) ≤ z)
    (hregs : ∀ v ∈ [cH, uH, x0, a, b, outBuf, P[0]'(List.length_pos_iff.mpr hP_ne) + 1,
      c₁, c₂, 0, 0, 0, 0, 0, 0, 0], v < 2 ^ w) :
    let hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    let sTail : Stmt :=
      (Stmt.cond (Expr.bin BinOp.eq (Expr.reg 6) (Expr.const 0))
        (Stmt.store (Expr.reg 5) (Expr.reg 2) ;;
         Stmt.store (Expr.bin BinOp.add (Expr.reg 5) (Expr.const 1)) (Expr.const 0) ;;
         Stmt.ret (Expr.reg 2)) Stmt.nop) ;;
      Stmt.assign 9 (Expr.bin BinOp.sub (Expr.reg 6) (Expr.const 1)) ;;
      Stmt.call 10 fOtherEnd [Expr.reg 0, Expr.reg 9, Expr.reg 2] ;;
      Stmt.call 11 fUColSet [Expr.reg 0, Expr.reg 1, Expr.reg 9, Expr.const 0] ;;
      Stmt.assign 12 (Expr.const 1) ;;
      Stmt.call 6 fEdgeOfColor [Expr.reg 0, Expr.reg 10, Expr.reg 8] ;;
      Stmt.loop (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 6))
        (Stmt.assign 13 (Expr.bin BinOp.sub (Expr.reg 6) (Expr.const 1)) ;;
         Stmt.call 14 fOtherEnd [Expr.reg 0, Expr.reg 13, Expr.reg 10] ;;
         Stmt.call 11 fUColSet [Expr.reg 0, Expr.reg 1, Expr.reg 13, Expr.const 0] ;;
         Stmt.call 11 fUColSet [Expr.reg 0, Expr.reg 1, Expr.reg 9, Expr.reg 8] ;;
         Stmt.assign 9 (Expr.reg 13) ;;
         Stmt.assign 10 (Expr.reg 14) ;;
         Stmt.assign 15 (Expr.reg 7) ;;
         Stmt.assign 7 (Expr.reg 8) ;;
         Stmt.assign 8 (Expr.reg 15) ;;
         Stmt.assign 12 (Expr.bin BinOp.add (Expr.reg 12) (Expr.const 1)) ;;
         Stmt.call 6 fEdgeOfColor [Expr.reg 0, Expr.reg 10, Expr.reg 8]) ;;
      Stmt.call 11 fUColSet [Expr.reg 0, Expr.reg 1, Expr.reg 9, Expr.reg 8] ;;
      Stmt.store (Expr.reg 5) (Expr.reg 10) ;;
      Stmt.store (Expr.bin BinOp.add (Expr.reg 5) (Expr.const 1)) (Expr.reg 12) ;;
      Stmt.ret (Expr.reg 10)
    WordRAM.OSE (rdictOracle w dp isPriv) w p
      ["cH", "uH", "x0", "a", "b", "outBuf", "r", "prevCol", "curCol", "prevE", "x", "dummy", "len",
        "eNext", "xNext", "tmp"]
      [cH, uH, x0, a, b, outBuf, P[0]'hP_pos + 1, c₁, c₂, 0, 0, 0, 0, 0, 0, 0] ds z
      [uCompDS w uH cCfg uCfg G χ U idMap ds, outBuf ↦ v0, outBuf + 1 ↦ v1,
       coloringDS w cH cCfg G χ ds]
      sTail
      (fun o _ ds' =>
        ⨆ (cH_1 : ℕ) (uH_1 : ℕ) (outBuf_1 : ℕ),
          ⌜[cH, uH, x0, a, b, outBuf] = [cH_1, uH_1, x0, a, b, outBuf_1] ∧
            o.value = G.maxAltPathEnd cCfg.κ χ a b x0 ∧ DictPreservesNonPhi ds ds'⌝ *
          coloringDS w cH_1 cCfg G (flipPath χ a b P) ds' *
          uCompDS w uH_1 cCfg uCfg G (flipPath χ a b P) U idMap ds' *
          (outBuf_1 ↦ G.maxAltPathEnd cCfg.κ χ a b x0) * (outBuf_1 + 1 ↦ P.length)) := by
  intro hP_pos sTail
  have hnd : P.Nodup := hP_spec.1.1.nodup
  have hP_len_le : P.length ≤ cCfg.m := isPathFrom_length_le hE hP_spec.1.1
  have hm_lt : cCfg.m < 2 ^ w := hW.m_lt
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; exact hhead
  have he0_mem : P[0]'hP_pos ∈ G.edges := (hwalk.step 0 hP_pos).1
  have he0_lt : P[0]'hP_pos < cCfg.m := Finset.mem_range.mp (hE ▸ he0_mem)
  have hx0_mem : x0 ∈ G.ends P[0] := by
    have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _
  have hc1_bounds : 1 ≤ c₁ ∧ c₁ ≤ cCfg.κ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hc2_bounds : 1 ≤ c₂ ∧ c₂ ≤ cCfg.κ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  dsimp only [sTail]
  sep_step
  sep_step; sep_step
  sep_step from (cCfg, G, χ, ds) with hend0 hx1_lt hx1_ne
  have hx1_eq : x = vs[1]'(by rw [hwalk.length_eq]; omega) := by
    have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; rw [hend0] at hs
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h
    · exact absurd h2 hx1_ne
  have hx1_getD : x = vs.getD 1 0 := by rw [hx1_eq, List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]
  sep_step from (cCfg, uCfg, G, χ, U, idMap)
  have hpres1 : DictPreservesNonPhi ds ds_1 := by assumption
  simp only [↓reduceIte]; rw [← altFlipState_one hP_pos]
  sep_step
  sep_step from (cCfg, G, altFlipState χ a b P 1) with hr1_0 hr1_some
  have hq1 := altFlipState_query_at_k hproper hP_spec hab hc12 hwalk hlast hvs_nd halt le_rfl hP_pos
  have hr1_eq : r = if 1 < P.length then P.getD 1 0 + 1 else 0 := by
    by_cases h1 : 1 < P.length
    · simp only [h1, ↓reduceIte, List.getD_eq_getElem P 0 h1]
      have hq := hq1.1 h1; rw [← hx1_eq] at hq
      exact (hr1_some P[1]).mpr (by simpa using hq)
    · have hlen1 : 1 = P.length := by omega
      simp only [h1, ↓reduceIte]
      have hq := hq1.2 hlen1; rw [← hx1_eq] at hq
      exact hr1_0.mpr (by simpa using hq)
  sep_while
    (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × DictState) =>
      let (k, prevE, xv, prevCol, curCol, rv, dummyV, eNextV, xNextV, tmpV, dsCur) := s
      ⟨[cH, uH, x0, a, b, outBuf, rv, prevCol, curCol, prevE, xv, dummyV, k, eNextV, xNextV, tmpV],
        dsCur,
        FlipULoopInv cCfg P vs ds c₁ c₂ k prevE xv prevCol curCol rv dsCur,
        5200 * (P.length - k) + 2580,
        [outBuf ↦ v0, outBuf + 1 ↦ v1,
         uCompDS w uH cCfg uCfg G (altFlipState χ a b P k) U idMap dsCur,
         coloringDS w cH cCfg G (altFlipState χ a b P k) dsCur]⟩)
    (fun s => P.length - s.1)
    from (1, P[0]'hP_pos, x, c₁, c₂, r, dummy, 0, 0, 0, ds_1)
    with ⟨k, prevE, xv, prevCol, curCol, rv, dummyV, eNextV, xNextV, tmpV, dsCur⟩
  · -- Loop body (`0 < rv`, so `k < P.length`)
    have hinv : FlipULoopInv cCfg P vs ds c₁ c₂ k prevE xv prevCol curCol rv dsCur := by assumption
    have hk_lt : k < P.length := by
      by_contra hge
      have := hinv.rv_eq; simp only [hge, ↓reduceIte] at this; omega
    have hrv_eq : rv = P[k]'hk_lt + 1 := by
      have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte, List.getD_eq_getElem P 0 hk_lt] at this; exact this
    have hprevE_eq : prevE = P[k - 1]'(by omega) := by
      have := hinv.prevE_eq; rwa [List.getD_eq_getElem P 0 (by omega)] at this
    have hxv_eq : xv = vs[k]'(by rw [hwalk.length_eq]; omega) := by
      have := hinv.x_eq; rwa [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
    have hek_mem : P[k]'hk_lt ∈ G.edges := (hwalk.step k hk_lt).1
    have hek_lt : P[k]'hk_lt < cCfg.m := Finset.mem_range.mp (hE ▸ hek_mem)
    have hprevE_mem : prevE ∈ G.edges := hprevE_eq ▸ (hwalk.step (k - 1) (by omega)).1
    have hxv_mem : xv ∈ G.ends P[k] := by
      have hs := (hwalk.step k hk_lt).2; rw [hxv_eq]; exact hs ▸ Sym2.mem_mk_left _ _
    have hcur1 : 1 ≤ curCol := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hcur2 : curCol ≤ cCfg.κ := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hprev1 : 1 ≤ prevCol := by rw [hinv.prevCol_eq]; split_ifs <;> omega
    have hprev2 : prevCol ≤ cCfg.κ := by rw [hinv.prevCol_eq]; split_ifs <;> omega
    have hrv_sub : rv - 1 = P[k]'hk_lt := by omega
    sep_step
    rw [hrv_sub]
    sep_step from (cCfg, G, altFlipState χ a b P k, dsCur) with hendk hxNext_lt hxNext_ne
    have hxNext_eq : xNext = vs[k + 1]'(by rw [hwalk.length_eq]; omega) := by
      have hs := (hwalk.step k hk_lt).2; rw [← hxv_eq, hendk] at hs
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exact absurd h2 hxNext_ne
    have hxNext_getD : xNext = vs.getD (k + 1) 0 := by
      rw [hxNext_eq, List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]
    sep_step from (cCfg, uCfg, G, altFlipState χ a b P k, U, idMap)
    have hpres_a : DictPreservesNonPhi dsCur ds_2 := by assumption
    simp only [↓reduceIte]
    have hcur_k : curCol = if k % 2 = 0 then c₁ else c₂ := hinv.curCol_eq
    have hstep_eq : Function.update (Function.update (altFlipState χ a b P k) P[k] none)
        prevE (some curCol) = altFlipState χ a b P (k + 1) := by
      rw [hprevE_eq, hcur_k]
      exact altFlipState_step hnd hc12 halt hinv.k_ge hk_lt
    have hne_prev : prevE ≠ P[k]'hk_lt := by
      have hk1 := hinv.k_ge
      rw [hprevE_eq]; intro heq
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨k, hk_lt⟩) heq)
      dsimp at this; omega
    have hnone_prev : Function.update (altFlipState χ a b P k) P[k] none prevE = none := by
      rw [Function.update_of_ne hne_prev, hprevE_eq]
      have hc_k : 1 ≤ k ∧ k ≤ P.length := ⟨hinv.k_ge, hinv.k_le⟩
      simp only [altFlipState, hc_k, and_self, ↓reduceDIte, Function.update_self]
    have hnext_proper : G.IsPartialColoring cCfg.κ (altFlipState χ a b P (k + 1)) :=
      altFlipState_proper hproper hP_spec hab (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
        (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) (by omega) (by omega)
    have hmiss_prev : 1 ≤ curCol → Function.update (altFlipState χ a b P k) P[k] none prevE ≠ some curCol →
        ∀ z ∈ G.ends prevE, curCol ∈ G.miss cCfg.κ (Function.update (altFlipState χ a b P k) P[k] none) z :=
      fun _ _ => miss_of_update_some_proper (hstep_eq.symm ▸ hnext_proper) hprevE_mem hnone_prev
    sep_step from (cCfg, uCfg, G, Function.update (altFlipState χ a b P k) P[k] none, U, idMap)
    have hpres_b : DictPreservesNonPhi ds_2 ds_3 := by assumption
    simp only [show curCol ≠ 0 by omega, ↓reduceIte, hstep_eq]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hprev_next : prevCol = if (k + 1) % 2 = 0 then c₁ else c₂ := by
      rw [hinv.prevCol_eq]
      by_cases hp : (k - 1) % 2 = 0
      · have hp1 : (k + 1) % 2 = 0 := by have := hinv.k_ge; omega
        simp only [hp, hp1, ↓reduceIte]
      · have hp1 : (k + 1) % 2 = 1 := by have := hinv.k_ge; omega
        simp only [hp, hp1, one_ne_zero, ↓reduceIte]
    have hq_next := altFlipState_query_at_k hproper hP_spec hab hc12 hwalk hlast hvs_nd halt
      (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ P.length)
    sep_step from (cCfg, G, altFlipState χ a b P (k + 1))
    have hrn0 : r_1 = 0 ↔ prevCol ∈ G.miss cCfg.κ (altFlipState χ a b P (k + 1)) xNext := by assumption
    have hrn1 : ∀ e', r_1 = e' + 1 ↔ e' ∈ G.edges ∧ xNext ∈ G.ends e' ∧
        altFlipState χ a b P (k + 1) e' = some prevCol := by assumption
    have hr_next_eq : r_1 = if k + 1 < P.length then P.getD (k + 1) 0 + 1 else 0 := by
      by_cases h1 : k + 1 < P.length
      · simp only [h1, ↓reduceIte, List.getD_eq_getElem P 0 h1]
        have hq := hq_next.1 h1; rw [← hxNext_eq, ← hprev_next] at hq
        exact (hrn1 P[k + 1]).mpr hq
      · have hlen : k + 1 = P.length := by omega
        simp only [h1, ↓reduceIte]
        have hq := hq_next.2 hlen; rw [← hxNext_eq, ← hprev_next] at hq
        exact hrn0.mpr hq
    exact ⟨by omega, by omega, by simp only [Nat.add_sub_cancel, List.getD_eq_getElem P 0 hk_lt],
      hxNext_getD, hxNext_lt, by simp only [Nat.add_sub_cancel]; exact hinv.curCol_eq,
      hprev_next, hr_next_eq, (hinv.pres.trans hpres_a).trans hpres_b⟩
  · -- Loop exit (`rv = 0`, so `k = P.length`)
    have hinv : FlipULoopInv cCfg P vs ds c₁ c₂ k prevE xv prevCol curCol rv dsCur := by assumption
    have hk_end : k = P.length := by
      by_contra hne_end
      have hlt : k < P.length := by have := hinv.k_le; omega
      have := hinv.rv_eq; simp only [hlt, ↓reduceIte] at this; omega
    have hprevE_eq : prevE = P[P.length - 1]'(by omega) := by
      have := hinv.prevE_eq; rw [hk_end] at this
      rwa [List.getD_eq_getElem P 0 (by omega)] at this
    have hprevE_mem : prevE ∈ G.edges := hprevE_eq ▸ (hwalk.step (P.length - 1) (by omega)).1
    have hxv_eq : xv = G.maxAltPathEnd cCfg.κ χ a b x0 := by
      have := hinv.x_eq; rw [hk_end, List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
      exact this.trans (walkVertices_last hwalk hlast)
    have hcur1 : 1 ≤ curCol := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hcur2 : curCol ≤ cCfg.κ := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hcur_end : curCol = if P.length % 2 = 0 then c₁ else c₂ := by rw [hinv.curCol_eq, hk_end]
    have hfin_eq : Function.update (altFlipState χ a b P k) prevE (some curCol) = flipPath χ a b P := by
      rw [hk_end, hprevE_eq, hcur_end]; exact altFlipState_finish hc12 halt hP_pos
    have hnone_last : altFlipState χ a b P k prevE = none := by
      rw [hk_end, hprevE_eq]
      have hc_l : 1 ≤ P.length ∧ P.length ≤ P.length := ⟨hP_pos, le_rfl⟩
      simp only [altFlipState, hc_l, and_self, ↓reduceDIte, Function.update_self]
    have hflip_proper : G.IsPartialColoring cCfg.κ (flipPath χ a b P) :=
      hP_spec.flipPath_isPartialColoring hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
        (Finset.mem_Icc.mpr ⟨hb1, hb2⟩)
    have hmiss_last : 1 ≤ curCol → altFlipState χ a b P k prevE ≠ some curCol →
        ∀ z ∈ G.ends prevE, curCol ∈ G.miss cCfg.κ (altFlipState χ a b P k) z :=
      fun _ _ => miss_of_update_some_proper (hfin_eq.symm ▸ hflip_proper) hprevE_mem hnone_last
    sep_step from (cCfg, uCfg, G, altFlipState χ a b P k, U, idMap)
    have hpres_fin : DictPreservesNonPhi dsCur ds_2 := by assumption
    simp only [show curCol ≠ 0 by omega, ↓reduceIte, hfin_eq]
    rw [hxv_eq, hk_end]
    sep_run
    exact hinv.pres.trans hpres_fin
  · exact ⟨le_rfl, hP_pos, by simp only [Nat.sub_self, List.getD_eq_getElem P 0 hP_pos],
      hx1_getD, hx1_lt, by simp, by simp, hr1_eq, hpres1⟩

theorem altPathFlipU_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fOtherEnd fUColSet : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (altPathFlipU fEdgeOfColor fOtherEnd fUColSet))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((altPathFlipUSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
        5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, x0, a, b, v0, v1⟩ with hx0 ha1 ha2 hb1 hb2 hab hmiss
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hW : ColoringWordOk w cCfg := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  set P := G.maxAltPath cCfg.κ χ a b x0 with hP_def
  set y := G.maxAltPathEnd cCfg.κ χ a b x0 with hy_def
  have hP_spec : G.IsMaxAltPathFrom cCfg.κ χ a b x0 y P :=
    G.maxAltPath_spec hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩) (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) hmiss
  obtain ⟨vs, hwalk, hhead, hlast, hvs_nd⟩ := hP_spec.1.1
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; exact hhead
  sep_step from (cCfg, G, χ) with hr1_0 hr1_some
  sep_step
  · have ha_not_miss : a ∉ G.miss cCfg.κ χ x0 := fun hm => by have := hr1_0.mpr hm; omega
    have hP_ne : P ≠ [] := fun hnil => ha_not_miss (hP_spec.2.1 hnil).1
    have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    obtain ⟨c₁, c₂, hc12, halt, hc2_miss⟩ := isMaxAltPathFrom_start_colors hP_spec hP_ne
    have hc1_a : c₁ = a ∧ c₂ = b := by
      rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hc2_miss ha_not_miss
    rw [hc1_a.1, hc1_a.2] at halt
    have hr_eq : r = P[0]'hP_pos + 1 :=
      (hr1_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
        by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
        by simpa using halt 0 hP_pos⟩
    sep_step; sep_step; sep_step
    rw [hr_eq]
    refine altPathFlipU_nonempty_body hw isPriv hEdge hOther hSet hproper hW hE
      ha1 ha2 hb1 hb2 hab hP_def hP_spec hwalk hhead hlast hvs_nd hP_ne
      (Or.inl ⟨rfl, rfl⟩) halt ?_ ?_
    · omega
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      have he0_lt : P[0]'hP_pos < cCfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
      have hm_lt : cCfg.m < 2 ^ w := hW.m_lt
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        wr_omega
  · have ha_miss : a ∈ G.miss cCfg.κ χ x0 := hr1_0.mp (by omega)
    sep_step; sep_step from (cCfg, G, χ) with hr2_0 hr2_some
    sep_step; sep_step; sep_step
    by_cases hP_nil : P = []
    · have hb_miss : b ∈ G.miss cCfg.κ χ x0 := (hP_spec.2.1 hP_nil).2
      have hr2_eq0 : r_1 = 0 := hr2_0.mpr hb_miss
      have hy_eq_x0 : x0 = y := by
        have := hP_spec.1.1; rw [hP_nil] at this
        obtain ⟨vs', hw', hh', hl', _⟩ := this
        cases vs' with
        | nil => simp at hh'
        | cons v t =>
          cases t with
          | nil => simp at hh' hl'; exact hh'.symm.trans hl'
          | cons _ _ => have := hw'.length_eq; simp at this
      rw [hr2_eq0]
      sep_step
      rw [hP_nil, flipPath_nil]
      sep_run
    · have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_nil
      obtain ⟨c₁, c₂, hc12, halt, _⟩ := isMaxAltPathFrom_start_colors hP_spec hP_nil
      have hc1_b : c₁ = b ∧ c₂ = a := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso
          have h0 := halt 0 hP_pos; simp at h0
          exact (EdgeGraph.mem_miss.mp ha_miss).2 P[0] (hwalk.step 0 hP_pos).1
            (by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _) h0
        · exact ⟨rfl, rfl⟩
      rw [hc1_b.1, hc1_b.2] at halt
      have hr_eq : r_1 = P[0]'hP_pos + 1 :=
        (hr2_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
          by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
          by simpa using halt 0 hP_pos⟩
      rw [hr_eq]
      refine altPathFlipU_nonempty_body hw isPriv hEdge hOther hSet hproper hW hE
        ha1 ha2 hb1 hb2 hab hP_def hP_spec hwalk hhead hlast hvs_nd hP_nil
        (Or.inr ⟨rfl, rfl⟩) halt ?_ ?_
      · omega
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        have he0_lt : P[0]'hP_pos < cCfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
        have hm_lt : cCfg.m < 2 ^ w := hW.m_lt
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          wr_omega

end Vizing.DS9
