module

public import Vizing.Sec3Prog.PathUFModelAdd

/-!
# `PathUF` graph-level procedures: tracked edge addition, AB initialization, one `forLoopStep`, and readout

Builds the graph-level WordRAM procedures on top of `pathUFCoreMod`
(`Vizing/Sec3Prog/PathUFOps.lean`, `PathUFMerge.lean`) and specifies them directly against
`PathUFGraphInv` and `forLoopStep` (`Vizing/Bipartite/Algorithm1.lean`):

* `pathUFAddTrackedEdge`: adds one tracked edge of color bit `cBit ∈ {0, 1}` in `O(log V + 1)`
  steps, updating `χ` to `Function.update χ e (some (colorOfBit α β cBit))`.
* `pathUFInitAB`: initializes `PathUF` from `Assn.free` and inserts all `kAB` initial `{α, β}`
  edges in `O(V + kAB * (log V + 1) + 1)` steps.
* `pathUFForStep`: executes one iteration of `forLoopStep G Δ α β st e` in `O(log V + 1)` steps,
  matching `forLoopStep`'s exact output `(χ, Φ', colored, steps)`.
* `pathUFReadout`: decodes the final colors of all `K` tracked edges into an output array in
  `O(K * (log V + 1) + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Encoding an `Option ℕ` edge color as a WordRAM word (`0` = `none`, `c` = `some c`) -/

/-- Encode `Option ℕ` as `0` for `none` and `c` for `some c`. -/
def optColorWord : Option ℕ → ℕ
  | none => 0
  | some c => c

@[simp] theorem optColorWord_none : optColorWord none = 0 := rfl

@[simp] theorem optColorWord_some (c : ℕ) : optColorWord (some c) = c := rfl

/-! ### Add one tracked edge (`pathUFAddTrackedEdge`) -/

wram_def pathUFAddTrackedEdge (fPar fMerge : ℕ) (ufA, V, ebBase, lu, lv, slot, cBit) {
  p := fPar(ufA, V, lu)
  mem[ebBase + slot] := (cBit + p) % 2 + 1
  r := fMerge(ufA, V, lu, lv, cBit)
  return r
}

/-- Specification of `pathUFAddTrackedEdge` against `PathUFState` and `edgeBase`. -/
def pathUFAddTrackedEdgeSpec : Spec (ℕ × PathUFState × List ℕ) where
  pre := fun (V, st, eb) args =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (lu : ℕ) (lv : ℕ) (slot : ℕ) (cBit : ℕ),
      ⌜args = [ufA, V, ebBase, lu, lv, slot, cBit] ∧
        lu < V ∧ lv < V ∧ slot < eb.length ∧ cBit < 2⌝ *
      pathUF ufA V st * Assn.list ebBase eb
  post := fun (V, st, eb) args res =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (lu : ℕ) (lv : ℕ) (slot : ℕ) (cBit : ℕ) (st' : PathUFState),
      ⌜args = [ufA, V, ebBase, lu, lv, slot, cBit] ∧
        IsPathUFMerge V st lu lv cBit res st'⌝ *
      pathUF ufA V st' * Assn.list ebBase (eb.set slot (xorBit cBit (st.par lu) + 1))

theorem pathUFAddTrackedEdge_meets {w : ℕ} {p : Program} {f fPar fMerge : ℕ} {F₁ F₂ : ℕ → ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFAddTrackedEdge fPar fMerge))
    (hPar : Meets w p fPar (pathUFFindParitySpec.withCost fun x _ => F₁ x.1))
    (hMerge : Meets w p fMerge (pathUFMergeSpec.withCost fun x _ => F₂ x.1)) :
    Meets w p f (pathUFAddTrackedEdgeSpec.withCost fun x _ => F₁ x.1 + F₂ x.1 + 40) := by
  sep_enter ⟨V, st, eb⟩ with hlu hlv hslot hcBit
  sep_words
  have hpar_lt : st.par lu < 2 := hwords_3 lu hlu
  sep_run

theorem pathUFAddTrackedEdge_meetsO {w : ℕ} {p : Program} {f fPar fMerge : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFAddTrackedEdge fPar fMerge))
    (hPar : MeetsO w p fPar pathUFFindParitySpec fun x _ => Nat.log 2 x.1 + 1)
    (hMerge : MeetsO w p fMerge pathUFMergeSpec fun x _ => Nat.log 2 x.1 + 1) :
    MeetsO w p f pathUFAddTrackedEdgeSpec fun x _ => Nat.log 2 x.1 + 1 := by
  obtain ⟨K₁, hK₁⟩ := hPar
  obtain ⟨K₂, hK₂⟩ := hMerge
  exact MeetsO.of_meets
    (pathUFAddTrackedEdge_meets (F₁ := fun V => K₁ * (Nat.log 2 V + 1))
      (F₂ := fun V => K₂ * (Nat.log 2 V + 1)) hw hp hK₁ hK₂)
    ⟨K₁ + K₂ + 40, fun _ => by dsimp only; wr_nlinarith⟩

/-! ### Initialize `PathUF` and load initial `{α, β}` edges (`pathUFInitAB`) -/

wram_def pathUFInitAB (fInit fAdd : ℕ) (ufA, V, ebBase, luBase, lvBase, bitBase, kAB) {
  r := fInit(ufA, V)
  for i in 0 .. kAB {
    lu := mem[luBase + i]
    lv := mem[lvBase + i]
    b := mem[bitBase + i]
    r := fAdd(ufA, V, ebBase, lu, lv, i, b)
  }
  return 0
}

/-- Partial coloring retaining only the first `j` initial `{α, β}`-edges from `χ_mid` and all
non-`{α, β}` edges. -/
def partialABColoring {n m : ℕ} (M : PathUFMap n m) (α β : ℕ) (χ_mid : Fin m → Option ℕ)
    (kAB j : ℕ) (e : Fin m) : Option ℕ :=
  if χ_mid e = some α ∨ χ_mid e = some β then
    if ∃ i : ℕ, ∃ hi : i < M.K, i < min j kAB ∧ M.globE i hi = e then χ_mid e else none
  else χ_mid e

theorem partialABColoring_zero {n m : ℕ} (M : PathUFMap n m) (α β : ℕ) (χ_mid : Fin m → Option ℕ)
    (kAB : ℕ) (e : Fin m) :
    partialABColoring M α β χ_mid kAB 0 e ≠ some α ∧
    partialABColoring M α β χ_mid kAB 0 e ≠ some β := by
  unfold partialABColoring
  by_cases hab : χ_mid e = some α ∨ χ_mid e = some β
  · simp only [hab, ↓reduceIte, Nat.zero_min, Nat.not_lt_zero, false_and, exists_false]
    exact ⟨by simp, by simp⟩
  · push Not at hab
    simp only [hab, or_self, ↓reduceIte]
    exact hab

theorem partialABColoring_isPartial {n m : ℕ} {M : PathUFMap n m} {G : EdgeGraph (Fin n) (Fin m)}
    {Δ α β : ℕ} {χ_mid : Fin m → Option ℕ} (hχ : G.IsPartialColoring Δ χ_mid) (kAB j : ℕ) :
    G.IsPartialColoring Δ (partialABColoring M α β χ_mid kAB j) := by
  refine ⟨fun e he c hc => ?_, fun e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂ => ?_⟩
  · unfold partialABColoring at hc
    split_ifs at hc <;> exact hχ.1 e he c hc
  · have hsub : ∀ e, partialABColoring M α β χ_mid kAB j e = some c → χ_mid e = some c := by
      intro e hc
      unfold partialABColoring at hc
      split_ifs at hc <;> exact hc
    exact hχ.2 e₁ he₁ e₂ he₂ hne hadj c (hsub e₁ hc₁) (hsub e₂ hc₂)

theorem partialABColoring_eq_self {n m : ℕ} {M : PathUFMap n m} {G : EdgeGraph (Fin n) (Fin m)}
    {α β : ℕ} {χ_mid : Fin m → Option ℕ} {kAB : ℕ}
    (hkAB : kAB ≤ M.K)
    (htrack : ∀ e ∈ G.edges, χ_mid e = some α ∨ χ_mid e = some β →
      ∃ i, ∃ hi : i < kAB, M.globE i (lt_of_lt_of_le hi hkAB) = e)
    {e : Fin m} (he : e ∈ G.edges) :
    partialABColoring M α β χ_mid kAB kAB e = χ_mid e := by
  unfold partialABColoring
  by_cases hab : χ_mid e = some α ∨ χ_mid e = some β
  · obtain ⟨i, hi, heq⟩ := htrack e he hab
    have hex : ∃ i, ∃ hi : i < M.K, i < min kAB kAB ∧ M.globE i hi = e :=
      ⟨i, lt_of_lt_of_le hi hkAB, by simp [hi], heq⟩
    simp only [hab, hex, ↓reduceIte]
  · simp only [hab, ↓reduceIte]

theorem partialABColoring_succ {n m : ℕ} {M : PathUFMap n m} {α β : ℕ}
    {χ_mid : Fin m → Option ℕ} {kAB i : ℕ} (hi : i < kAB) (hkAB : kAB ≤ M.K)
    {b : ℕ} (hb : χ_mid (M.globE i (lt_of_lt_of_le hi hkAB)) = some (colorOfBit α β b)) :
    partialABColoring M α β χ_mid kAB (i + 1) =
      Function.update (partialABColoring M α β χ_mid kAB i)
        (M.globE i (lt_of_lt_of_le hi hkAB)) (some (colorOfBit α β b)) := by
  funext e
  have hiK : i < M.K := lt_of_lt_of_le hi hkAB
  by_cases he : e = M.globE i hiK
  · subst he
    rw [Function.update_self]
    unfold partialABColoring
    have hab : χ_mid (M.globE i hiK) = some α ∨ χ_mid (M.globE i hiK) = some β := by
      rw [hb]; unfold colorOfBit; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hex : ∃ j, ∃ hj : j < M.K, j < min (i + 1) kAB ∧ M.globE j hj = M.globE i hiK :=
      ⟨i, hiK, by omega, rfl⟩
    simp only [hab, hex, ↓reduceIte]
    exact hb
  · rw [Function.update_of_ne he]
    unfold partialABColoring
    by_cases hab : χ_mid e = some α ∨ χ_mid e = some β
    · simp only [hab, ↓reduceIte]
      have hiff : (∃ j, ∃ hj : j < M.K, j < min (i + 1) kAB ∧ M.globE j hj = e) ↔
          (∃ j, ∃ hj : j < M.K, j < min i kAB ∧ M.globE j hj = e) := by
        constructor
        · rintro ⟨j, hj, hlt, heq⟩
          refine ⟨j, hj, ?_, heq⟩
          have hji : j ≠ i := fun h => he (by subst h; exact heq.symm)
          omega
        · rintro ⟨j, hj, hlt, heq⟩
          exact ⟨j, hj, by omega, heq⟩
      simp only [hiff]
    · simp only [hab, ↓reduceIte]

/-- Bundled problem data for initializing `PathUF` from `kAB` initial `{α, β}`-edges. -/
structure PathUFInitABData (n m : ℕ) where
  M : PathUFMap n m
  G : EdgeGraph (Fin n) (Fin m)
  Δ : ℕ
  α : ℕ
  β : ℕ
  χ_mid : Fin m → Option ℕ
  kAB : ℕ
  abBits : List ℕ

/-- Precondition for `pathUFInitAB`: the first `kAB` slots of `M` are the `{α, β}`-edges of `χ_mid`
with bits `abBits`. -/
structure PathUFInitABData.Valid {n m : ℕ} (D : PathUFInitABData n m) : Prop where
  matchesGraph : D.M.MatchesGraph D.G
  isPartial : D.G.IsPartialColoring D.Δ D.χ_mid
  hα : D.α ∈ Finset.Icc 1 D.Δ
  hβ : D.β ∈ Finset.Icc 1 D.Δ
  hαβ : D.α ≠ D.β
  hkAB : D.kAB ≤ D.M.K
  hblen : D.abBits.length = D.kAB
  hbits : ∀ i (hi : i < D.kAB), D.abBits.getD i 0 < 2 ∧
    D.χ_mid (D.M.globE i (lt_of_lt_of_le hi hkAB)) =
      some (colorOfBit D.α D.β (D.abBits.getD i 0))
  htrack : ∀ e ∈ D.G.edges, D.χ_mid e = some D.α ∨ D.χ_mid e = some D.β →
    ∃ i, ∃ hi : i < D.kAB, D.M.globE i (lt_of_lt_of_le hi hkAB) = e

/-- Specification of `pathUFInitAB`: builds `pathUF` and `edgeBase` satisfying `PathUFGraphInv`
for `χ_mid` (on `G.edges`) from `Assn.free ufA (7 * M.V)` and `Assn.free ebBase M.K`. -/
def pathUFInitABSpec {n m : ℕ} : Spec (PathUFInitABData n m) where
  pre := fun D args =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (luBase : ℕ) (lvBase : ℕ) (bitBase : ℕ),
      ⌜args = [ufA, D.M.V, ebBase, luBase, lvBase, bitBase, D.kAB] ∧ D.Valid⌝ *
      Assn.free ufA (7 * D.M.V) * Assn.free ebBase D.M.K *
      Assn.list luBase D.M.edgeLU * Assn.list lvBase D.M.edgeLV * Assn.list bitBase D.abBits
  post := fun D args v =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (luBase : ℕ) (lvBase : ℕ) (bitBase : ℕ)
      (st : PathUFState) (eb : List ℕ),
      ⌜args = [ufA, D.M.V, ebBase, luBase, lvBase, bitBase, D.kAB] ∧ v = 0 ∧
        PathUFGraphInv D.M D.G D.Δ D.α D.β (partialABColoring D.M D.α D.β D.χ_mid D.kAB D.kAB) st eb⌝ *
      pathUF ufA D.M.V st * Assn.list ebBase eb *
      Assn.list luBase D.M.edgeLU * Assn.list lvBase D.M.edgeLV * Assn.list bitBase D.abBits

theorem pathUFInitAB_meets {n m : ℕ} {w : ℕ} {p : Program} {f fInit fAdd : ℕ}
    {FInit FAdd : ℕ → ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFInitAB fInit fAdd))
    (hInit : Meets w p fInit (pathUFInitSpec.withCost fun V _ => FInit V))
    (hAdd : Meets w p fAdd (pathUFAddTrackedEdgeSpec.withCost fun x _ => FAdd x.1)) :
    Meets w p f (pathUFInitABSpec (n := n) (m := m) |>.withCost fun D _ =>
      FInit D.M.V + D.kAB * (FAdd D.M.V + 50) + 30) := by
  sep_enter D with hVal
  obtain ⟨hMG, hpart, hα, hβ, hαβ, hkAB, hblen, hbits, htrack⟩ := hVal
  sep_words
  sep_step
  have hinv0 : PathUFGraphInv D.M D.G D.Δ D.α D.β
      (partialABColoring D.M D.α D.β D.χ_mid D.kAB 0) pathUFInitState (List.replicate D.M.K 0) :=
    PathUFGraphInv.init_empty hMG (partialABColoring_isPartial hpart D.kAB 0) hα hβ hαβ
      (fun e _ => partialABColoring_zero D.M D.α D.β D.χ_mid D.kAB e)
  dsimp only [Assn.free]
  sep_for (fun i (s : PathUFState × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[ufA, D.M.V, ebBase, luBase, lvBase, bitBase, D.kAB, s.2.2.1, i, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2],
     i ≤ D.kAB ∧
       PathUFGraphInv D.M D.G D.Δ D.α D.β (partialABColoring D.M D.α D.β D.χ_mid D.kAB i) s.1 s.2.1,
     (D.kAB - i) * (FAdd D.M.V + 38) + 6,
     [pathUF ufA D.M.V s.1, Assn.list ebBase s.2.1,
      Assn.list luBase D.M.edgeLU, Assn.list lvBase D.M.edgeLV, Assn.list bitBase D.abBits]⟩)
    with ⟨st, eb, r_cur, lu_cur, lv_cur, b_cur⟩
  · have hiK : i < D.M.K := lt_of_lt_of_le hhi hkAB
    have hlul : D.M.edgeLU.length = D.M.K := D.M.edgeLU_len
    have hlvl : D.M.edgeLV.length = D.M.K := D.M.edgeLV_len
    have hebl : eb.length = D.M.K := hinv_1.edgeBase_len
    have hlu_eq : D.M.edgeLU[i]'(by wr_omega) = D.M.edgeLU.getD i 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hlv_eq : D.M.edgeLV[i]'(by wr_omega) = D.M.edgeLV.getD i 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hb_eq : D.abBits[i]'(by wr_omega) = D.abBits.getD i 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hlu_lt : D.M.edgeLU[i]'(by wr_omega) < D.M.V := by rw [hlu_eq]; exact D.M.edgeLU_lt i hiK
    have hlv_lt : D.M.edgeLV[i]'(by wr_omega) < D.M.V := by rw [hlv_eq]; exact D.M.edgeLV_lt i hiK
    have hb_spec := hbits i hhi
    have hb_lt : D.abBits[i]'(by wr_omega) < 2 := by rw [hb_eq]; exact hb_spec.1
    sep_run
    -- Preserve `PathUFGraphInv` across adding edge `i`!
    subst hlu hlv hb
    rw [hlu_eq, hlv_eq, hb_eq] at h
    rw [hlu_eq, hb_eq]
    rw [partialABColoring_succ hhi hkAB hb_spec.2]
    have huncol : partialABColoring D.M D.α D.β D.χ_mid D.kAB i (D.M.globE i hiK) = none := by
      unfold partialABColoring
      have hab : D.χ_mid (D.M.globE i hiK) = some D.α ∨ D.χ_mid (D.M.globE i hiK) = some D.β := by
        rw [hb_spec.2]; unfold colorOfBit; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hno : ¬ ∃ j, ∃ hj : j < D.M.K, j < min i D.kAB ∧ D.M.globE j hj = D.M.globE i hiK := by
        rintro ⟨j, hj, hlt, heq⟩
        have := D.M.globE_inj hj hiK heq; omega
      simp only [hab, hno, ↓reduceIte]
    have hmiss_sub : ∀ (v : Fin n) (c : ℕ), c ∈ D.G.miss D.Δ D.χ_mid v →
        c ∈ D.G.miss D.Δ (partialABColoring D.M D.α D.β D.χ_mid D.kAB i) v := by
      intro v c hc
      rw [mem_miss] at hc ⊢
      refine ⟨hc.1, fun e heE hve hce => hc.2 e heE hve ?_⟩
      unfold partialABColoring at hce
      split_ifs at hce <;> exact hce
    have hmiss_end : ∀ (w : Fin n), w ∈ D.G.ends (D.M.globE i hiK) →
        colorOfBit D.α D.β (D.abBits.getD i 0) ∈
          D.G.miss D.Δ (partialABColoring D.M D.α D.β D.χ_mid D.kAB i) w := by
      intro w hwe
      rw [mem_miss]
      refine ⟨Finset.mem_Icc.mp (colorOfBit_mem_Icc hα hβ), fun e heE hwe' hce => ?_⟩
      have hne : e ≠ D.M.globE i hiK := fun heq => by subst heq; rw [huncol] at hce; simp at hce
      have hmid : D.χ_mid e = some (colorOfBit D.α D.β (D.abBits.getD i 0)) := by
        unfold partialABColoring at hce
        split_ifs at hce <;> exact hce
      exact hpart.2 e heE (D.M.globE i hiK) (hMG i hiK).1 hne ⟨w, hwe', hwe⟩ _ hmid hb_spec.2
    exact hinv_1.addEdge hiK hb_spec.1 huncol
      (hmiss_end _ (by rw [(hMG i hiK).2]; exact Sym2.mem_mk_left _ _))
      (hmiss_end _ (by rw [(hMG i hiK).2]; exact Sym2.mem_mk_right _ _))
      h
  · sep_run

theorem pathUFInitAB_meetsO {n m : ℕ} {w : ℕ} {p : Program} {f fInit fAdd : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFInitAB fInit fAdd))
    (hInit : MeetsO w p fInit pathUFInitSpec fun V _ => V + 1)
    (hAdd : MeetsO w p fAdd pathUFAddTrackedEdgeSpec fun x _ => Nat.log 2 x.1 + 1) :
    MeetsO w p f (pathUFInitABSpec (n := n) (m := m)) fun D _ =>
      D.M.V + (D.kAB + 1) * (Nat.log 2 D.M.V + 1) := by
  obtain ⟨K₁, hK₁⟩ := hInit
  obtain ⟨K₂, hK₂⟩ := hAdd
  exact MeetsO.of_meets
    (pathUFInitAB_meets (FInit := fun V => K₁ * (V + 1))
      (FAdd := fun V => K₂ * (Nat.log 2 V + 1)) hw hp hK₁ hK₂)
    ⟨K₁ + K₂ + 80, fun ⟨D, _⟩ => by
      dsimp only
      have hL : 1 ≤ Nat.log 2 D.M.V + 1 := by omega
      have hk1 : D.kAB + 1 ≤ (D.kAB + 1) * (Nat.log 2 D.M.V + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have hk2 : D.kAB * (Nat.log 2 D.M.V + 1) ≤ (D.kAB + 1) * (Nat.log 2 D.M.V + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith⟩

/-! ### One iteration of `forLoopStep` (`pathUFForStep`) -/

wram_def pathUFForStep (fMiss fOther fFlip fAdd : ℕ)
    (ufA, V, ebBase, actBase, incBase, kAB, i, origLU, origLV) {
  mem[actBase + i] := 0
  lu := origLU
  lv := origLV
  mU0 := fMiss(ufA, V, lu, 0)
  mV1 := fMiss(ufA, V, lv, 1)
  if (mU0 == 1) == 0 {
    lu := origLV
    lv := origLU
  } else {
    if (mV1 == 1) == 0 {
      lu := origLV
      lv := origLU
    }
  }
  mV0 := fMiss(ufA, V, lv, 0)
  if mV0 == 1 {
    r := fAdd(ufA, V, ebBase, origLU, origLV, kAB + i, 0)
    return 1
  }
  mU1 := fMiss(ufA, V, lu, 1)
  if mU1 == 1 {
    r := fAdd(ufA, V, ebBase, origLU, origLV, kAB + i, 1)
    return 1
  }
  lz := fOther(ufA, V, lu)
  r := fFlip(ufA, V, lu)
  r := fAdd(ufA, V, ebBase, origLU, origLV, kAB + i, 1)
  blk := mem[incBase + lz]
  if 0 < blk {
    mem[actBase + (blk - 1)] := 0
  }
  return 1
}

/-- State linking the memory arrays of the `for` loop (`act : List ℕ`, `inc : List ℕ`, `ufSt`, `eb`)
to the mathematical `ForLoopState (Fin m)`. -/
structure PathUFForState (n m : ℕ) where
  M : PathUFMap n m
  G : EdgeGraph (Fin n) (Fin m)
  Δ : ℕ
  α : ℕ
  β : ℕ
  Φ₀ : Finset (Fin m)
  χ_mid : Fin m → Option ℕ
  kAB : ℕ
  kPhi : ℕ
  fSt : ForLoopState (Fin m)
  ufSt : PathUFState
  eb : List ℕ
  act : List ℕ
  inc : List ℕ

/-- Invariant linking `PathUFForState` to `ForInv` and `PathUFGraphInv`. -/
structure PathUFForState.Inv {n m : ℕ} (S : PathUFForState n m) : Prop where
  isBip : S.G.toSimpleGraph.IsBipartite
  isMatch : S.G.IsMatching S.Φ₀
  sum_eq : S.kAB + S.kPhi = S.M.K
  forInv : ForInv S.G S.Δ S.Φ₀ S.χ_mid S.α S.β S.fSt
  graphInv : PathUFGraphInv S.M S.G S.Δ S.α S.β S.fSt.χ S.ufSt S.eb
  act_len : S.act.length = S.kPhi
  inc_len : S.inc.length = S.M.V
  phiMem : ∀ j (hj : j < S.kPhi), S.M.globE (S.kAB + j) (by omega) ∈ S.Φ₀
  phiSurj : ∀ e ∈ S.Φ₀, ∃ j, ∃ hj : j < S.kPhi, S.M.globE (S.kAB + j) (by omega) = e
  actIff : ∀ j (hj : j < S.kPhi),
    (S.act.getD j 0 = 1 ↔ S.M.globE (S.kAB + j) (by omega) ∈ S.fSt.Φ') ∧
    S.act.getD j 0 < 2
  incSpec : ∀ x (hx : x < S.M.V),
    (S.inc.getD x 0 = 0 → ∀ j (hj : j < S.kPhi),
      S.M.globV x hx ∉ S.G.ends (S.M.globE (S.kAB + j) (by omega))) ∧
    (∀ b, S.inc.getD x 0 = b + 1 →
      ∃ hb : b < S.kPhi, S.M.globV x hx ∈ S.G.ends (S.M.globE (S.kAB + b) (by omega)))

/-- Specification of `pathUFForStep`: executes the exact transition `forLoopStep G Δ α β S.fSt e`
on active edge `i < S.kPhi`, preserving `PathUFForState.Inv` in `O(log V + 1)` steps. -/
def pathUFForStepSpec {n m : ℕ} : Spec (PathUFForState n m × ℕ) where
  pre := fun (S, i) args =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (actBase : ℕ) (incBase : ℕ),
      ⌜args = [ufA, S.M.V, ebBase, actBase, incBase, S.kAB, i,
        S.M.edgeLU.getD (S.kAB + i) 0, S.M.edgeLV.getD (S.kAB + i) 0] ∧
        S.Inv ∧ i < S.kPhi ∧ S.act.getD i 0 = 1⌝ *
      pathUF ufA S.M.V S.ufSt * Assn.list ebBase S.eb *
      Assn.list actBase S.act * Assn.list incBase S.inc
  post := fun (S, i) args v =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (actBase : ℕ) (incBase : ℕ)
      (ufSt' : PathUFState) (eb' : List ℕ) (act' : List ℕ),
      ⌜args = [ufA, S.M.V, ebBase, actBase, incBase, S.kAB, i,
        S.M.edgeLU.getD (S.kAB + i) 0, S.M.edgeLV.getD (S.kAB + i) 0] ∧
        v = 1 ∧
        (∀ hK : S.kAB + i < S.M.K,
          ({ S with
             fSt := forLoopStep S.G S.Δ S.α S.β S.fSt (S.M.globE (S.kAB + i) hK)
             ufSt := ufSt'
             eb := eb'
             act := act' } : PathUFForState n m).Inv) ∧
        (∀ j < S.kPhi, S.act.getD j 0 = 0 → act'.getD j 0 = 0) ∧
        act'.getD i 0 = 0⌝ *
      pathUF ufA S.M.V ufSt' * Assn.list ebBase eb' *
      Assn.list actBase act' * Assn.list incBase S.inc

/-- Helper proving `act.set i 0` matches `Φ'.erase e` and preserves `Inv` for Cases 1 and 2. -/
private theorem inv_after_direct_color {n m : ℕ} {S : PathUFForState n m}
    {i cBit r : ℕ} {ufSt' : PathUFState}
    (hI : S.Inv) (hi : i < S.kPhi) (hact1 : S.act.getD i 0 = 1) (hcBit : cBit < 2)
    (hK : S.kAB + i < S.M.K)
    (hmu : colorOfBit S.α S.β cBit ∈ S.G.miss S.Δ S.fSt.χ
      (S.M.globV (S.M.edgeLU.getD (S.kAB + i) 0) (S.M.edgeLU_lt _ hK)))
    (hmv : colorOfBit S.α S.β cBit ∈ S.G.miss S.Δ S.fSt.χ
      (S.M.globV (S.M.edgeLV.getD (S.kAB + i) 0) (S.M.edgeLV_lt _ hK)))
    (hmerge : IsPathUFMerge S.M.V S.ufSt (S.M.edgeLU.getD (S.kAB + i) 0)
      (S.M.edgeLV.getD (S.kAB + i) 0) cBit r ufSt')
    (hstep_eq : forLoopStep S.G S.Δ S.α S.β S.fSt (S.M.globE (S.kAB + i) hK) =
      { χ := Function.update S.fSt.χ (S.M.globE (S.kAB + i) hK) (some (colorOfBit S.α S.β cBit))
        Φ' := S.fSt.Φ'.erase (S.M.globE (S.kAB + i) hK)
        colored := insert (S.M.globE (S.kAB + i) hK) S.fSt.colored
        steps := S.fSt.steps + 1 }) :
    ({ S with
       fSt := forLoopStep S.G S.Δ S.α S.β S.fSt (S.M.globE (S.kAB + i) hK)
       ufSt := ufSt'
       eb := S.eb.set (S.kAB + i) (xorBit cBit (S.ufSt.par (S.M.edgeLU.getD (S.kAB + i) 0)) + 1)
       act := S.act.set i 0 } : PathUFForState n m).Inv := by
  obtain ⟨hbip, hmatch, hsum, hFInv, hGInv, hactL, hincL, hphiMem, hphiSurj, hactIff, hincSpec⟩ := hI
  have he_in : S.M.globE (S.kAB + i) hK ∈ S.fSt.Φ' := (hactIff i hi).1.mp hact1
  have huncol : S.fSt.χ (S.M.globE (S.kAB + i) hK) = none := hFInv.Phi'_uncolored _ he_in
  have hFInv' := forLoopStep_preserves_inv hbip hmatch hGInv.hα hGInv.hβ hFInv he_in
  have hGInv' := hGInv.addEdge hK hcBit huncol hmu hmv hmerge
  refine ⟨hbip, hmatch, hsum, hFInv', ?_, by simp [hactL], hincL, hphiMem, hphiSurj, ?_, hincSpec⟩
  · rw [hstep_eq]; exact hGInv'
  · intro j hj
    dsimp only at hj
    dsimp only
    simp only [puf_getD_set, hactL, hstep_eq]
    by_cases hji : j = i
    · subst hji
      simp only [hi, and_self, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
      exact ⟨by simp, by omega⟩
    · simp only [hji, false_and, ↓reduceIte, Finset.mem_erase]
      have hne_e : S.M.globE (S.kAB + j) (by omega) ≠ S.M.globE (S.kAB + i) hK := fun heq =>
        hji (by have := S.M.globE_inj (by omega) hK heq; omega)
      have h1 := hactIff j hj
      exact ⟨⟨fun h => ⟨hne_e, h1.1.mp h⟩, fun h => h1.1.mpr h.2⟩, h1.2⟩

/-- Helper proving Case 3 (flip + color `β` + optional deactivation at `lz`) preserves `Inv`. -/
private theorem inv_after_flip_color {n m : ℕ} {S : PathUFForState n m}
    {i r : ℕ} {lu lv : ℕ} {ufSt' : PathUFState}
    (hI : S.Inv) (hi : i < S.kPhi) (hact1 : S.act.getD i 0 = 1) (hK : S.kAB + i < S.M.K)
    (hlu : lu < S.M.V) (hlv : lv < S.M.V)
    (hpair : (lu = S.M.edgeLU.getD (S.kAB + i) 0 ∧ lv = S.M.edgeLV.getD (S.kAB + i) 0) ∨
             (lu = S.M.edgeLV.getD (S.kAB + i) 0 ∧ lv = S.M.edgeLU.getD (S.kAB + i) 0))
    (hαu : S.α ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV lu hlu))
    (hβv : S.β ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV lv hlv))
    (hnot_αv : S.α ∉ S.G.miss S.Δ S.fSt.χ (S.M.globV lv hlv))
    (hnot_βu : S.β ∉ S.G.miss S.Δ S.fSt.χ (S.M.globV lu hlu))
    (hmerge : IsPathUFMerge S.M.V (pathUFFlipState S.M.V S.ufSt (S.ufSt.S lu))
      (S.M.edgeLU.getD (S.kAB + i) 0) (S.M.edgeLV.getD (S.kAB + i) 0) 1 r ufSt') :
    let lz := pufOtherEnd S.M.V S.ufSt lu
    let blk := S.inc.getD lz 0
    let act' := if 0 < blk then (S.act.set i 0).set (blk - 1) 0 else S.act.set i 0
    let ufFlip := pathUFFlipState S.M.V S.ufSt (S.ufSt.S lu)
    ({ S with
       fSt := forLoopStep S.G S.Δ S.α S.β S.fSt (S.M.globE (S.kAB + i) hK)
       ufSt := ufSt'
       eb := S.eb.set (S.kAB + i) (xorBit 1 (ufFlip.par (S.M.edgeLU.getD (S.kAB + i) 0)) + 1)
       act := act' } : PathUFForState n m).Inv := by
  dsimp only
  obtain ⟨hbip, hmatch, hsum, hFInv, hGInv, hactL, hincL, hphiMem, hphiSurj, hactIff, hincSpec⟩ := hI
  set e := S.M.globE (S.kAB + i) hK
  set origLU := S.M.edgeLU.getD (S.kAB + i) 0
  set origLV := S.M.edgeLV.getD (S.kAB + i) 0
  have he_in : e ∈ S.fSt.Φ' := (hactIff i hi).1.mp hact1
  have huncol : S.fSt.χ e = none := hFInv.Phi'_uncolored e he_in
  have heE : e ∈ S.G.edges := (hGInv.matchesGraph (S.kAB + i) hK).1
  have hends : S.G.ends e = s(S.M.globV lu hlu, S.M.globV lv hlv) := by
    have h0 := (hGInv.matchesGraph (S.kAB + i) hK).2
    rcases hpair with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · rw [h0]; congr 1
      · congr 1; exact hl1.symm
      · congr 1; exact hl2.symm
    · rw [h0, Sym2.eq_swap]; congr 1
      · congr 1; exact hl1.symm
      · congr 1; exact hl2.symm
  have hstep_eq : forLoopStep S.G S.Δ S.α S.β S.fSt e =
      { χ := Function.update (flipPath S.fSt.χ S.α S.β (S.G.maxAltPath S.Δ S.fSt.χ S.α S.β (S.M.globV lu hlu)))
          e (some S.β)
        Φ' := (S.fSt.Φ'.erase e).filter fun e' =>
          S.G.maxAltPathEnd S.Δ S.fSt.χ S.α S.β (S.M.globV lu hlu) ∉ S.G.ends e'
        colored := insert e S.fSt.colored
        steps := S.fSt.steps + 1 } := by
    rw [forLoopStep_eq_of_orient hends hαu hβv]
    simp only [hnot_αv, hnot_βu, and_false, false_and, ↓reduceIte]
  have hFInv' := forLoopStep_preserves_inv hbip hmatch hGInv.hα hGInv.hβ hFInv he_in
  have hGFlip := hGInv.flip hlu (Or.inl hαu)
  set Pu := S.G.maxAltPath S.Δ S.fSt.χ S.α S.β (S.M.globV lu hlu)
  set z := S.G.maxAltPathEnd S.Δ S.fSt.χ S.α S.β (S.M.globV lu hlu)
  have hPu : S.G.IsMaxAltPathFrom S.Δ S.fSt.χ S.α S.β (S.M.globV lu hlu) z Pu :=
    S.G.maxAltPath_spec hGInv.isPartial hGInv.hα hGInv.hβ (Or.inl hαu)
  have hz_ne_v : z ≠ S.M.globV lv hlv := hPu.end_ne_of_isBipartite hbip heE hends hαu hβv
  have hu_ne_v : S.M.globV lu hlu ≠ S.M.globV lv hlv := S.G.ne_of_ends_eq heE hends
  have hβu₁ : S.β ∈ S.G.miss S.Δ (flipPath S.fSt.χ S.α S.β Pu) (S.M.globV lu hlu) :=
    hPu.miss_flipPath_start_mem_right hGInv.isPartial hGInv.hβ hαu
  have hβv₁ : S.β ∈ S.G.miss S.Δ (flipPath S.fSt.χ S.α S.β Pu) (S.M.globV lv hlv) := by
    rw [hPu.miss_flipPath_of_ne hu_ne_v.symm hz_ne_v.symm]; exact hβv
  have huncol₁ : flipPath S.fSt.χ S.α S.β Pu e = none := by
    rw [flipPath_eq_none_iff]; exact huncol
  have hβ_origLU : S.β ∈ S.G.miss S.Δ (flipPath S.fSt.χ S.α S.β Pu)
      (S.M.globV origLU (S.M.edgeLU_lt _ hK)) := by
    rcases hpair with ⟨hl1, _⟩ | ⟨_, hl2⟩
    · have : S.M.globV origLU (S.M.edgeLU_lt _ hK) = S.M.globV lu hlu := by
        simp only [hl1]
      rw [this]; exact hβu₁
    · have : S.M.globV origLU (S.M.edgeLU_lt _ hK) = S.M.globV lv hlv := by
        simp only [hl2]
      rw [this]; exact hβv₁
  have hβ_origLV : S.β ∈ S.G.miss S.Δ (flipPath S.fSt.χ S.α S.β Pu)
      (S.M.globV origLV (S.M.edgeLV_lt _ hK)) := by
    rcases hpair with ⟨_, hl2⟩ | ⟨hl1, _⟩
    · have : S.M.globV origLV (S.M.edgeLV_lt _ hK) = S.M.globV lv hlv := by
        simp only [hl2]
      rw [this]; exact hβv₁
    · have : S.M.globV origLV (S.M.edgeLV_lt _ hK) = S.M.globV lu hlu := by
        simp only [hl1]
      rw [this]; exact hβu₁
  have hGInv' := hGFlip.addEdge hK (by omega : 1 < 2) huncol₁ hβ_origLU hβ_origLV hmerge
  have hlz_lt : pufOtherEnd S.M.V S.ufSt lu < S.M.V := hGInv.otherEnd_lt hlu
  have hz_eq : S.M.globV (pufOtherEnd S.M.V S.ufSt lu) hlz_lt = z :=
    hGInv.otherEnd_eq hlu (Or.inl hαu)
  refine ⟨hbip, hmatch, hsum, hFInv', ?_, by split_ifs <;> simp [hactL], hincL, hphiMem, hphiSurj,
    ?_, hincSpec⟩
  · rw [hstep_eq]; exact hGInv'
  · intro j hj
    dsimp only at hj
    rw [hstep_eq]; dsimp only
    have hne_of_ne : ∀ a b : ℕ, (ha : a < S.kPhi) → (hb : b < S.kPhi) → a ≠ b →
        S.M.globE (S.kAB + a) (by omega) ≠ S.M.globE (S.kAB + b) (by omega) := fun a b ha hb hne heq =>
      hne (by have := S.M.globE_inj (by omega) (by omega) heq; omega)
    by_cases hblk : 0 < S.inc.getD (pufOtherEnd S.M.V S.ufSt lu) 0
    · simp only [hblk, ↓reduceIte]
      set b := S.inc.getD (pufOtherEnd S.M.V S.ufSt lu) 0 - 1
      have hinc_b : S.inc.getD (pufOtherEnd S.M.V S.ufSt lu) 0 = b + 1 := by omega
      obtain ⟨hb_lt, hzb⟩ := (hincSpec _ hlz_lt).2 b hinc_b
      rw [hz_eq] at hzb
      simp only [puf_getD_set, List.length_set, hactL]
      by_cases hjb : j = b
      · subst hjb
        simp only [b, hb_lt, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨by simp, fun ⟨_, hz_not⟩ => absurd hzb hz_not⟩, by omega⟩
      · have hjb' : j ≠ S.inc.getD (pufOtherEnd S.M.V S.ufSt lu) 0 - 1 := hjb
        simp only [hjb', false_and, ↓reduceIte]
        by_cases hji : j = i
        · subst hji
          simp only [hi, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_erase]
          exact ⟨⟨by simp, fun ⟨⟨h, _⟩, _⟩ => absurd rfl h⟩, by omega⟩
        · simp only [hji, false_and, ↓reduceIte, Finset.mem_filter, Finset.mem_erase]
          have hne_i : S.M.globE (S.kAB + j) (by omega) ≠ e := hne_of_ne j i hj hi hji
          have hne_b := hne_of_ne j b hj hb_lt hjb
          have hz_not_j : z ∉ S.G.ends (S.M.globE (S.kAB + j) (by omega)) :=
            hmatch.2 _ (hphiMem b hb_lt) _ (hphiMem j hj) (Ne.symm hne_b) z hzb
          have h1 := hactIff j hj
          exact ⟨⟨fun h => ⟨⟨hne_i, h1.1.mp h⟩, hz_not_j⟩, fun h => h1.1.mpr h.1.2⟩, h1.2⟩
    · have hblk0 : S.inc.getD (pufOtherEnd S.M.V S.ufSt lu) 0 = 0 := by omega
      simp only [hblk, ↓reduceIte, puf_getD_set, hactL]
      by_cases hji : j = i
      · subst hji
        simp only [hi, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_erase]
        exact ⟨⟨by simp, fun ⟨⟨h, _⟩, _⟩ => absurd rfl h⟩, by omega⟩
      · simp only [hji, false_and, ↓reduceIte, Finset.mem_filter, Finset.mem_erase]
        have hne_i : S.M.globE (S.kAB + j) (by omega) ≠ e := hne_of_ne j i hj hi hji
        have hz_not_j : z ∉ S.G.ends (S.M.globE (S.kAB + j) (by omega)) := by
          rw [← hz_eq]; exact (hincSpec _ hlz_lt).1 hblk0 j hj
        have h1 := hactIff j hj
        exact ⟨⟨fun h => ⟨⟨hne_i, h1.1.mp h⟩, hz_not_j⟩, fun h => h1.1.mpr h.1.2⟩, h1.2⟩

theorem pathUFForStep_meets {n m : ℕ} {w : ℕ} {p : Program} {f fMiss fOther fFlip fAdd : ℕ}
    {FMiss FOther FFlip FAdd : ℕ → ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFForStep fMiss fOther fFlip fAdd))
    (hMiss : Meets w p fMiss (pathUFIsMissSpec.withCost fun x _ => FMiss x.1))
    (hOther : Meets w p fOther (pathUFOtherEndSpec.withCost fun x _ => FOther x.1))
    (hFlip : Meets w p fFlip (pathUFFlipSpec.withCost fun x _ => FFlip x.1))
    (hAdd : Meets w p fAdd (pathUFAddTrackedEdgeSpec.withCost fun x _ => FAdd x.1)) :
    Meets w p f (pathUFForStepSpec (n := n) (m := m) |>.withCost fun x _ =>
      4 * FMiss x.1.M.V + FOther x.1.M.V + FFlip x.1.M.V + FAdd x.1.M.V + 180) := by
  sep_enter ⟨S, i⟩ with hInv hi hact1
  sep_words
  have ⟨hbip, hmatch, hsum, hFInv, hGInv, hactL, hincL, hphiMem, hphiSurj, hactIff, hincSpec⟩ := hInv
  have hK : S.kAB + i < S.M.K := by wr_omega
  set origLU := S.M.edgeLU.getD (S.kAB + i) 0
  set origLV := S.M.edgeLV.getD (S.kAB + i) 0
  have horigLU : origLU < S.M.V := S.M.edgeLU_lt (S.kAB + i) hK
  have horigLV : origLV < S.M.V := S.M.edgeLV_lt (S.kAB + i) hK
  have hebl : S.eb.length = S.M.K := hGInv.edgeBase_len
  -- Both `origLU` and `origLV` miss at least one of `{α, β}` because edge `e` is popular!
  have he_in : S.M.globE (S.kAB + i) hK ∈ S.fSt.Φ' := (hactIff i hi).1.mp hact1
  obtain ⟨pu, pv, hpEnds, hpα, hpβ⟩ := hFInv.Phi'_popular _ he_in
  have hpop_orient :
      (S.α ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU) ∧
       S.β ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV)) ∨
      (S.α ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV) ∧
       S.β ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU)) := by
    have h0 := (hGInv.matchesGraph (S.kAB + i) hK).2
    rcases Sym2.eq_iff.mp (h0.symm.trans hpEnds) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact ⟨hpα, hpβ⟩
    · right; rw [h1, h2]; exact ⟨hpα, hpβ⟩
  have hmiss_origLU : S.α ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU) ∨
      S.β ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU) := by
    rcases hpop_orient with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
  have hmiss_origLV : S.α ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV) ∨
      S.β ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV) := by
    rcases hpop_orient with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
  -- Helper to close all 3 branches once `(lu, lv)` is oriented with `α ∈ miss(lu)` and `β ∈ miss(lv)`!
  have hpost_mono_set : ∀ j < S.kPhi, S.act.getD j 0 = 0 → (S.act.set i 0).getD j 0 = 0 := by
    intro j hj h0; rw [puf_getD_set, hactL]; split_ifs
    · rfl
    · exact h0
  have hpost_i_set : (S.act.set i 0).getD i 0 = 0 := by
    rw [puf_getD_set, hactL]; simp [hi]
  sep_step; sep_step; sep_step
  sep_step; sep_step
  sep_step
  · -- `mU0 ≠ 1`: swapped orientation `(origLV, origLU)` has `α ∈ miss(origLV)` and `β ∈ miss(origLU)`!
    have hα_lv : S.α ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV) := by
      rcases hpop_orient with ⟨h1, _⟩ | ⟨h1, _⟩
      · exfalso; have hm := (hGInv.isMiss_iff horigLU (by omega : 0 < 2) hmiss_origLU).mpr h1
        simp [hmU0, hm] at hcond
      · exact h1
    have hβ_lu : S.β ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU) := by
      rcases hpop_orient with ⟨h1, _⟩ | ⟨_, h2⟩
      · exfalso; have hm := (hGInv.isMiss_iff horigLU (by omega : 0 < 2) hmiss_origLU).mpr h1
        simp [hmU0, hm] at hcond
      · exact h2
    have hhends_sw : S.G.ends (S.M.globE (S.kAB + i) hK) =
        s(S.M.globV origLV horigLV, S.M.globV origLU horigLU) :=
      (hGInv.matchesGraph (S.kAB + i) hK).2.trans Sym2.eq_swap
    sep_step; sep_step; sep_step; sep_step; sep_step
    · -- Case 1 (`α` missing at both `origLV` and `origLU`)
      have hα_lu : S.α ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU) := by
        have hm : pufIsMiss S.M.V S.ufSt origLU 0 := by by_contra hn; simp [hmV0, hn] at hcond_1
        exact (hGInv.isMiss_iff horigLU (by omega : 0 < 2) hmiss_origLU).mp hm
      sep_run
      intro _
      exact inv_after_direct_color hInv hi hact1 (by omega : 0 < 2) hK hα_lu hα_lv h (by
        rw [forLoopStep_eq_of_orient hhends_sw hα_lv hβ_lu]; simp [hα_lv, hα_lu])
    · have hnot_α_lu : S.α ∉ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU) := fun h1 => by
        have hm := (hGInv.isMiss_iff horigLU (by omega : 0 < 2) hmiss_origLU).mpr h1
        simp [hmV0, hm] at hcond_1
      sep_step; sep_step; sep_step
      · -- Case 2 (`β` missing at both `origLV` and `origLU`)
        have hβ_lv : S.β ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV) := by
          have hm : pufIsMiss S.M.V S.ufSt origLV 1 := by by_contra hn; simp [hmU1, hn] at hcond_2
          exact (hGInv.isMiss_iff horigLV (by omega : 1 < 2) hmiss_origLV).mp hm
        sep_run
        intro _
        exact inv_after_direct_color hInv hi hact1 (by omega : 1 < 2) hK hβ_lu hβ_lv h (by
          rw [forLoopStep_eq_of_orient hhends_sw hα_lv hβ_lu]; simp [hnot_α_lu, hβ_lv, hβ_lu])
      · -- Case 3 (flip `origLV`, add edge with `β`, deactivate `inc[lz]`)
        have hnot_β_lv : S.β ∉ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV) := fun h1 => by
          have hm := (hGInv.isMiss_iff horigLV (by omega : 1 < 2) hmiss_origLV).mpr h1
          simp [hmU1, hm] at hcond_2
        have hlz_lt : pufOtherEnd S.M.V S.ufSt origLV < S.M.V := hGInv.otherEnd_lt horigLV
        have hblk_lt : 0 < S.inc[pufOtherEnd S.M.V S.ufSt origLV]'(by wr_omega) →
            S.inc[pufOtherEnd S.M.V S.ufSt origLV]'(by wr_omega) - 1 < S.kPhi := fun hpos => by
          have h1 : S.inc.getD (pufOtherEnd S.M.V S.ufSt origLV) 0 =
              (S.inc[pufOtherEnd S.M.V S.ufSt origLV]'(by wr_omega) - 1) + 1 := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]; omega
          exact ((hincSpec _ hlz_lt).2 _ h1).1
        sep_step; sep_step; subst hlz
        sep_run
        · intro _
          have h1 := inv_after_flip_color hInv hi hact1 hK horigLV horigLU
            (Or.inr ⟨rfl, rfl⟩) hα_lv hβ_lu hnot_α_lu hnot_β_lv h
          dsimp only at h1
          rw [List.getD_eq_getElem S.inc 0 (by wr_omega)] at h1
          have hpos : 0 < S.inc[pufOtherEnd S.M.V S.ufSt origLV]'(by wr_omega) := by wr_omega
          simpa [origLU, hblk, hpos] using h1
        · intro j hj h0
          rw [puf_getD_set, List.length_set, hactL]; split_ifs
          · rfl
          · exact hpost_mono_set j hj h0
        · rw [puf_getD_set, List.length_set, hactL]; split_ifs <;> [rfl; exact hpost_i_set]
        · intro _
          have h1 := inv_after_flip_color hInv hi hact1 hK horigLV horigLU
            (Or.inr ⟨rfl, rfl⟩) hα_lv hβ_lu hnot_α_lu hnot_β_lv h
          dsimp only at h1
          rw [List.getD_eq_getElem S.inc 0 (by wr_omega)] at h1
          have hpos : ¬ (0 < S.inc[pufOtherEnd S.M.V S.ufSt origLV]'(by wr_omega)) := by wr_omega
          simpa [origLU, hpos] using h1
  · -- `mU0 = 1`: check `mV1`
    have hα_lu : S.α ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU) := by
      have hm : pufIsMiss S.M.V S.ufSt origLU 0 := by by_contra hn; simp [hmU0, hn] at hcond
      exact (hGInv.isMiss_iff horigLU (by omega : 0 < 2) hmiss_origLU).mp hm
    sep_step
    · -- `mV1 ≠ 1`: swapped orientation `(origLV, origLU)` has `α ∈ miss(origLV)` and `β ∈ miss(origLU)`!
      have hα_lv : S.α ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV) := by
        rcases hpop_orient with ⟨_, h2⟩ | ⟨h1, _⟩
        · exfalso; have hm := (hGInv.isMiss_iff horigLV (by omega : 1 < 2) hmiss_origLV).mpr h2
          simp [hmV1, hm] at hcond_1
        · exact h1
      have hβ_lu : S.β ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU) := by
        rcases hpop_orient with ⟨_, h2⟩ | ⟨_, h2⟩
        · exfalso; have hm := (hGInv.isMiss_iff horigLV (by omega : 1 < 2) hmiss_origLV).mpr h2
          simp [hmV1, hm] at hcond_1
        · exact h2
      have hhends_sw : S.G.ends (S.M.globE (S.kAB + i) hK) =
          s(S.M.globV origLV horigLV, S.M.globV origLU horigLU) :=
        (hGInv.matchesGraph (S.kAB + i) hK).2.trans Sym2.eq_swap
      -- Since `α ∈ miss(origLU)` AND `α ∈ miss(origLV)`, Case 1 ALWAYS fires!
      have hmV0_true : pufIsMiss S.M.V S.ufSt origLU 0 :=
        (hGInv.isMiss_iff horigLU (by omega : 0 < 2) hmiss_origLU).mpr hα_lu
      sep_step; sep_step; sep_step; sep_step; sep_step
      · sep_run
        intro _
        exact inv_after_direct_color hInv hi hact1 (by omega : 0 < 2) hK hα_lu hα_lv h (by
          rw [forLoopStep_eq_of_orient hhends_sw hα_lv hβ_lu]; simp [hα_lv, hα_lu])
      · exfalso; simp [hmV0, hmV0_true] at hcond_2
    · -- `mU0 = 1` and `mV1 = 1`: original orientation `(origLU, origLV)` has `α ∈ miss(origLU)` and `β ∈ miss(origLV)`!
      have hβ_lv : S.β ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV) := by
        have hm : pufIsMiss S.M.V S.ufSt origLV 1 := by by_contra hn; simp [hmV1, hn] at hcond_1
        exact (hGInv.isMiss_iff horigLV (by omega : 1 < 2) hmiss_origLV).mp hm
      have hhends_orig : S.G.ends (S.M.globE (S.kAB + i) hK) =
          s(S.M.globV origLU horigLU, S.M.globV origLV horigLV) :=
        (hGInv.matchesGraph (S.kAB + i) hK).2
      sep_step; sep_step; sep_step
      · -- Case 1 (`α` missing at both `origLU` and `origLV`)
        have hα_lv : S.α ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV) := by
          have hm : pufIsMiss S.M.V S.ufSt origLV 0 := by by_contra hn; simp [hmV0, hn] at hcond_2
          exact (hGInv.isMiss_iff horigLV (by omega : 0 < 2) hmiss_origLV).mp hm
        sep_run
        intro _
        exact inv_after_direct_color hInv hi hact1 (by omega : 0 < 2) hK hα_lu hα_lv h (by
          rw [forLoopStep_eq_of_orient hhends_orig hα_lu hβ_lv]; simp [hα_lu, hα_lv])
      · have hnot_α_lv : S.α ∉ S.G.miss S.Δ S.fSt.χ (S.M.globV origLV horigLV) := fun h1 => by
          have hm := (hGInv.isMiss_iff horigLV (by omega : 0 < 2) hmiss_origLV).mpr h1
          simp [hmV0, hm] at hcond_2
        sep_step; sep_step; sep_step
        · -- Case 2 (`β` missing at both `origLU` and `origLV`)
          have hβ_lu : S.β ∈ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU) := by
            have hm : pufIsMiss S.M.V S.ufSt origLU 1 := by by_contra hn; simp [hmU1, hn] at hcond_3
            exact (hGInv.isMiss_iff horigLU (by omega : 1 < 2) hmiss_origLU).mp hm
          sep_run
          intro _
          exact inv_after_direct_color hInv hi hact1 (by omega : 1 < 2) hK hβ_lu hβ_lv h (by
            rw [forLoopStep_eq_of_orient hhends_orig hα_lu hβ_lv]; simp [hnot_α_lv, hβ_lu, hβ_lv])
        · -- Case 3 (flip `origLU`, add edge with `β`, deactivate `inc[lz]`)
          have hnot_β_lu : S.β ∉ S.G.miss S.Δ S.fSt.χ (S.M.globV origLU horigLU) := fun h1 => by
            have hm := (hGInv.isMiss_iff horigLU (by omega : 1 < 2) hmiss_origLU).mpr h1
            simp [hmU1, hm] at hcond_3
          have hlz_lt : pufOtherEnd S.M.V S.ufSt origLU < S.M.V := hGInv.otherEnd_lt horigLU
          have hblk_lt : 0 < S.inc[pufOtherEnd S.M.V S.ufSt origLU]'(by wr_omega) →
              S.inc[pufOtherEnd S.M.V S.ufSt origLU]'(by wr_omega) - 1 < S.kPhi := fun hpos => by
            have h1 : S.inc.getD (pufOtherEnd S.M.V S.ufSt origLU) 0 =
                (S.inc[pufOtherEnd S.M.V S.ufSt origLU]'(by wr_omega) - 1) + 1 := by
              rw [List.getD_eq_getElem _ _ (by wr_omega)]; omega
            exact ((hincSpec _ hlz_lt).2 _ h1).1
          sep_step; sep_step; subst hlz
          sep_run
          · intro _
            have h1 := inv_after_flip_color hInv hi hact1 hK horigLU horigLV
              (Or.inl ⟨rfl, rfl⟩) hα_lu hβ_lv hnot_α_lv hnot_β_lu h
            dsimp only at h1
            rw [List.getD_eq_getElem S.inc 0 (by wr_omega)] at h1
            have hpos : 0 < S.inc[pufOtherEnd S.M.V S.ufSt origLU]'(by wr_omega) := by wr_omega
            simp only [hpos, ↓reduceIte] at h1
            simpa [origLU, hblk] using h1
          · intro j hj h0
            rw [puf_getD_set, List.length_set, hactL]; split_ifs
            · rfl
            · exact hpost_mono_set j hj h0
          · rw [puf_getD_set, List.length_set, hactL]; split_ifs <;> [rfl; exact hpost_i_set]
          · intro _
            have h1 := inv_after_flip_color hInv hi hact1 hK horigLU horigLV
              (Or.inl ⟨rfl, rfl⟩) hα_lu hβ_lv hnot_α_lv hnot_β_lu h
            dsimp only at h1
            rw [List.getD_eq_getElem S.inc 0 (by wr_omega)] at h1
            have hpos : ¬ (0 < S.inc[pufOtherEnd S.M.V S.ufSt origLU]'(by wr_omega)) := by wr_omega
            simp only [hpos, ↓reduceIte] at h1
            simpa [origLU] using h1

theorem pathUFForStep_meetsO {n m : ℕ} {w : ℕ} {p : Program} {f fMiss fOther fFlip fAdd : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFForStep fMiss fOther fFlip fAdd))
    (hMiss : MeetsO w p fMiss pathUFIsMissSpec fun x _ => Nat.log 2 x.1 + 1)
    (hOther : MeetsO w p fOther pathUFOtherEndSpec fun x _ => Nat.log 2 x.1 + 1)
    (hFlip : MeetsO w p fFlip pathUFFlipSpec fun x _ => Nat.log 2 x.1 + 1)
    (hAdd : MeetsO w p fAdd pathUFAddTrackedEdgeSpec fun x _ => Nat.log 2 x.1 + 1) :
    MeetsO w p f (pathUFForStepSpec (n := n) (m := m)) fun x _ => Nat.log 2 x.1.M.V + 1 := by
  obtain ⟨K₁, hK₁⟩ := hMiss
  obtain ⟨K₂, hK₂⟩ := hOther
  obtain ⟨K₃, hK₃⟩ := hFlip
  obtain ⟨K₄, hK₄⟩ := hAdd
  exact MeetsO.of_meets
    (pathUFForStep_meets (FMiss := fun V => K₁ * (Nat.log 2 V + 1))
      (FOther := fun V => K₂ * (Nat.log 2 V + 1))
      (FFlip := fun V => K₃ * (Nat.log 2 V + 1))
      (FAdd := fun V => K₄ * (Nat.log 2 V + 1)) hw hp hK₁ hK₂ hK₃ hK₄)
    ⟨4 * K₁ + K₂ + K₃ + K₄ + 180, fun _ => by dsimp only; wr_nlinarith⟩

/-! ### Final color readout (`pathUFReadout`) -/

wram_def pathUFReadout (fPar : ℕ) (ufA, V, ebBase, luBase, outBase, K, α, β) {
  for i in 0 .. K {
    b := mem[ebBase + i]
    if b == 0 {
      mem[outBase + i] := 0
    } else {
      lu := mem[luBase + i]
      p := fPar(ufA, V, lu)
      if (b - 1 + p) % 2 == 0 {
        mem[outBase + i] := α
      } else {
        mem[outBase + i] := β
      }
    }
  }
  return 0
}

/-- Expected decoded color words for all `K` tracked edges of `M`. -/
def pathUFDecodedColors {n m : ℕ} (M : PathUFMap n m) (α β : ℕ)
    (st : PathUFState) (eb : List ℕ) : List ℕ :=
  (List.range M.K).map fun i =>
    let b := eb.getD i 0
    if b = 0 then 0 else colorOfBit α β (xorBit (b - 1) (st.par (M.edgeLU.getD i 0)))

@[simp, sep_len] theorem length_pathUFDecodedColors {n m : ℕ} (M : PathUFMap n m) (α β : ℕ)
    (st : PathUFState) (eb : List ℕ) :
    (pathUFDecodedColors M α β st eb).length = M.K := by
  simp [pathUFDecodedColors]

/-- Under `PathUFGraphInv`, `pathUFDecodedColors` recovers `optColorWord (χ (M.globE i hi))`
for every tracked edge slot `i < M.K` (assuming zeroed slots correspond to `none`). -/
theorem pathUFDecodedColors_eq_chi {n m : ℕ} {M : PathUFMap n m} {G : EdgeGraph (Fin n) (Fin m)}
    {Δ α β : ℕ} {χ : Fin m → Option ℕ} {st : PathUFState} {eb : List ℕ}
    (hG : PathUFGraphInv M G Δ α β χ st eb)
    (hzero_none : ∀ i (hi : i < M.K), eb.getD i 0 = 0 → χ (M.globE i hi) = none)
    {i : ℕ} (hi : i < M.K) :
    (pathUFDecodedColors M α β st eb)[i]'(by simp [hi]) = optColorWord (χ (M.globE i hi)) := by
  simp only [pathUFDecodedColors, List.getElem_map, List.getElem_range]
  by_cases h0 : eb.getD i 0 = 0
  · simp only [h0, ↓reduceIte, hzero_none i hi h0, optColorWord_none]
  · simp only [h0, ↓reduceIte, (hG.edge_decode_pos i hi h0).2, optColorWord_some]

/-- Specification of `pathUFReadout`: writes `pathUFDecodedColors` into `outBase` in
`O(M.K * (log M.V + 1) + 1)` steps. -/
def pathUFReadoutSpec {n m : ℕ} : Spec (PathUFMap n m × ℕ × ℕ × PathUFState × List ℕ × List ℕ) where
  pre := fun (M, α, β, st, eb, outOld) args =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (luBase : ℕ) (outBase : ℕ),
      ⌜args = [ufA, M.V, ebBase, luBase, outBase, M.K, α, β] ∧
        eb.length = M.K ∧ outOld.length = M.K ∧ (∀ i < M.K, eb.getD i 0 < 3)⌝ *
      pathUF ufA M.V st * Assn.list ebBase eb * Assn.list luBase M.edgeLU * Assn.list outBase outOld
  post := fun (M, α, β, st, eb, _) args v =>
    ⨆ (ufA : ℕ) (ebBase : ℕ) (luBase : ℕ) (outBase : ℕ),
      ⌜args = [ufA, M.V, ebBase, luBase, outBase, M.K, α, β] ∧ v = 0⌝ *
      pathUF ufA M.V st * Assn.list ebBase eb * Assn.list luBase M.edgeLU *
      Assn.list outBase (pathUFDecodedColors M α β st eb)

theorem pathUFReadout_meets {n m : ℕ} {w : ℕ} {p : Program} {f fPar : ℕ} {FPar : ℕ → ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFReadout fPar))
    (hPar : Meets w p fPar (pathUFFindParitySpec.withCost fun x _ => FPar x.1)) :
    Meets w p f (pathUFReadoutSpec (n := n) (m := m) |>.withCost fun x _ =>
      x.1.K * (FPar x.1.V + 65) + 25) := by
  sep_enter ⟨M, α, β, st, eb, outOld⟩ with hebl houtl hblt
  sep_words
  set target := pathUFDecodedColors M α β st eb
  have htl : target.length = M.K := length_pathUFDecodedColors M α β st eb
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
    ⟨[ufA, M.V, ebBase, luBase, outBase, M.K, α, β, i, t.1, t.2.1, t.2.2],
     i ≤ M.K,
     (M.K - i) * (FPar M.V + 50) + 5,
     [pathUF ufA M.V st, Assn.list ebBase eb, Assn.list luBase M.edgeLU,
      Assn.list outBase (target.take i ++ outOld.drop i)]⟩)
    with ⟨b_cur, lu_cur, p_cur⟩
  · have hlul : M.edgeLU.length = M.K := M.edgeLU_len
    have hlu_eq : M.edgeLU[i]'(by wr_omega) = M.edgeLU.getD i 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hlu_lt : M.edgeLU[i]'(by wr_omega) < M.V := by rw [hlu_eq]; exact M.edgeLU_lt i hhi
    have hb_eq : eb[i]'(by wr_omega) = eb.getD i 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hb_lt : eb[i]'(by wr_omega) < 3 := by rw [hb_eq]; exact hblt i hhi
    have hpar_lt : st.par (M.edgeLU[i]'(by wr_omega)) < 2 := hwords_3 _ hlu_lt
    sep_run
    · have hti : target[i]'(by wr_omega) = 0 := by
        simp only [target, pathUFDecodedColors, List.getElem_map, List.getElem_range]
        rw [← hb_eq]; simp [hcond]
      rw [← hti]; exact WordRAM.Std.set_take_append_drop (by wr_omega) (by wr_omega) (by wr_omega)
    · have hti : target[i]'(by wr_omega) = α := by
        simp only [target, pathUFDecodedColors, List.getElem_map, List.getElem_range]
        rw [← hb_eq, ← hlu_eq, ← hlu]; simp only [hcond, ↓reduceIte, colorOfBit, xorBit, hcond_1]
      rw [← hti]; exact WordRAM.Std.set_take_append_drop (by wr_omega) (by wr_omega) (by wr_omega)
    · have hti : target[i]'(by wr_omega) = β := by
        simp only [target, pathUFDecodedColors, List.getElem_map, List.getElem_range]
        rw [← hb_eq, ← hlu_eq, ← hlu]; simp only [hcond, ↓reduceIte, colorOfBit, xorBit, hcond_1]
      rw [← hti]; exact WordRAM.Std.set_take_append_drop (by wr_omega) (by wr_omega) (by wr_omega)
  · rw [List.take_of_length_le (by wr_omega), List.drop_of_length_le (by wr_omega), List.append_nil]
    sep_run

theorem pathUFReadout_meetsO {n m : ℕ} {w : ℕ} {p : Program} {f fPar : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFReadout fPar))
    (hPar : MeetsO w p fPar pathUFFindParitySpec fun x _ => Nat.log 2 x.1 + 1) :
    MeetsO w p f (pathUFReadoutSpec (n := n) (m := m)) fun x _ =>
      (x.1.K + 1) * (Nat.log 2 x.1.V + 1) := by
  obtain ⟨K₁, hK₁⟩ := hPar
  exact MeetsO.of_meets (pathUFReadout_meets (FPar := fun V => K₁ * (Nat.log 2 V + 1)) hw hp hK₁)
    ⟨K₁ + 90, fun _ => by dsimp only; wr_nlinarith⟩

end Sec3

end Vizing
