module

public import Vizing.ExtendProg.GraphBridge
public import Vizing.Prob.OTail
public import Vizing.Sec10Prog.WrapUpSpec
public import Vizing.AppCProg.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Callee specifications for simple and multigraph `Extend-To` (Lemmas 10.2 & A.9)

Defines the WordRAM callee hypotheses consumed by `extendToProg` (Lemma 10.2, `logn.tex:64-91`)
and `multiExtendToProg` (Lemma A.9, `vizing-for-multi.tex:98-105`) under the shared
dictionary oracle `rdictOracle w dp isPriv` (`Vizing/DS9/DictOracle.lean`):

1. **Simple-graph callees:**
   - `ConstructUFansProgCfg`, `constructUFansProgOSpec`, `ConstructUFansProgMeets` (Lemma 6.2,
     `Vizing/Sec7Prog/`), with `Δ ≤ cCfg.m` in `pre`.
   - `ColorUFansProgCfg`, `colorUFansProgOSpec`, `ColorUFansProgMeetsTail` (Lemma 10.1,
     `Vizing/Sec8Prog/`), with `Δ ≤ cCfg.m` in `pre`.
2. **Multigraph callees:**
   - `multiConstructUFansProgOSpec`, `MultiConstructUFansProgMeets` (Lemma A.7,
     `Vizing/MultiConstructProg/`), in `PaletteMode.multi` with `κ = Δ + μ`, `Δ ≤ cCfg.m`,
     `1 ≤ μ ≤ Δ`, `∀ u v, G.mult u v ≤ μ`, cleaning all `tag = 2` keys on exit.
   - `multiColorUFansProgOSpec`, `MultiColorUFansProgMeetsTail` (Lemma A.8 / multigraph
     Lemma 10.1, `Vizing/Sec8Prog/`), in `PaletteMode.multi` with `κ = Δ + μ`, `Δ ≤ cCfg.m`.
3. **Unified mode-parametric callee specs** (`ExtendModeOk`, `modeConstructUFansOSpec`,
   `ModeConstructUFansMeets`, `modeColorUFansOSpec`, `ModeColorUFansMeetsTail`) so all internal
   `Extend-To` procedures and proofs are shared verbatim between simple graphs and multigraphs.
4. **Combined `Extend-To` configuration (`ExtendToProgCfg`)**:
   - No compile-time dictionary initialization parameters: `dictH` is passed at run time and the
     static dictionary invariant is `dictCleanInv dictH K` (`Vizing/Sec10Prog/ExtendToSpec.lean`)
     with `16 * m' ≤ K`.
   - Provides `toExtendToGenCfg` (`Vizing/Sec10Prog/WrapUpSpec.lean`), `toMultiExtendToGenCfg`
     (`Vizing/AppCProg/Specs.lean`), `toExtendToCfg`, `wordBound_implies`, and
     `total_alpha_le_two_T0`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Finset Real
open scoped ENNReal BigOperators

namespace Vizing.ExtendProg

/-! ### 1. Mode-aware tag-2 dictionary invariant -/

/-- A callee preserves dictionary keys with tags `2` and `3` (`k.1 % 4 ≥ 2`). Definitionally
identical to `Vizing.Sec8Prog.DictPreservesTagGe2`; kept on `colorUFansProgOSpec.post` and
`multiColorUFansProgOSpec.post` to match the completed `Vizing/Sec8Prog/` discharge
(`ExtendBridge.lean`, `MultiLemmaA8.lean`), while `Extend-To` itself ignores it in `.simple`
mode (relying on `coloringDS`/`uCompDS`'s built-in `dictK` and `SimpleTag2Empty`). -/
def dictPreservesTag23 (ds ds' : DictState) : Prop :=
  ∀ k : ℕ × ℕ, 2 ≤ k.1 % 4 → ds' k = ds k

/-- In `PaletteMode.multi`, no parallel-edge dictionary key (`tag = 2`) is live; in both modes,
neither a color bound (`ds keyDictColors = none`) nor a key bound (`ds keyDictKeys = none`) is
active, so `extendTeardown` can restore `dictCleanInv`. -/
def Tag2EmptyIfMulti (mode : PaletteMode) (ds : DictState) : Prop :=
  (mode = .multi → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none) ∧
  ds keyDictColors = none ∧
  ds keyDictKeys = none

theorem tag2EmptyIfMulti_of_clean {mode : PaletteMode} {dictH K : ℕ} {ds : DictState}
    (h : dictCleanInv dictH K ds) : Tag2EmptyIfMulti mode ds :=
  ⟨fun _ k hk => h.caller_empty k (by omega), h.colors_none, h.keys_none⟩

theorem tag2EmptyIfMulti_of_preservesNonPhi {mode : PaletteMode} {ds ds' : DictState}
    (h : Tag2EmptyIfMulti mode ds) (hpres : DictPreservesNonPhi ds ds') :
    Tag2EmptyIfMulti mode ds' :=
  ⟨fun hm k hk => (hpres k (by omega)).trans (h.1 hm k hk),
   hpres.eq_dictColors.trans h.2.1,
   hpres.eq_dictKeys.trans h.2.2⟩

theorem tag2EmptyIfMulti_of_preservesTag23 {mode : PaletteMode} {ds ds' : DictState}
    (h : Tag2EmptyIfMulti mode ds) (hpres : dictPreservesTag23 ds ds') :
    Tag2EmptyIfMulti mode ds' :=
  ⟨fun hm k hk => (hpres k (by omega)).trans (h.1 hm k hk),
   (hpres keyDictColors (by decide)).trans h.2.1,
   (hpres keyDictKeys (by decide)).trans h.2.2⟩

/-! ### 2. Simple-graph callees: `Construct-U-Fans` (Lemma 6.2) and `Color-U-Fans` (Lemma 10.1) -/

/-- Constant-parameter footprint and cost constants for the `Construct-U-Fans` callee
(`Vizing/Sec7Prog/` / `Vizing/MultiConstructProg/`, Lemmas 6.2 & A.7). All fields are fixed
constants independent of `n`, `m`, `Δ`, `μ`. -/
structure ConstructUFansProgCfg where
  /-- Linear slope of edge-indexed zeroed scratch: `scratchSlope * m' + scratchConst` words. -/
  scratchSlope : ℕ
  /-- Constant term of edge-indexed zeroed scratch. -/
  scratchConst : ℕ
  /-- Number of reusable vertex-indexed zeroed scratch arrays (`vertArrays * n` words). -/
  vertArrays : ℕ
  /-- Deterministic step constant `constCuf ≥ 1`: cost `≤ constCuf * (m' + Δ * λ + 1)`. -/
  constCuf : ℕ
  hConstCuf : 1 ≤ constCuf
  /-- Word-size headroom constants (`wordN * n + wordM * m' + wordConst < 2 ^ w`). -/
  wordN : ℕ
  wordM : ℕ
  wordConst : ℕ

def ConstructUFansProgCfg.edgeScratchSize (cfg : ConstructUFansProgCfg) (m' : ℕ) : ℕ :=
  cfg.scratchSlope * m' + cfg.scratchConst

def ConstructUFansProgCfg.vertScratchSize (cfg : ConstructUFansProgCfg) (n : ℕ) : ℕ :=
  cfg.vertArrays * n

def ConstructUFansProgCfg.wordBound (cfg : ConstructUFansProgCfg) (n m' : ℕ) : ℕ :=
  cfg.wordN * n + cfg.wordM * m' + cfg.wordConst

/-- Separation-logic `OSpec` for the simple-graph `Construct-U-Fans` callee (`Vizing/Sec7Prog/`,
Lemma 6.2): `cufP(cH, uH, Δ, vScr, eScr)` takes `coloringDS` holding a proper partial
`(Δ + 1)`-edge coloring `χ` of a simple graph `G` (with `3 ≤ Δ ≤ cCfg.m`,
`∀ v < cCfg.n, G.deg v ≤ Δ`) and an empty `uCompDS` (`U = ∅`), and produces `(χ₁, U₁)` matching
`ConstructUFansAlgo.spec`, returning `vScr` and `eScr` zeroed. No dictionary frame clause is
needed because `coloringDS`/`uCompDS` directly record `cCfg.dictK` and simple-mode tag-`2`
emptiness. -/
def constructUFansProgOSpec (cfg : ConstructUFansProgCfg) (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, idMap, Δ) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        G.IsSimple ∧
        cCfg.mode = .simple ∧
        cCfg.κ = Δ + 1 ∧
        3 ≤ Δ ∧
        Δ ≤ cCfg.m ∧
        (∀ v < cCfg.n, G.deg v ≤ Δ) ∧
        cfg.wordBound cCfg.n cCfg.m < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ ∅ idMap ds *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)
  post := fun (cCfg, uCfg, G, χ, _, Δ) args _ _ ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ)
      (χ₁ : ℕ → Option ℕ) (U₁ : Finset (UComponent ℕ ℕ))
      (idMap₁ : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        G.IsPartialColoring cCfg.κ χ₁ ∧
        (G.uncolored χ₁).card ≤ (G.uncolored χ).card ∧
        G.IsSeparable cCfg.κ χ₁ U₁ ∧
        IsUFanOnly U₁ ∧
        (ceilDiv (G.uncolored χ).card 18 ≤ (G.uncolored χ).card - (G.uncolored χ₁).card ∨
          ceilDiv (G.uncolored χ).card 18 ≤ U₁.card)⌝ *
      coloringDS w cH cCfg G χ₁ ds' *
      uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds' *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)

/-- Deterministic oracle specification for simple-graph `Construct-U-Fans` (Lemma 6.2): runs in at
most `cfg.constCuf * (m' + Δ * λ + 1)` steps under `rdictOracle w dp isPriv`. -/
def ConstructUFansProgMeets (cfg : ConstructUFansProgCfg) (dp : RDictProcs)
    (isPriv : ℕ → Bool) (w : ℕ) (p : Program) (cufP : ℕ) : Prop :=
  OMeets (rdictOracle w dp isPriv) w p cufP
    ((constructUFansProgOSpec cfg w).withCost fun (_, _, G, χ, _, Δ) _ =>
      cfg.constCuf * (G.edges.card + Δ * (G.uncolored χ).card + 1))

/-- Constant-parameter footprint, coloring fraction, and Lemma 10.1 tail constants for the
`Color-U-Fans` callee (`Vizing/Sec8Prog/`, Lemma 10.1 / Lemma A.8). All fields are fixed constants
independent of `n`, `m`, `Δ`, `μ`. -/
structure ColorUFansProgCfg where
  /-- Linear slope of edge-indexed zeroed scratch: `scratchSlope * m' + scratchConst` words. -/
  scratchSlope : ℕ
  /-- Constant term of edge-indexed zeroed scratch. -/
  scratchConst : ℕ
  /-- Number of reusable vertex-indexed zeroed scratch arrays (`vertArrays * n` words). -/
  vertArrays : ℕ
  /-- Coloring fraction denominator `colorDenom ≥ 1`: colors at least `⌈|U| / colorDenom⌉` edges. -/
  colorDenom : ℕ
  hColorDenom : 1 ≤ colorDenom
  /-- Expected-time linear constant `constUf ≥ 1` (`T₀ = constUf * m'`, tail around `2 * T₀`). -/
  constUf : ℕ
  hConstUf : 1 ≤ constUf
  /-- Word-size headroom constants (`wordN * n + wordM * m' + wordConst < 2 ^ w`). -/
  wordN : ℕ
  wordM : ℕ
  wordConst : ℕ

def ColorUFansProgCfg.edgeScratchSize (cfg : ColorUFansProgCfg) (m' : ℕ) : ℕ :=
  cfg.scratchSlope * m' + cfg.scratchConst

def ColorUFansProgCfg.vertScratchSize (cfg : ColorUFansProgCfg) (n : ℕ) : ℕ :=
  cfg.vertArrays * n

def ColorUFansProgCfg.wordBound (cfg : ColorUFansProgCfg) (n m' : ℕ) : ℕ :=
  cfg.wordN * n + cfg.wordM * m' + cfg.wordConst

/-- Separation-logic `OSpec` for the simple-graph `Color-U-Fans` callee (`Vizing/Sec8Prog/`,
Lemma 10.1): `colP(cH, uH, Δ, vScr, eScr)` takes `coloringDS` holding `χ` (with `3 ≤ Δ ≤ cCfg.m`)
and `uCompDS` holding a nonempty separable collection `U` of u-fans (`IsUFanOnly U`, `1 ≤ U.card`),
and extends `χ` to a subset `C ⊆ G.uncolored χ` of size at least `⌈U.card / cfg.colorDenom⌉`,
returning `vScr` and `eScr` zeroed. No dictionary frame clause is needed because
`coloringDS`/`uCompDS` directly record `cCfg.dictK` and simple-mode tag-`2` emptiness. -/
def colorUFansProgOSpec (cfg : ColorUFansProgCfg) (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, Δ) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        G.IsSimple ∧
        cCfg.mode = .simple ∧
        cCfg.κ = Δ + 1 ∧
        3 ≤ Δ ∧
        Δ ≤ cCfg.m ∧
        (∀ v < cCfg.n, G.deg v ≤ Δ) ∧
        G.IsSeparable cCfg.κ χ U ∧
        IsUFanOnly U ∧
        1 ≤ U.card ∧
        cfg.wordBound cCfg.n cCfg.m < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)
  post := fun (cCfg, uCfg, G, χ, U, _, Δ) args ds _ ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        (∃ C ⊆ G.uncolored χ, G.ExtendsTo cCfg.κ χ χ' C ∧
          ceilDiv U.card cfg.colorDenom ≤ C.card) ∧
        dictPreservesTag23 ds ds'⌝ *
      coloringDS w cH cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' U' idMap' ds' *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)

/-- Exponential-tail oracle specification for simple-graph `Color-U-Fans` (Lemma 10.1,
`logn.tex:29-55`): `Pr[costOfO ≥ (1 + δ) · (2 · cfg.constUf · m')] ≤ exp(-δ · |U| / 100)` under
`rdictOracle w dp isPriv`. -/
def ColorUFansProgMeetsTail (cfg : ColorUFansProgCfg) (dp : RDictProcs)
    (isPriv : ℕ → Bool) (w : ℕ) (p : Program) (colP : ℕ) : Prop :=
  OMeetsTail (rdictOracle w dp isPriv) w p colP (colorUFansProgOSpec cfg w)
    (fun (_, _, G, _, _, _, _) _ _ => 2 * ((cfg.constUf : ℝ) * (G.edges.card : ℝ)))
    (fun (_, _, _, _, U, _, _) _ _ => (U.card : ℝ) / 100)

/-! ### 3. Multigraph callees: Lemma A.7 (`Vizing/MultiConstructProg/`) and Lemma A.8 (`Vizing/Sec8Prog/`) -/

/-- Separation-logic `OSpec` for the multigraph `Construct-U-Fans` callee
(`Vizing/MultiConstructProg/`, Lemma A.7, `vizing-for-multi.tex:80-86`):
`cufP(cH, uH, Δ, vScr, eScr)` takes `coloringDS` in `PaletteMode.multi` holding a partial
`(Δ + μ)`-edge coloring `χ` of any loopless multigraph `G` (with `3 ≤ Δ ≤ cCfg.m`, `1 ≤ μ ≤ Δ`,
`∀ v < cCfg.n, G.deg v ≤ Δ`, `∀ u v, G.mult u v ≤ μ`), empty `uCompDS` (`U = ∅`), and clean
`tag = 2` parallel-edge keys, and produces `(χ₁, U₁)` matching `MultiConstructUFansAlgo.spec`
(with `cufDenom = 18`, matching `multi_lemma_7_16`), cleaning all `tag = 2` keys and preserving
the dictionary capacity `ds (3, 1)` on exit. Note `μ = cCfg.κ - Δ` is stored in `mem[cH + 2]`. -/
def multiConstructUFansProgOSpec (cfg : ConstructUFansProgCfg) (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, idMap, Δ, μ) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        cCfg.mode = .multi ∧
        cCfg.κ = Δ + μ ∧
        3 ≤ Δ ∧
        Δ ≤ cCfg.m ∧
        1 ≤ μ ∧
        μ ≤ Δ ∧
        (∀ v < cCfg.n, G.deg v ≤ Δ) ∧
        (∀ u v, G.mult u v ≤ μ) ∧
        (∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none) ∧
        cfg.wordBound cCfg.n cCfg.m < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ ∅ idMap ds *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)
  post := fun (cCfg, uCfg, G, χ, _, Δ, _) args _ _ ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ)
      (χ₁ : ℕ → Option ℕ) (U₁ : Finset (UComponent ℕ ℕ))
      (idMap₁ : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        G.IsPartialColoring cCfg.κ χ₁ ∧
        (G.uncolored χ₁).card ≤ (G.uncolored χ).card ∧
        G.IsSeparable cCfg.κ χ₁ U₁ ∧
        IsUFanOnly U₁ ∧
        (ceilDiv (G.uncolored χ).card 18 ≤ (G.uncolored χ).card - (G.uncolored χ₁).card ∨
          ceilDiv (G.uncolored χ).card 18 ≤ U₁.card) ∧
        (∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k = none)⌝ *
      coloringDS w cH cCfg G χ₁ ds' *
      uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds' *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)

/-- Deterministic oracle specification for multigraph `Construct-U-Fans` (Lemma A.7,
`vizing-for-multi.tex:80-86`): runs in at most `cfg.constCuf * (m' + Δ * λ + 1)` steps under
`rdictOracle w dp isPriv`. -/
def MultiConstructUFansProgMeets (cfg : ConstructUFansProgCfg) (dp : RDictProcs)
    (isPriv : ℕ → Bool) (w : ℕ) (p : Program) (cufP : ℕ) : Prop :=
  OMeets (rdictOracle w dp isPriv) w p cufP
    ((multiConstructUFansProgOSpec cfg w).withCost fun (_, _, G, χ, _, Δ, _) _ =>
      cfg.constCuf * (G.edges.card + Δ * (G.uncolored χ).card + 1))

/-- Separation-logic `OSpec` for the multigraph `Color-U-Fans` callee (`Vizing/Sec8Prog/`,
Lemma A.8 / multigraph Lemma 10.1, `vizing-for-multi.tex:91-96`):
`colP(cH, uH, Δ, vScr, eScr)` takes `coloringDS` in `PaletteMode.multi` holding a partial
`(Δ + μ)`-edge coloring `χ` of any loopless multigraph `G` (with `2 ≤ Δ ≤ cCfg.m`, `μ ≤ Δ`,
`∀ v < cCfg.n, G.deg v ≤ Δ`) and `uCompDS` holding a nonempty separable collection `U` of u-fans,
and extends `χ` to a subset `C ⊆ G.uncolored χ` of size at least `⌈U.card / cfg.colorDenom⌉`,
returning `vScr` and `eScr` zeroed and leaving tag-`2` dictionary keys untouched. -/
def multiColorUFansProgOSpec (cfg : ColorUFansProgCfg) (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, Δ, μ) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        cCfg.mode = .multi ∧
        cCfg.κ = Δ + μ ∧
        2 ≤ Δ ∧
        Δ ≤ cCfg.m ∧
        μ ≤ Δ ∧
        (∀ v < cCfg.n, G.deg v ≤ Δ) ∧
        G.IsSeparable cCfg.κ χ U ∧
        IsUFanOnly U ∧
        1 ≤ U.card ∧
        cfg.wordBound cCfg.n cCfg.m < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)
  post := fun (cCfg, uCfg, G, χ, U, _, Δ, _) args ds _ ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        (∃ C ⊆ G.uncolored χ, G.ExtendsTo cCfg.κ χ χ' C ∧
          ceilDiv U.card cfg.colorDenom ≤ C.card) ∧
        dictPreservesTag23 ds ds'⌝ *
      coloringDS w cH cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' U' idMap' ds' *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)

/-- Exponential-tail oracle specification for multigraph `Color-U-Fans` (Lemma A.8 / multigraph
Lemma 10.1, `vizing-for-multi.tex:91-96`):
`Pr[costOfO ≥ (1 + δ) · (2 · cfg.constUf · m')] ≤ exp(-δ · |U| / 100)` under
`rdictOracle w dp isPriv`. -/
def MultiColorUFansProgMeetsTail (cfg : ColorUFansProgCfg) (dp : RDictProcs)
    (isPriv : ℕ → Bool) (w : ℕ) (p : Program) (colP : ℕ) : Prop :=
  OMeetsTail (rdictOracle w dp isPriv) w p colP (multiColorUFansProgOSpec cfg w)
    (fun (_, _, G, _, _, _, _, _) _ _ => 2 * ((cfg.constUf : ℝ) * (G.edges.card : ℝ)))
    (fun (_, _, _, _, U, _, _, _) _ _ => (U.card : ℝ) / 100)

/-! ### 4. Unified mode-parametric internal callee specs (shared by simple & multigraph proofs) -/

/-- Graph/palette side condition shared across simple-graph (`.simple`, `κ = Δ + 1`) and
multigraph (`.multi`, `κ = Δ + μ`) `Extend-To` calls. -/
def ExtendModeOk (mode : PaletteMode) (G : EdgeGraph ℕ ℕ) (n m κ Δ μ : ℕ) : Prop :=
  match mode with
  | .simple =>
      G.IsSimple ∧ κ = Δ + 1 ∧ μ = 1 ∧ 3 ≤ Δ ∧ Δ ≤ m ∧ ∀ v < n, G.deg v ≤ Δ
  | .multi =>
      κ = Δ + μ ∧ 3 ≤ Δ ∧ Δ ≤ m ∧ 1 ≤ μ ∧ μ ≤ Δ ∧
        (∀ v < n, G.deg v ≤ Δ) ∧ (∀ u v, G.mult u v ≤ μ)

theorem ExtendModeOk.bounds {mode : PaletteMode} {G : EdgeGraph ℕ ℕ} {n m κ Δ μ : ℕ}
    (h : ExtendModeOk mode G n m κ Δ μ) :
    3 ≤ Δ ∧ Δ ≤ m ∧ 1 ≤ κ ∧ κ ≤ 2 * Δ ∧ κ ≤ 2 * m ∧ (∀ v < n, G.deg v ≤ Δ) := by
  cases mode with
  | simple =>
    rcases h with ⟨_, hκ, _, hΔ3, hΔm, hdeg⟩
    exact ⟨hΔ3, hΔm, by omega, by omega, by omega, hdeg⟩
  | multi =>
    rcases h with ⟨hκ, hΔ3, hΔm, hμ1, hμΔ, hdeg, _⟩
    exact ⟨hΔ3, hΔm, by omega, by omega, by omega, hdeg⟩

/-- Unified mode-parametric `OSpec` for `Construct-U-Fans` (Lemma 6.2 / Lemma A.7). -/
def modeConstructUFansOSpec (mode : PaletteMode) (cfg : ConstructUFansProgCfg) (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, idMap, Δ, μ) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        cCfg.mode = mode ∧
        ExtendModeOk mode G cCfg.n cCfg.m cCfg.κ Δ μ ∧
        Tag2EmptyIfMulti mode ds ∧
        cfg.wordBound cCfg.n cCfg.m < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ ∅ idMap ds *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)
  post := fun (cCfg, uCfg, G, χ, _, Δ, _) args _ _ ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ)
      (χ₁ : ℕ → Option ℕ) (U₁ : Finset (UComponent ℕ ℕ))
      (idMap₁ : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        G.IsPartialColoring cCfg.κ χ₁ ∧
        (G.uncolored χ₁).card ≤ (G.uncolored χ).card ∧
        G.IsSeparable cCfg.κ χ₁ U₁ ∧
        IsUFanOnly U₁ ∧
        (ceilDiv (G.uncolored χ).card 18 ≤ (G.uncolored χ).card - (G.uncolored χ₁).card ∨
          ceilDiv (G.uncolored χ).card 18 ≤ U₁.card) ∧
        Tag2EmptyIfMulti mode ds'⌝ *
      coloringDS w cH cCfg G χ₁ ds' *
      uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds' *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)

def ModeConstructUFansMeets (mode : PaletteMode) (cfg : ConstructUFansProgCfg) (dp : RDictProcs)
    (isPriv : ℕ → Bool) (w : ℕ) (p : Program) (cufP : ℕ) : Prop :=
  OMeets (rdictOracle w dp isPriv) w p cufP
    ((modeConstructUFansOSpec mode cfg w).withCost fun (_, _, G, χ, _, Δ, _) _ =>
      cfg.constCuf * (G.edges.card + Δ * (G.uncolored χ).card + 1))

/-- Unified mode-parametric `OSpec` for `Color-U-Fans` (Lemma 10.1 / Lemma A.8). -/
def modeColorUFansOSpec (mode : PaletteMode) (cfg : ColorUFansProgCfg) (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, Δ, μ) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        cCfg.mode = mode ∧
        ExtendModeOk mode G cCfg.n cCfg.m cCfg.κ Δ μ ∧
        G.IsSeparable cCfg.κ χ U ∧
        IsUFanOnly U ∧
        1 ≤ U.card ∧
        cfg.wordBound cCfg.n cCfg.m < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)
  post := fun (cCfg, uCfg, G, χ, U, _, Δ, _) args ds _ ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, Δ, vScrP, eScrP] ∧
        (∃ C ⊆ G.uncolored χ, G.ExtendsTo cCfg.κ χ χ' C ∧
          ceilDiv U.card cfg.colorDenom ≤ C.card) ∧
        dictPreservesTag23 ds ds'⌝ *
      coloringDS w cH cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' U' idMap' ds' *
      Assn.free vScrP (cfg.vertScratchSize cCfg.n) *
      Assn.free eScrP (cfg.edgeScratchSize cCfg.m)

def ModeColorUFansMeetsTail (mode : PaletteMode) (cfg : ColorUFansProgCfg) (dp : RDictProcs)
    (isPriv : ℕ → Bool) (w : ℕ) (p : Program) (colP : ℕ) : Prop :=
  OMeetsTail (rdictOracle w dp isPriv) w p colP (modeColorUFansOSpec mode cfg w)
    (fun (_, _, G, _, _, _, _, _) _ _ => 2 * ((cfg.constUf : ℝ) * (G.edges.card : ℝ)))
    (fun (_, _, _, _, U, _, _, _) _ _ => (U.card : ℝ) / 100)

private theorem omeets_reindex {σ α β : Type} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}
    {S : OSpec σ α} (g : β → α) (hS : OMeets O w p f S) :
    OMeets O w p f ⟨fun y args ds => S.pre (g y) args ds,
      fun y args ds v ds' => S.post (g y) args ds v ds'⟩ := by
  unfold OMeets at hS ⊢
  cases hO : O.call f with
  | some fn =>
    simp only [hO] at hS ⊢
    intro y; exact hS (g y)
  | none =>
    simp only [hO] at hS ⊢
    obtain ⟨body, hproc, htri⟩ := hS
    exact ⟨body, hproc, fun y args ds => htri (g y) args ds⟩

private theorem omeetsTail_reindex {σ α β : Type} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}
    {S : OSpec σ α} {a b : α → List ℕ → σ → ℝ} (g : β → α)
    (hS : OMeetsTail O w p f S a b) :
    OMeetsTail O w p f
      ⟨fun y args ds => S.pre (g y) args ds,
       fun y args ds v ds' => S.post (g y) args ds v ds'⟩
      (fun y args ds => a (g y) args ds)
      (fun y args ds => b (g y) args ds) := by
  unfold OMeetsTail at hS ⊢
  cases hO : O.call f with
  | some fn =>
    simp only [hO] at hS ⊢
    intro y; exact hS (g y)
  | none =>
    simp only [hO] at hS ⊢
    obtain ⟨body, hproc, htri⟩ := hS
    exact ⟨body, hproc, fun y args ds => htri (g y) args ds⟩

theorem ConstructUFansProgMeets.toMode {cfg : ConstructUFansProgCfg} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {w : ℕ} {p : Program} {cufP : ℕ}
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (h : ConstructUFansProgMeets cfg dp isPriv w p cufP) :
    ModeConstructUFansMeets .simple cfg dp isPriv w p cufP := by
  have hre := OMeets.rdictOracle_preserves_keys_none hkb
    (OMeets.rdictOracle_preserves_colors_none hcb (omeets_reindex
      (fun (x : ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
          (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ) => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1)) h))
  refine hre.conseq (fun ⟨cCfg, uCfg, G, χ, idMap, Δ, μ⟩ args ds => ?_)
    (fun ⟨cCfg, uCfg, G, χ, idMap, Δ, μ⟩ args ds v ds' => ?_)
  · dsimp only [OSpec.withCost, modeConstructUFansOSpec, constructUFansProgOSpec]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Assn.iSup_mul, Assn.mul_iSup]
    refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
      Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP => ?_
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP ?_)))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hmode, hOk, htag2, hwb⟩ => ?_
    rcases hOk with ⟨hsimp, hκ, _, hΔ3, hΔm, hdeg⟩
    exact Assn.le_pure_mul htag2.2.2
      (Assn.le_pure_mul htag2.2.1
        (Assn.le_pure_mul ⟨hargs, hsimp, hmode, hκ, hΔ3, hΔm, hdeg, hwb⟩ le_rfl))
  · dsimp only [OSpec.withCost, modeConstructUFansOSpec, constructUFansProgOSpec]
    refine Assn.pure_mul_le.mpr fun hkeys' => ?_
    refine Assn.pure_mul_le.mpr fun hcol' => ?_
    refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
      Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP =>
      Assn.iSup_le_iff'.mpr fun χ₁ => Assn.iSup_le_iff'.mpr fun U₁ =>
      Assn.iSup_le_iff'.mpr fun idMap₁ => ?_
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP
      (Assn.le_iSup_of χ₁ (Assn.le_iSup_of U₁ (Assn.le_iSup_of idMap₁ ?_))))))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hpart, hle, hsep, huf, hdisj⟩ => ?_
    exact Assn.le_pure_mul ⟨hargs, hpart, hle, hsep, huf, hdisj,
      ⟨fun h => absurd h (by decide), hcol', hkeys'⟩⟩ le_rfl

theorem MultiConstructUFansProgMeets.toMode {cfg : ConstructUFansProgCfg} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {w : ℕ} {p : Program} {cufP : ℕ}
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (h : MultiConstructUFansProgMeets cfg dp isPriv w p cufP) :
    ModeConstructUFansMeets .multi cfg dp isPriv w p cufP := by
  have h' := OMeets.rdictOracle_preserves_keys_none hkb
    (OMeets.rdictOracle_preserves_colors_none hcb h)
  refine h'.conseq (fun ⟨cCfg, uCfg, G, χ, idMap, Δ, μ⟩ args ds => ?_)
    (fun ⟨cCfg, uCfg, G, χ, idMap, Δ, μ⟩ args ds v ds' => ?_)
  · dsimp only [OSpec.withCost, modeConstructUFansOSpec, multiConstructUFansProgOSpec]
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Assn.iSup_mul, Assn.mul_iSup]
    refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
      Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP => ?_
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP ?_)))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hmode, hOk, htag2, hwb⟩ => ?_
    rcases hOk with ⟨hκ, hΔ3, hΔm, hμ1, hμΔ, hdeg, hmult⟩
    exact Assn.le_pure_mul htag2.2.2
      (Assn.le_pure_mul htag2.2.1
        (Assn.le_pure_mul ⟨hargs, hmode, hκ, hΔ3, hΔm, hμ1, hμΔ, hdeg, hmult, htag2.1 rfl, hwb⟩ le_rfl))
  · dsimp only [OSpec.withCost, modeConstructUFansOSpec, multiConstructUFansProgOSpec]
    refine Assn.pure_mul_le.mpr fun hkeys' => ?_
    refine Assn.pure_mul_le.mpr fun hcol' => ?_
    refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
      Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP =>
      Assn.iSup_le_iff'.mpr fun χ₁ => Assn.iSup_le_iff'.mpr fun U₁ =>
      Assn.iSup_le_iff'.mpr fun idMap₁ => ?_
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP
      (Assn.le_iSup_of χ₁ (Assn.le_iSup_of U₁ (Assn.le_iSup_of idMap₁ ?_))))))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hpart, hle, hsep, huf, hdisj, htag2'⟩ => ?_
    exact Assn.le_pure_mul ⟨hargs, hpart, hle, hsep, huf, hdisj, ⟨fun _ => htag2', hcol', hkeys'⟩⟩ le_rfl

theorem ColorUFansProgMeetsTail.toMode {cfg : ColorUFansProgCfg} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {w : ℕ} {p : Program} {colP : ℕ}
    (h : ColorUFansProgMeetsTail cfg dp isPriv w p colP) :
    ModeColorUFansMeetsTail .simple cfg dp isPriv w p colP := by
  have hre := omeetsTail_reindex
    (fun (x : ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
        Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ) =>
      (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1)) h
  refine hre.conseq (fun ⟨cCfg, uCfg, G, χ, U, idMap, Δ, μ⟩ args ds => ?_)
    (fun ⟨cCfg, uCfg, G, χ, U, idMap, Δ, μ⟩ args ds v ds' => ?_)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  · dsimp only [modeColorUFansOSpec, colorUFansProgOSpec]
    refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
      Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP => ?_
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP ?_)))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hmode, hOk, hsep, huf, hU1, hwb⟩ => ?_
    rcases hOk with ⟨hsimp, hκ, _, hΔ3, hΔm, hdeg⟩
    exact Assn.le_pure_mul ⟨hargs, hsimp, hmode, hκ, hΔ3, hΔm, hdeg, hsep, huf, hU1, hwb⟩ le_rfl
  · dsimp only [modeColorUFansOSpec, colorUFansProgOSpec]
    refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
      Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP =>
      Assn.iSup_le_iff'.mpr fun χ' => Assn.iSup_le_iff'.mpr fun U' =>
      Assn.iSup_le_iff'.mpr fun idMap' => ?_
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP
      (Assn.le_iSup_of χ' (Assn.le_iSup_of U' (Assn.le_iSup_of idMap' ?_))))))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hext, hpres⟩ => ?_
    exact Assn.le_pure_mul ⟨hargs, hext, hpres⟩ le_rfl

theorem MultiColorUFansProgMeetsTail.toMode {cfg : ColorUFansProgCfg} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {w : ℕ} {p : Program} {colP : ℕ}
    (h : MultiColorUFansProgMeetsTail cfg dp isPriv w p colP) :
    ModeColorUFansMeetsTail .multi cfg dp isPriv w p colP := by
  refine h.conseq (fun ⟨cCfg, uCfg, G, χ, U, idMap, Δ, μ⟩ args ds => ?_)
    (fun ⟨cCfg, uCfg, G, χ, U, idMap, Δ, μ⟩ args ds v ds' => ?_)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  · dsimp only [modeColorUFansOSpec, multiColorUFansProgOSpec]
    refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
      Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP => ?_
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP ?_)))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hmode, hOk, hsep, huf, hU1, hwb⟩ => ?_
    rcases hOk with ⟨hκ, hΔ3, hΔm, _, hμΔ, hdeg, _⟩
    exact Assn.le_pure_mul ⟨hargs, hmode, hκ, by omega, hΔm, hμΔ, hdeg, hsep, huf, hU1, hwb⟩ le_rfl
  · dsimp only [modeColorUFansOSpec, multiColorUFansProgOSpec]
    refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
      Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP =>
      Assn.iSup_le_iff'.mpr fun χ' => Assn.iSup_le_iff'.mpr fun U' =>
      Assn.iSup_le_iff'.mpr fun idMap' => ?_
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP
      (Assn.le_iSup_of χ' (Assn.le_iSup_of U' (Assn.le_iSup_of idMap' ?_))))))
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hext, hpres⟩ => ?_
    exact Assn.le_pure_mul ⟨hargs, hext, hpres⟩ le_rfl

/-! ### 5. Combined configuration for `extendToProg` and `multiExtendToProg` (`ExtendToProgCfg`) -/

/-- Fixed per-iteration deterministic overhead slope (`O(m')` per iteration: two `countUncol`
scans, `uClearAll`, and loop/branch control). -/
def extendIterDetSlope : ℕ := 2000

/-- Fixed setup + teardown deterministic overhead slope (`O(m')` once per `Extend-To` call:
`extendSetup`, initial `countUncol`, and `extendTeardown`, for both simple `κ = Δ + 1` and
multigraph `κ = Δ + μ ≤ 2 * m'`). -/
def extendSetupDetSlope : ℕ := 8000

/-- Combined constant-parameter configuration of `extendToProg` and `multiExtendToProg`, built
solely from the two callee configurations (with no compile-time dictionary parameters, since the
single shared dictionary handle is passed at run time). -/
structure ExtendToProgCfg where
  cuf : ConstructUFansProgCfg
  col : ColorUFansProgCfg

/-- Effective per-iteration uncolored-edge decay denominator `D_dec = 18 * col.colorDenom`. -/
def ExtendToProgCfg.D_dec (cfg : ExtendToProgCfg) : ℕ :=
  18 * cfg.col.colorDenom

theorem ExtendToProgCfg.two_le_D_dec (cfg : ExtendToProgCfg) : 2 ≤ cfg.D_dec := by
  have := cfg.col.hColorDenom; unfold ExtendToProgCfg.D_dec; omega

/-- Effective `constCuf` constant used in `extendToT0` / `eulerConstC4`. -/
def ExtendToProgCfg.effConstCuf (cfg : ExtendToProgCfg) : ℕ :=
  extendToScaleConst cfg.D_dec * (cfg.cuf.constCuf + extendIterDetSlope) + extendSetupDetSlope

/-- The `ExtendToGenCfg` (`Vizing/Sec10Prog/WrapUpSpec.lean`) realized by `extendToProg`. -/
def ExtendToProgCfg.toExtendToGenCfg (cfg : ExtendToProgCfg) : ExtendToGenCfg where
  scratchSlope := 66 + cfg.cuf.scratchSlope + cfg.col.scratchSlope
  scratchConst := 54 + cfg.cuf.scratchConst + cfg.col.scratchConst
  vertArrays := 4 + cfg.cuf.vertArrays + cfg.col.vertArrays
  dictCapConst := 0
  D_dec := cfg.D_dec
  hD := cfg.two_le_D_dec
  constCuf := cfg.effConstCuf
  constUf := cfg.col.constUf
  hcu := cfg.col.hConstUf
  wordN := max (max cfg.cuf.wordN cfg.col.wordN) 4 + 4
  wordM := max (max cfg.cuf.wordM cfg.col.wordM) 72 + 72
  wordConst := max (max cfg.cuf.wordConst cfg.col.wordConst) 200 + 200

/-- The `AppCProg.MultiExtendToGenCfg` (`Vizing/AppCProg/Specs.lean`) realized by
`multiExtendToProg` (with `cufDenom = 18`). -/
def ExtendToProgCfg.toMultiExtendToGenCfg (cfg : ExtendToProgCfg) :
    AppCProg.MultiExtendToGenCfg where
  scratchSlope := 66 + cfg.cuf.scratchSlope + cfg.col.scratchSlope
  scratchConst := 54 + cfg.cuf.scratchConst + cfg.col.scratchConst
  vertArrays := 4 + cfg.cuf.vertArrays + cfg.col.vertArrays
  dictCapConst := 0
  cufDenom := 18
  hcuf := by omega
  D_dec := cfg.D_dec
  hD := cfg.two_le_D_dec
  constCuf := cfg.effConstCuf
  constUf := cfg.col.constUf
  hcu := cfg.col.hConstUf
  wordN := max (max cfg.cuf.wordN cfg.col.wordN) 4 + 4
  wordM := max (max cfg.cuf.wordM cfg.col.wordM) 72 + 72
  wordConst := max (max cfg.cuf.wordConst cfg.col.wordConst) 200 + 200

/-- The `ExtendToCfg` (`Vizing/Sec10Prog/ExtendToSpec.lean`) realized by both `extendToProg`
and `multiExtendToProg` (definitionally equal to both `cfg.toExtendToGenCfg.toExtendToCfg` and
`cfg.toMultiExtendToGenCfg.toExtendToCfg`). -/
def ExtendToProgCfg.toExtendToCfg (cfg : ExtendToProgCfg) : ExtendToCfg :=
  cfg.toExtendToGenCfg.toExtendToCfg

theorem ExtendToProgCfg.toMultiExtendToGenCfg_toExtendToCfg (cfg : ExtendToProgCfg) :
    cfg.toMultiExtendToGenCfg.toExtendToCfg = cfg.toExtendToCfg := rfl

/-! ### 6. Word-bound and tail-threshold inequalities for `ExtendToProgCfg` -/

theorem ExtendToProgCfg.wordBound_implies (cfg : ExtendToProgCfg) {n m m' Δ w : ℕ}
    (hm' : m' ≤ m) (hΔ : Δ ≤ m')
    (hwb : cfg.toExtendToCfg.wordBound n m < 2 ^ w) :
    cfg.cuf.wordBound n m' < 2 ^ w ∧
    cfg.col.wordBound n m' < 2 ^ w ∧
    4 * n + 2 < 2 ^ w ∧
    72 * m' + 200 < 2 ^ w ∧
    2 * m + 1 < 2 ^ w ∧
    2 * Δ + 2 < 2 ^ w ∧
    200 < 2 ^ w := by
  dsimp only [ExtendToProgCfg.toExtendToCfg, ExtendToProgCfg.toExtendToGenCfg,
    ExtendToGenCfg.toExtendToCfg, ExtendToCfg.wordBound,
    ConstructUFansProgCfg.wordBound, ColorUFansProgCfg.wordBound] at hwb ⊢
  have hn_cuf : cfg.cuf.wordN * n ≤ (max (max cfg.cuf.wordN cfg.col.wordN) 4 + 4) * n :=
    Nat.mul_le_mul_right n (by omega)
  have hn_col : cfg.col.wordN * n ≤ (max (max cfg.cuf.wordN cfg.col.wordN) 4 + 4) * n :=
    Nat.mul_le_mul_right n (by omega)
  have hn_4 : 4 * n ≤ (max (max cfg.cuf.wordN cfg.col.wordN) 4 + 4) * n :=
    Nat.mul_le_mul_right n (by omega)
  have hm_cuf : cfg.cuf.wordM * m' ≤ (max (max cfg.cuf.wordM cfg.col.wordM) 72 + 72) * m :=
    le_trans (Nat.mul_le_mul_left _ hm') (Nat.mul_le_mul_right m (by omega))
  have hm_col : cfg.col.wordM * m' ≤ (max (max cfg.cuf.wordM cfg.col.wordM) 72 + 72) * m :=
    le_trans (Nat.mul_le_mul_left _ hm') (Nat.mul_le_mul_right m (by omega))
  have hm_72 : 72 * m' ≤ (max (max cfg.cuf.wordM cfg.col.wordM) 72 + 72) * m :=
    le_trans (Nat.mul_le_mul_left _ hm') (Nat.mul_le_mul_right m (by omega))
  have hm_2 : 2 * m ≤ (max (max cfg.cuf.wordM cfg.col.wordM) 72 + 72) * m :=
    Nat.mul_le_mul_right m (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Total tail-threshold comparison for Lemmas 10.2 & A.9: combines the `OTriTail.union_loop` sum
across buckets `1 .. b₀` (scaled by `c = extendToScaleConst D_dec`) with the deterministic
setup/teardown overhead `D_setup ≤ extendSetupDetSlope * m'`, bounding the total by
`2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf m' Δ lamInit lam0`
(which equals `2 * extendToT0Gen 18 cfg.D_dec cfg.effConstCuf cfg.col.constUf m' Δ lamInit lam0`). -/
theorem ExtendToProgCfg.total_alpha_le_two_T0 (cfg : ExtendToProgCfg)
    {m' Δ lamInit lam0 b₀ : ℕ}
    (hΔ : 3 ≤ Δ) (hm' : Δ ≤ m') (h0 : 1 ≤ lam0) (hlt : lam0 < lamInit)
    (hb1 : 1 ≤ b₀) (hble : b₀ ≤ extendToMaxIters cfg.D_dec lamInit lam0)
    (hlo : (lam0 : ℝ) * extendGamma cfg.D_dec ^ (b₀ - 1) < (lamInit : ℝ))
    {D_setup : ℝ} (hDsetup : D_setup ≤ (extendSetupDetSlope : ℝ) * (m' : ℝ)) :
    let D_dec := cfg.D_dec
    let c := extendToScaleConst D_dec
    let αIter : ℕ → ℝ := fun b =>
      2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
        (cfg.cuf.constCuf : ℝ) * (Δ : ℝ) * ((lam0 : ℝ) * extendGamma D_dec ^ b) +
        (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ) - 10) * (m' : ℝ)
    (c : ℝ) * ((4 : ℝ) + ∑ b ∈ Finset.Icc 1 b₀, ((4 : ℝ) + αIter b)) + D_setup ≤
      2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf m' Δ lamInit lam0 := by
  intro D_dec c αIter
  have hD : 2 ≤ D_dec := cfg.two_le_D_dec
  set L := extendToMaxIters D_dec lamInit lam0
  have hL_pos : 1 ≤ L := extendToMaxIters_pos hD h0 hlt
  have hm3 : (3 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (by omega : 3 ≤ m')
  have hbL : (b₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hble
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
  have hsum_lam := sum_bucket_lam_le hD hb1 hlo
  have hcard_Icc : (Finset.Icc 1 b₀).card = b₀ := by simp
  have hsum_expand :
      ∑ b ∈ Finset.Icc 1 b₀, ((4 : ℝ) + αIter b) =
        (b₀ : ℝ) * (2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
          (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ) - 10) * (m' : ℝ) + 4) +
        (cfg.cuf.constCuf : ℝ) * (Δ : ℝ) *
          ∑ b ∈ Finset.Icc 1 b₀, (lam0 : ℝ) * extendGamma D_dec ^ b := by
    have hsplit : ∀ b ∈ Finset.Icc 1 b₀,
        (4 : ℝ) + αIter b =
          (2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
            (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ) - 10) * (m' : ℝ) + 4) +
          (cfg.cuf.constCuf : ℝ) * (Δ : ℝ) * ((lam0 : ℝ) * extendGamma D_dec ^ b) := by
      intro b _; unfold αIter; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, hcard_Icc,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum_expand]
  have hterm_lam :
      (cfg.cuf.constCuf : ℝ) * (Δ : ℝ) *
          (∑ b ∈ Finset.Icc 1 b₀, (lam0 : ℝ) * extendGamma D_dec ^ b) ≤
        2 * (D_dec : ℝ) * (cfg.cuf.constCuf : ℝ) * (Δ : ℝ) * (lamInit : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_lam (by positivity : 0 ≤ (cfg.cuf.constCuf : ℝ) * (Δ : ℝ))
    linarith
  have h4_le : (4 : ℝ) + (b₀ : ℝ) * 4 ≤ (b₀ : ℝ) * (10 * (m' : ℝ)) := by
    have hb1R : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb1
    nlinarith
  have hconst_part :
      (4 : ℝ) + (b₀ : ℝ) * (2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
          (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ) - 10) * (m' : ℝ) + 4) ≤
        (L : ℝ) * (2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
          (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ)) * (m' : ℝ)) := by
    have h1 : (4 : ℝ) + (b₀ : ℝ) * (2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
        (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ) - 10) * (m' : ℝ) + 4) ≤
      (b₀ : ℝ) * (2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
        (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ)) * (m' : ℝ)) := by linarith
    have hnn : 0 ≤ 2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
        (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ)) * (m' : ℝ) := by positivity
    exact le_trans h1 (mul_le_mul_of_nonneg_right hbL hnn)
  have hloop_bound :
      (c : ℝ) * ((4 : ℝ) +
          ((b₀ : ℝ) * (2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
            (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ) - 10) * (m' : ℝ) + 4) +
          (cfg.cuf.constCuf : ℝ) * (Δ : ℝ) *
            ∑ b ∈ Finset.Icc 1 b₀, (lam0 : ℝ) * extendGamma D_dec ^ b)) ≤
        (c : ℝ) * ((L : ℝ) * (2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
            (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ)) * (m' : ℝ)) +
          2 * (D_dec : ℝ) * (cfg.cuf.constCuf : ℝ) * (Δ : ℝ) * (lamInit : ℝ)) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hc_nn
  have hsetup_L : D_setup ≤ (extendSetupDetSlope : ℝ) * (L : ℝ) * (m' : ℝ) := by
    have h1 : (extendSetupDetSlope : ℝ) * (m' : ℝ) ≤ (extendSetupDetSlope : ℝ) * (L : ℝ) * (m' : ℝ) := by
      have hnn : (0 : ℝ) ≤ (extendSetupDetSlope : ℝ) * (m' : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hL1 hnn
      linarith
    linarith
  unfold extendToT0 extendToT0Gen extendToDetBound ExtendToProgCfg.effConstCuf
  change _ ≤
    2 * (((2 * ((c * (cfg.cuf.constCuf + extendIterDetSlope) + extendSetupDetSlope : ℕ) : ℝ) + 3) *
        (L : ℝ) * (m' : ℝ) +
      (D_dec : ℝ) * ((c * (cfg.cuf.constCuf + extendIterDetSlope) + extendSetupDetSlope : ℕ) : ℝ) *
        (Δ : ℝ) * (lamInit : ℝ)) +
      (c : ℝ) * (L : ℝ) * ((cfg.col.constUf : ℝ) * (m' : ℝ)))
  push_cast
  have hextra1 : 0 ≤ (D_dec : ℝ) * ((c : ℝ) * (extendIterDetSlope : ℝ) + (extendSetupDetSlope : ℝ)) *
      (Δ : ℝ) * (lamInit : ℝ) := by positivity
  have hextra2 : 0 ≤ (L : ℝ) * (m' : ℝ) := by positivity
  have hextra3a : 0 ≤ (c : ℝ) * (cfg.cuf.constCuf : ℝ) * (L : ℝ) * (m' : ℝ) := by positivity
  have hextra3b : 0 ≤ (c : ℝ) * (extendIterDetSlope : ℝ) * (L : ℝ) * (m' : ℝ) := by positivity
  have hextra4 : 0 ≤ (extendSetupDetSlope : ℝ) * (L : ℝ) * (m' : ℝ) := by positivity
  linarith

end Vizing.ExtendProg
