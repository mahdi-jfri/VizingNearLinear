module

public import Vizing.ExtendProg.Bundle
public import Vizing.Sec7Prog.ExtendBridge
public import Vizing.Sec8Prog.ExtendBridge
public import Vizing.Sec8Prog.MultiLemmaA8
public import Vizing.MultiConstructProg.ExtendBridge

/-!
# `Extend-To` Bridges for Corollary C.1 (`ExtendToGenMeetsTail`, `MultiExtendToGenMeetsTail`)

Connects `Vizing.ExtendProg.extendToMod_lemma_10_2` and `multiExtendToMod_lemma_A_9`
(`Vizing/ExtendProg/Bundle.lean`) with `Vizing.Sec7Prog.sec7_placed_constructUFansProgMeets`
(`Vizing/Sec7Prog/ExtendBridge.lean`),
`Vizing.MultiConstructProg.multiConstruct_placed_multiConstructUFansProgMeets`
(`Vizing/MultiConstructProg/ExtendBridge.lean`), and
`Vizing.Sec8Prog.sec8_placed_colorUFansProgMeetsTail` /
`sec8_placed_multiColorUFansProgMeetsTail` (`Vizing/Sec8Prog/ExtendBridge.lean`,
`MultiLemmaA8.lean`), parameterized directly over arbitrary dictionary parameters `(memSize, kMin)`
(in particular `DictWrap.rdictProcsOf idx` with `kMin = rdictKMin = 2 ^ 69`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Vizing.ExtendProg Vizing.Sec7Prog Vizing.Sec8Prog
open Vizing.MultiConstructProg Vizing.AppCProg

namespace Vizing.FinalC1

/-- **Simple-graph `Extend-To` bridge (Lemma 10.2)** for any program placing `extendToMod`,
`Sec7Placed`, and `Sec8Placed`: wires both `sec7_placed_constructUFansProgMeets` (Lemma 6.2) and
`sec8_placed_colorUFansProgMeetsTail` (Lemma 10.1) directly at arbitrary dictionary parameters
`(memSize, kMin)` (in particular `DictWrap.rdictProcsOf idx`). -/
theorem extendToMod_meets_appC {K w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : ExtendToPlaced ⟨sec7ConstructUFansProgCfg, sec8ColorUFansProgCfg⟩
      "constructUFansExtend" "colorUFansExtend" p idx)
    (hS7 : Sec7Placed p idx)
    (hS8 : Sec8Placed p idx)
    (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    let cfg : ExtendToProgCfg := ⟨sec7ConstructUFansProgCfg, sec8ColorUFansProgCfg⟩
    ExtendToGenMeetsTail cfg.toExtendToGenCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "extendTo") :=
  extendToMod_lemma_10_2
    (cfg := ⟨sec7ConstructUFansProgCfg, sec8ColorUFansProgCfg⟩) (K := K) hP isPriv memSize kMin
    (sec7_placed_constructUFansProgMeets (w := w) hS7 isPriv memSize kMin)
    (sec8_placed_colorUFansProgMeetsTail (w := w) hS8 isPriv memSize kMin)

/-- **Multigraph `Extend-To` bridge (Lemma A.9)** for any program placing `multiExtendToMod`,
`MultiConstructPlaced`, and `Sec8Placed`: wires both
`multiConstruct_placed_multiConstructUFansProgMeets` (Lemma A.7) and
`sec8_placed_multiColorUFansProgMeetsTail` (Lemma A.8) directly at arbitrary dictionary parameters
`(memSize, kMin)` (in particular `DictWrap.rdictProcsOf idx`). -/
theorem multiExtendToMod_meets_appC {K w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : MultiExtendToPlaced ⟨multiConstructUFansProgCfg, sec8ColorUFansProgCfg⟩
      "multiConstructUFans" "colorUFansExtend" p idx)
    (hMC : MultiConstructPlaced p idx)
    (hS8 : Sec8Placed p idx)
    (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    let cfg : ExtendToProgCfg := ⟨multiConstructUFansProgCfg, sec8ColorUFansProgCfg⟩
    MultiExtendToGenMeetsTail cfg.toMultiExtendToGenCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "multiExtendTo") :=
  multiExtendToMod_lemma_A_9
    (cfg := ⟨multiConstructUFansProgCfg, sec8ColorUFansProgCfg⟩) (K := K) hP isPriv memSize kMin
    (multiConstruct_placed_multiConstructUFansProgMeets (w := w) hMC isPriv memSize kMin)
    (sec8_placed_multiColorUFansProgMeetsTail (w := w) hS8 isPriv memSize kMin)

end Vizing.FinalC1
