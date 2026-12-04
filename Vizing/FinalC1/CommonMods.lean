module

public import Vizing.Final11.LinkTools
public import Vizing.Sec7Prog.ExtendBridge
public import Vizing.Sec8Prog.ExtendBridge
public import Vizing.MultiConstructProg.ExtendBridge
public import Vizing.DictWrap.BackendPriv
public import Vizing.MSVAProg.Module
public import Vizing.AppCProg.CorollaryC1

/-!
# Shared Bottom Stack and Generic 4-Block Link Helpers (`Vizing/FinalC1/CommonMods.lean`)

Provides the common bottom module stack and generic 4-block linking / placement / non-hash /
static call-graph helpers shared by both Corollary C.1 programs (`SimpleProgram.lean` for Part 1,
`MultiProgram.lean` for Part 2), reusing `Vizing.Final11.LinkTools` (`Buckets16`, `fastLookup4`,
`nodup_of_check16`, `disjoint_of_check16`):

1. **`Extend-To` configurations (`corC1SimpleExtProgCfg`, `corC1MultiCufCfg`,
   `corC1MultiExtProgCfg`):** Part 1 pairs `sec7ConstructUFansProgCfg` with `sec8ColorUFansProgCfg`
   and links `sec7ProgMod`; Part 2 pairs `multiConstructUFansProgCfg` with `sec8ColorUFansProgCfg`
   and links `multiConstructAllMods`.
2. **4-block layout (`corC1FullMods4 ms0 ms1 := ms0 ++ ms1 ++ sec8CoreMods ++ corC1TailMods`):**
   - `ms0` (≤ 112 procs): entry, opener, Euler-Color, Stages 2–3, `appCHelpersMod`, `sec10BaseMod`,
     `graphMod`, `extendToMod`/`multiExtendToMod`, `MSVAProg.msvaMod`.
   - `ms1` (≤ 112 procs): `sec7ProgMod` (Part 1) or `multiConstructAllMods` (Part 2),
     batch Vizing, and fan modules.
   - `sec8CoreMods` (128 procs, already `sec8CoreMods_nodup`).
   - `corC1TailMods := bitLengthLeafMod :: rdictModules` (107 procs).
3. **Generic placement & static call-graph checkers (`stmtGuardOk`, `checkProcsGuard`,
   `guard_append4`, `not_reaches_from_of_noDirectCall_ge`).**
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std WordRAM.Derec
open Vizing Vizing.DS9 Vizing.Sec7Prog Vizing.Sec8Prog Vizing.MultiConstructProg
open Vizing.ExtendProg Vizing.DictWrap Vizing.Final11

namespace Vizing.FinalC1

/-! ### 1. `Extend-To` configurations and `corC1TailMods` -/

/-- Combined simple-graph `Extend-To` configuration pairing `sec7ConstructUFansProgCfg` with
`sec8ColorUFansProgCfg`. -/
def corC1SimpleExtProgCfg : ExtendToProgCfg where
  cuf := sec7ConstructUFansProgCfg
  col := sec8ColorUFansProgCfg

/-- Multigraph `Construct-U-Fans` configuration constants (`multiConstructUFansProgCfg`,
Lemma A.7). -/
def corC1MultiCufCfg : ConstructUFansProgCfg :=
  multiConstructUFansProgCfg

/-- Combined multigraph `Extend-To` configuration pairing `corC1MultiCufCfg` with
`sec8ColorUFansProgCfg`. -/
def corC1MultiExtProgCfg : ExtendToProgCfg where
  cuf := corC1MultiCufCfg
  col := sec8ColorUFansProgCfg

/-- One-procedure leaf module supplying `"bitLength"` (the only `msvaLeafMod` procedure not already
provided by `idxSetMod` and `sec8Pow2LeafMod` inside `sec8CoreMods`). -/
def bitLengthLeafMod : Module String :=
  ⟨[("bitLength", fun _ => bitLength)]⟩

/-- Block 3 shared by both Corollary C.1 programs: `bitLengthLeafMod` (1 proc) followed by
`rdictModules` (106 procs) = 107 procedures total. -/
def corC1TailMods : List (Module String) :=
  bitLengthLeafMod :: rdictModules

/-- Full 4-block module list `ms0 ++ ms1 ++ sec8CoreMods ++ corC1TailMods`. -/
def corC1FullMods4 (ms0 ms1 : List (Module String)) : List (Module String) :=
  ms0 ++ ms1 ++ sec8CoreMods ++ corC1TailMods

theorem linkNames_append_mod (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  simp [linkNames, linkProcs_append]

theorem linkNames_cons_len (m : Module String) (ms : List (Module String)) :
    (linkNames (m :: ms)).length = m.procs.length + (linkNames ms).length := by
  simp [linkNames, linkProcs]

theorem sec8CoreMods_names_len : (linkNames sec8CoreMods).length = 128 := by
  simp only [sec8CoreMods, ds9CoreMods, linkNames_append_mod, List.length_append,
    linkNames_cons_len]
  decide

theorem corC1TailMods_names_len : (linkNames corC1TailMods).length = 107 := by
  simp only [corC1TailMods, rdictModules, Vizing.Dict.dictModules, linkNames, linkProcs]
  decide

theorem corC1TailMods_nodup : (linkNames corC1TailMods).Nodup :=
  nodup_of_check16 (by decide)

theorem disjoint_sec8Core_corC1Tail :
    ∀ a ∈ linkNames sec8CoreMods, ∀ b ∈ linkNames corC1TailMods, a ≠ b :=
  disjoint_of_check16 (by decide)

/-- The five restarting-dictionary entry-point procedure names. -/
def rdictEntryNames : List String :=
  ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"]

theorem mem_corC1Tail_of_rdictEntry {r : String} (hr : r ∈ rdictEntryNames) :
    r ∈ linkNames corC1TailMods := by
  have h : rdictEntryNames.all (fun s => decide (s ∈ linkNames corC1TailMods)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

/-! ### 2. Generic 4-block `Nodup`, `RDictProcs.Distinct`, and non-hashness helpers -/

/-- Combine 4-block `Nodup` for `corC1FullMods4 ms0 ms1`. -/
theorem corC1_nodup4 {ms0 ms1 : List (Module String)}
    (hnd0 : (linkNames ms0).Nodup)
    (hnd1 : (linkNames ms1).Nodup)
    (hd01 : ∀ a ∈ linkNames ms0, ∀ b ∈ linkNames ms1, a ≠ b)
    (hd02 : ∀ a ∈ linkNames ms0, ∀ b ∈ linkNames sec8CoreMods, a ≠ b)
    (hd12 : ∀ a ∈ linkNames ms1, ∀ b ∈ linkNames sec8CoreMods, a ≠ b)
    (hd03 : ∀ a ∈ linkNames ms0, ∀ b ∈ linkNames corC1TailMods, a ≠ b)
    (hd13 : ∀ a ∈ linkNames ms1, ∀ b ∈ linkNames corC1TailMods, a ≠ b) :
    (linkNames (corC1FullMods4 ms0 ms1)).Nodup := by
  rw [corC1FullMods4, linkNames_append_mod, linkNames_append_mod, linkNames_append_mod,
    List.nodup_append]
  have h01 : (linkNames ms0 ++ linkNames ms1).Nodup :=
    List.nodup_append.mpr ⟨hnd0, hnd1, hd01⟩
  have h012 : (linkNames ms0 ++ linkNames ms1 ++ linkNames sec8CoreMods).Nodup := by
    refine List.nodup_append.mpr ⟨h01, sec8CoreMods_nodup, fun a ha b hb => ?_⟩
    rcases List.mem_append.mp ha with ha0 | ha1
    · exact hd02 a ha0 b hb
    · exact hd12 a ha1 b hb
  refine ⟨h012, corC1TailMods_nodup, fun a ha b hb => ?_⟩
  rcases List.mem_append.mp ha with ha01 | ha2
  · rcases List.mem_append.mp ha01 with ha0 | ha1
    · exact hd03 a ha0 b hb
    · exact hd13 a ha1 b hb
  · exact disjoint_sec8Core_corC1Tail a ha2 b hb

private theorem mem_full4_of_tail {ms0 ms1 : List (Module String)} {s : String}
    (hs : s ∈ linkNames corC1TailMods) :
    s ∈ linkNames (corC1FullMods4 ms0 ms1) := by
  rw [corC1FullMods4, linkNames_append_mod]
  exact List.mem_append_right _ hs

theorem corC1_notHash4_of_ne_rdictEntry {ms0 ms1 : List (Module String)} {s : String}
    (hs : s ∈ linkNames (corC1FullMods4 ms0 ms1))
    (hne : ∀ r ∈ rdictEntryNames, s ≠ r)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx (linkIndex (corC1FullMods4 ms0 ms1)) memSize kMin).isHash
      (linkIndex (corC1FullMods4 ms0 ms1) s) = false := by
  rw [RDictProcs.isHash_eq_false_iff]
  dsimp only [rdictProcsOfIdx]
  have h1 : ∀ r ∈ rdictEntryNames,
      linkIndex (corC1FullMods4 ms0 ms1) s ≠ linkIndex (corC1FullMods4 ms0 ms1) r :=
    fun r hr => linkIndex_ne_of_ne hs (mem_full4_of_tail (mem_corC1Tail_of_rdictEntry hr)) (hne r hr)
  exact ⟨h1 "rdictInit" (by simp [rdictEntryNames]),
    h1 "rdictLookup" (by simp [rdictEntryNames]),
    h1 "rdictInsert" (by simp [rdictEntryNames]),
    h1 "rdictDelete" (by simp [rdictEntryNames]),
    h1 "rdictClear" (by simp [rdictEntryNames])⟩

theorem corC1_notHash4_of_mem_b0 {ms0 ms1 : List (Module String)}
    (hd03 : ∀ a ∈ linkNames ms0, ∀ b ∈ linkNames corC1TailMods, a ≠ b)
    {s : String} (hs : s ∈ linkNames ms0)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx (linkIndex (corC1FullMods4 ms0 ms1)) memSize kMin).isHash
      (linkIndex (corC1FullMods4 ms0 ms1) s) = false :=
  corC1_notHash4_of_ne_rdictEntry
    (by rw [corC1FullMods4, linkNames_append_mod, linkNames_append_mod, linkNames_append_mod]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs)))
    (fun r hr => hd03 s hs r (mem_corC1Tail_of_rdictEntry hr)) memSize kMin

theorem corC1_notHash4_of_mem_b1 {ms0 ms1 : List (Module String)}
    (hd13 : ∀ a ∈ linkNames ms1, ∀ b ∈ linkNames corC1TailMods, a ≠ b)
    {s : String} (hs : s ∈ linkNames ms1)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx (linkIndex (corC1FullMods4 ms0 ms1)) memSize kMin).isHash
      (linkIndex (corC1FullMods4 ms0 ms1) s) = false :=
  corC1_notHash4_of_ne_rdictEntry
    (by rw [corC1FullMods4, linkNames_append_mod, linkNames_append_mod, linkNames_append_mod]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
    (fun r hr => hd13 s hs r (mem_corC1Tail_of_rdictEntry hr)) memSize kMin

theorem corC1_notHash4_of_mem_sec8 {ms0 ms1 : List (Module String)}
    {s : String} (hs : s ∈ linkNames sec8CoreMods)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx (linkIndex (corC1FullMods4 ms0 ms1)) memSize kMin).isHash
      (linkIndex (corC1FullMods4 ms0 ms1) s) = false :=
  corC1_notHash4_of_ne_rdictEntry
    (by rw [corC1FullMods4, linkNames_append_mod, linkNames_append_mod]
        exact List.mem_append_left _ (List.mem_append_right _ hs))
    (fun r hr => disjoint_sec8Core_corC1Tail s hs r (mem_corC1Tail_of_rdictEntry hr)) memSize kMin

theorem corC1_notHash4_fill {ms0 ms1 : List (Module String)}
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx (linkIndex (corC1FullMods4 ms0 ms1)) memSize kMin).isHash
      (linkIndex (corC1FullMods4 ms0 ms1) "fill") = false := by
  have hfill_mem : "fill" ∈ linkNames corC1TailMods := by decide
  exact corC1_notHash4_of_ne_rdictEntry (mem_full4_of_tail hfill_mem)
    (fun r hr => by
      simp only [rdictEntryNames, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide) memSize kMin

theorem corC1_notHash4_bitLength {ms0 ms1 : List (Module String)}
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx (linkIndex (corC1FullMods4 ms0 ms1)) memSize kMin).isHash
      (linkIndex (corC1FullMods4 ms0 ms1) "bitLength") = false := by
  have hbl_mem : "bitLength" ∈ linkNames corC1TailMods := by decide
  exact corC1_notHash4_of_ne_rdictEntry (mem_full4_of_tail hbl_mem)
    (fun r hr => by
      simp only [rdictEntryNames, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide) memSize kMin

theorem corC1_rdictDistinct4 {ms0 ms1 : List (Module String)}
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx (linkIndex (corC1FullMods4 ms0 ms1)) memSize kMin).Distinct := by
  let idx := linkIndex (corC1FullMods4 ms0 ms1)
  have hne : ∀ a b, a ∈ rdictEntryNames → b ∈ rdictEntryNames → a ≠ b → idx a ≠ idx b :=
    fun a b ha hb hab =>
      linkIndex_ne_of_ne
        (mem_full4_of_tail (mem_corC1Tail_of_rdictEntry ha))
        (mem_full4_of_tail (mem_corC1Tail_of_rdictEntry hb)) hab
  dsimp only [RDictProcs.Distinct, rdictProcsOfIdx]
  exact ⟨hne "rdictInit" "rdictLookup" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictInit" "rdictInsert" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictInit" "rdictDelete" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictInit" "rdictClear" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictLookup" "rdictInsert" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictLookup" "rdictDelete" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictLookup" "rdictClear" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictInsert" "rdictDelete" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictInsert" "rdictClear" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictDelete" "rdictClear" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide)⟩

/-! ### 3. Generic bottom-block placements (`DS9Placed`, `Sec8Placed`, `msvaLeafMod`, `arrayMod`) -/

private theorem mem_full4_of_sec8 {ms0 ms1 : List (Module String)} {m : Module String}
    (hm : m ∈ sec8CoreMods) : m ∈ corC1FullMods4 ms0 ms1 := by
  simp only [corC1FullMods4, List.mem_append]
  exact Or.inl (Or.inr hm)

theorem corC1_ds9Placed4 {ms0 ms1 : List (Module String)}
    (hnd : (linkNames (corC1FullMods4 ms0 ms1)).Nodup) :
    DS9Placed (link (corC1FullMods4 ms0 ms1)) (linkIndex (corC1FullMods4 ms0 ms1)) := by
  have hds9 : ∀ m ∈ ds9CoreMods, m ∈ corC1FullMods4 ms0 ms1 := fun m hm =>
    mem_full4_of_sec8 (by simp only [sec8CoreMods, List.mem_append]; exact Or.inl (Or.inr hm))
  exact {
    det := link_placed hnd (hds9 ds9DetMod (by simp [ds9CoreMods]))
    sample := link_placed hnd (hds9 ds9SampleMod (by simp [ds9CoreMods]))
    dll := link_placed hnd (hds9 dllMod (by simp [ds9CoreMods]))
    vsets := link_placed hnd (hds9 vsetsMod (by simp [ds9CoreMods]))
    idxSet := link_placed hnd (hds9 idxSetMod (by simp [ds9CoreMods]))
    cc := link_placed hnd (hds9 colorCountMod (by simp [ds9CoreMods]))
    randLeaf := link_placed hnd (hds9 ds9RandLeafMod (by simp [ds9CoreMods]))
    rdictDistinct := corC1_rdictDistinct4
    notHash := fun name hmem => corC1_notHash4_of_mem_sec8 (by
      rw [sec8CoreMods, linkNames_append_mod, linkNames_append_mod]
      exact List.mem_append_left _ (List.mem_append_right _ hmem))
  }

theorem corC1_sec8Placed4 {ms0 ms1 : List (Module String)}
    (hnd : (linkNames (corC1FullMods4 ms0 ms1)).Nodup) :
    Sec8Placed (link (corC1FullMods4 ms0 ms1)) (linkIndex (corC1FullMods4 ms0 ms1)) := by
  have hsec8 : sec8Mod.Placed (link (corC1FullMods4 ms0 ms1)) (linkIndex (corC1FullMods4 ms0 ms1)) :=
    link_placed hnd (mem_full4_of_sec8 (by simp [sec8CoreMods]))
  have hpow2 : sec8Pow2LeafMod.Placed (link (corC1FullMods4 ms0 ms1))
      (linkIndex (corC1FullMods4 ms0 ms1)) :=
    link_placed hnd (mem_full4_of_sec8 (by simp [sec8CoreMods]))
  exact {
    sec8 := hsec8
    ds9 := corC1_ds9Placed4 hnd
    pow2 := hpow2 "nextPow2Mask" _ (by simp [sec8Pow2LeafMod]; rfl)
    notHashSec8 := fun name hmem => corC1_notHash4_of_mem_sec8 (by
      rw [sec8CoreMods, linkNames_append_mod, linkNames_append_mod]
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      simpa [linkNames, linkProcs, Module.names] using hmem)
    notHashPow2 := corC1_notHash4_of_mem_sec8 (by
      rw [sec8CoreMods, linkNames_append_mod]
      exact List.mem_append_right _ (by simp [linkNames, linkProcs, sec8Pow2LeafMod]))
  }

theorem corC1_msvaLeafMod_placed4 {ms0 ms1 : List (Module String)}
    (hnd : (linkNames (corC1FullMods4 ms0 ms1)).Nodup) :
    MSVAProg.msvaLeafMod.Placed (link (corC1FullMods4 ms0 ms1))
      (linkIndex (corC1FullMods4 ms0 ms1)) := by
  have hidxSet := (corC1_ds9Placed4 hnd).idxSet
  have hpow2 : sec8Pow2LeafMod.Placed (link (corC1FullMods4 ms0 ms1))
      (linkIndex (corC1FullMods4 ms0 ms1)) :=
    link_placed hnd (mem_full4_of_sec8 (by simp [sec8CoreMods]))
  have hbl : bitLengthLeafMod.Placed (link (corC1FullMods4 ms0 ms1))
      (linkIndex (corC1FullMods4 ms0 ms1)) :=
    link_placed hnd (by simp [corC1FullMods4, corC1TailMods])
  intro nm b hmem
  simp only [MSVAProg.msvaLeafMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hidxSet "idxSetGet" _ (by simp [idxSetMod]; rfl)
  · exact hidxSet "idxSetDelete" _ (by simp [idxSetMod]; rfl)
  · exact hpow2 "nextPow2Mask" _ (by simp [sec8Pow2LeafMod]; rfl)
  · exact hbl "bitLength" _ (by simp [bitLengthLeafMod]; rfl)

theorem corC1_arrayMod_placed4 {ms0 ms1 : List (Module String)}
    (hnd : (linkNames (corC1FullMods4 ms0 ms1)).Nodup) :
    arrayMod.Placed (link (corC1FullMods4 ms0 ms1)) (linkIndex (corC1FullMods4 ms0 ms1)) :=
  link_placed hnd (by
    simp only [corC1FullMods4, corC1TailMods, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inr (by simp [rdictModules, Dict.dictModules])))

theorem corC1_idxSetInit_placed4 {ms0 ms1 : List (Module String)}
    (hnd : (linkNames (corC1FullMods4 ms0 ms1)).Nodup) :
    (link (corC1FullMods4 ms0 ms1)).procs[linkIndex (corC1FullMods4 ms0 ms1) "idxSetInit"]? =
      some idxSetInit :=
  (corC1_ds9Placed4 hnd).idxSet "idxSetInit" _ (by simp [idxSetMod]; rfl)

theorem corC1_idxSetInsert_placed4 {ms0 ms1 : List (Module String)}
    (hnd : (linkNames (corC1FullMods4 ms0 ms1)).Nodup) :
    (link (corC1FullMods4 ms0 ms1)).procs[linkIndex (corC1FullMods4 ms0 ms1) "idxSetInsert"]? =
      some idxSetInsert :=
  (corC1_ds9Placed4 hnd).idxSet "idxSetInsert" _ (by simp [idxSetMod]; rfl)

theorem corC1_rdictModules_placed4 {ms0 ms1 : List (Module String)}
    (hnd : (linkNames (corC1FullMods4 ms0 ms1)).Nodup) :
    ∀ m ∈ rdictModules, m.Placed (link (corC1FullMods4 ms0 ms1))
      (linkIndex (corC1FullMods4 ms0 ms1)) := fun m hm =>
  link_placed hnd (by
    simp only [corC1FullMods4, corC1TailMods, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inr hm))

/-! ### 4. Combined single-pass call-graph checker (`i < g ∧ g ≠ fInit ∧ g ≠ fClear`) -/

/-- Check in one pass that every procedure call in `s` targets an index `g > i` with `g ≠ fInit`
and `g ≠ fClear`. -/
def stmtGuardOk (i fInit fClear : ℕ) : Stmt → Bool
  | .call _ g _ => decide (i < g ∧ g ≠ fInit ∧ g ≠ fClear)
  | .seq s t => stmtGuardOk i fInit fClear s && stmtGuardOk i fInit fClear t
  | .cond _ s t => stmtGuardOk i fInit fClear s && stmtGuardOk i fInit fClear t
  | .loop _ b => stmtGuardOk i fInit fClear b
  | _ => true

theorem stmtGuardOk_sound {i fInit fClear : ℕ} {s : Stmt}
    (h : stmtGuardOk i fInit fClear s = true) :
    (∀ g, s.Calls g → i < g) ∧ (∀ g, s.DirectCalls g → g ≠ fInit ∧ g ≠ fClear) := by
  induction s with
  | call _ f _ =>
    simp only [stmtGuardOk, decide_eq_true_eq] at h
    exact ⟨fun g hg => by dsimp only [Stmt.Calls] at hg; subst hg; exact h.1,
      fun g hg => by dsimp only [Stmt.DirectCalls] at hg; subst hg; exact h.2⟩
  | seq s t ihs iht =>
    simp only [stmtGuardOk, Bool.and_eq_true] at h
    exact ⟨fun g hg => hg.elim ((ihs h.1).1 g) ((iht h.2).1 g),
      fun g hg => hg.elim ((ihs h.1).2 g) ((iht h.2).2 g)⟩
  | cond _ s t ihs iht =>
    simp only [stmtGuardOk, Bool.and_eq_true] at h
    exact ⟨fun g hg => hg.elim ((ihs h.1).1 g) ((iht h.2).1 g),
      fun g hg => hg.elim ((ihs h.1).2 g) ((iht h.2).2 g)⟩
  | loop _ b ih => exact ih h
  | _ => exact ⟨fun _ hg => (by cases hg), fun _ hg => (by cases hg)⟩

def checkProcsGuard (idx : String → ℕ) (fInit fClear : ℕ) :
    ℕ → List (String × Body String) → Bool
  | _, [] => true
  | i, (_, b) :: rest =>
    stmtGuardOk i fInit fClear (b idx) && checkProcsGuard idx fInit fClear (i + 1) rest

theorem checkProcsGuard_sound {idx : String → ℕ} {fInit fClear : ℕ} :
    ∀ {off : ℕ} {ps : List (String × Body String)},
      checkProcsGuard idx fInit fClear off ps = true →
      ∀ k (hk : k < ps.length),
        (∀ g, (ps[k].2 idx).Calls g → off + k < g) ∧
        (∀ g, (ps[k].2 idx).DirectCalls g → g ≠ fInit ∧ g ≠ fClear)
  | _, [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | off, (_, _) :: _, h, 0, _ => by
    simp only [checkProcsGuard, Bool.and_eq_true] at h
    simpa using stmtGuardOk_sound h.1
  | off, (_, _) :: rest, h, k + 1, hk => by
    simp only [checkProcsGuard, Bool.and_eq_true] at h
    have ih := checkProcsGuard_sound h.2 k (by simpa using hk)
    exact ⟨fun g hg => by have := ih.1 g hg; omega, ih.2⟩

theorem guard_append4 {α : Type*} {a b c d : List α} {f : ℕ} {P : α → Prop}
    (hf : f < (a ++ b ++ c ++ d).length)
    (ha : ∀ k (hk : k < a.length), f = k → P (a[k]'hk))
    (hb : ∀ k (hk : k < b.length), f = a.length + k → P (b[k]'hk))
    (hc : ∀ k (hk : k < c.length), f = a.length + b.length + k → P (c[k]'hk))
    (hd : ∀ k (hk : k < d.length), f = a.length + b.length + c.length + k → P (d[k]'hk)) :
    P ((a ++ b ++ c ++ d)[f]'hf) := by
  by_cases h1 : f < a.length
  · have h12 : f < (a ++ b).length := by simp [List.length_append]; omega
    have h123 : f < (a ++ b ++ c).length := by simp [List.length_append]; omega
    rw [List.getElem_append_left h123, List.getElem_append_left h12, List.getElem_append_left h1]
    exact ha f h1 rfl
  · by_cases h2 : f < (a ++ b).length
    · have h123 : f < (a ++ b ++ c).length := by simp [List.length_append] at h2 ⊢; omega
      rw [List.getElem_append_left h123, List.getElem_append_left h2,
        List.getElem_append_right (by omega)]
      exact hb (f - a.length) (by simp [List.length_append] at h2; omega) (by omega)
    · by_cases h3 : f < (a ++ b ++ c).length
      · rw [List.getElem_append_left h3, List.getElem_append_right (by omega)]
        have hk : f - (a ++ b).length < c.length := by
          simp [List.length_append] at h2 h3 ⊢; omega
        exact hc (f - (a ++ b).length) hk (by simp [List.length_append] at h2 ⊢; omega)
      · rw [List.getElem_append_right (by omega)]
        have hk : f - (a ++ b ++ c).length < d.length := by
          simp [List.length_append] at hf h3 ⊢; omega
        exact hd (f - (a ++ b ++ c).length) hk (by simp [List.length_append] at h3 ⊢; omega)

theorem stmt_calls_of_directCalls {s : Stmt} {g : ℕ} (h : s.DirectCalls g) : s.Calls g := by
  induction s with
  | nop | assign _ _ | store _ _ | rand _ | ret _ => cases h
  | call _ f _ => exact h
  | seq s₁ s₂ ih₁ ih₂ => rcases h with h1 | h2; exact Or.inl (ih₁ h1); exact Or.inr (ih₂ h2)
  | cond _ s₁ s₂ ih₁ ih₂ => rcases h with h1 | h2; exact Or.inl (ih₁ h1); exact Or.inr (ih₂ h2)
  | loop _ b ih => exact ih h

/-- Topological non-reachability from `start`: if `start ≠ target`, every procedure `f ≥ start`
only calls strictly higher indices (`f < g`), and no procedure `f ≥ start` directly calls `target`,
then `start` never reaches `target`. -/
theorem not_reaches_from_of_noDirectCall_ge {p : Program} {start target : ℕ} (hne : start ≠ target)
    (hup : ∀ (f : ℕ) (s : Stmt), start ≤ f → p.procs[f]? = some s → ∀ g, s.Calls g → f < g)
    (hno : ∀ (f : ℕ) (s : Stmt), start ≤ f → p.procs[f]? = some s → ∀ g, s.DirectCalls g → g ≠ target) :
    ∀ g, p.Reaches start g → g ≠ target := by
  have hinv : ∀ g, p.Reaches start g → start ≤ g ∧ g ≠ target := by
    intro g hg
    induction hg with
    | refl => exact ⟨le_rfl, hne⟩
    | step _ hproc hdc ih =>
      have hlt := hup _ _ ih.1 hproc _ (stmt_calls_of_directCalls hdc)
      exact ⟨by omega, hno _ _ ih.1 hproc _ hdc⟩
  intro g hg
  exact (hinv g hg).2

end Vizing.FinalC1
