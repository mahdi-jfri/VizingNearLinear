module

public import Vizing.DS.VertexSetsBasic
public import Vizing.DS.IdxSet

/-!
# Blocks per vertex: fill, clear, and module

Linear-in-touched-size operations on `VertexSets` (`Vizing/DS/VertexSetsDef.lean`,
`Vizing/DS/VertexSetsBasic.lean`):

* `vsetsFillAll (fFill) (h, u)`: populate an empty touched vertex `u` with `{1, …, cap u}` in
  `O(cap u + 1)` time (used to initialize `miss_χ(u) ∩ [deg(u) + 1]`).
* `vsetsClear (fClear) (h)`: clear every touched vertex in reverse allocation order, returning all
  four regions (`h`, `addrBase`, `touchedBase`, `poolBase`) completely zeroed (`Assn.free`) in
  `O(st.totalCard + st.T.card + 1)` time, never scanning all of `V`.
* `vsetsMod`: module bundling all vertex-block procedures (calling `idxSetMod`), with
  `vsetsMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

/-! ### Helper lemmas for `vsetsClear` -/

theorem VSetInv.addr_eq_replicate_of_nil {cfg : VSetCfg} {st : VSetState} {addr touched : List ℕ}
    (hI : VSetInv cfg st [] addr touched) :
    addr = List.replicate cfg.n 0 := by
  refine List.ext_getElem (by simp [hI.addr_len]) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_replicate]
  have hi : i < cfg.n := by rw [hI.addr_len] at hi₁; exact hi₁
  have h0 := hI.addr_zero i hi (List.not_mem_nil)
  rwa [List.getD_eq_getElem _ _ hi₁] at h0

theorem VSetInv.touched_eq_replicate_of_nil {cfg : VSetCfg} {st : VSetState} {addr touched : List ℕ}
    (hI : VSetInv cfg st [] addr touched) :
    touched = List.replicate cfg.maxT 0 := by
  refine List.ext_getElem (by simp [hI.touched_len]) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_replicate]
  have hi : i < cfg.maxT := by rw [hI.touched_len] at hi₁; exact hi₁
  have h0 := hI.touched_zero i (Nat.zero_le i) hi
  rwa [List.getD_eq_getElem _ _ hi₁] at h0

theorem VSetState.totalCard_pop {st : VSetState} {u : ℕ} (hu : u ∈ st.T) :
    (⟨st.T.erase u, st.cap, Function.update st.S u ∅⟩ : VSetState).totalCard + (st.S u).card =
      st.totalCard := by
  simp only [VSetState.totalCard]
  have hcongr : ∑ v ∈ st.T.erase u, (Function.update st.S u ∅ v).card =
      ∑ v ∈ st.T.erase u, (st.S v).card :=
    Finset.sum_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hcongr, Finset.sum_erase_add _ _ hu]

/-! ### FillAll -/

wram_def vsetsFillAll (fFill : ℕ) (h, u) {
  addrBase := mem[h + 2]
  b := mem[addrBase + u]
  r := fFill(b)
  return 0
}

/-- State after filling a touched vertex `u` with `{1, …, st.cap u}`. -/
def vsetsFillAllState (st : VSetState) (u : ℕ) : VSetState :=
  ⟨st.T, st.cap, Function.update st.S u (Finset.Icc 1 (st.cap u))⟩

/-- Fill an empty touched vertex `u ∈ st.T` (`st.S u = ∅`) with `{1, …, st.cap u}` in
`O(st.cap u + 1)` time. -/
def vsetsFillAllSpec : Spec (VSetCfg × VSetState × ℕ) where
  pre := fun (cfg, st, u) args => ⨆ (h : ℕ),
    ⌜args = [h, u] ∧ u ∈ st.T ∧ st.S u = ∅⌝ * vsets h cfg st
  post := fun (cfg, st, u) args v => ⨆ (h : ℕ),
    ⌜args = [h, u] ∧ v = 0⌝ * vsets h cfg (vsetsFillAllState st u)

private theorem vsetsFillAll_omeets {w : ℕ} {p : Program} {f fFill : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (vsetsFillAll fFill))
    (hFill : OMeets (Oracle.priv isPriv) w p fFill
      ((idxSetFillAllSpec.withCost fun N _ => 45 * N + 30).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      ((vsetsFillAllSpec.withCost fun x _ => 45 * x.2.1.cap x.2.2 + 65).toOSpec Unit) := by
  sep_enter ⟨cfg, st, u⟩ with hmT hempty
  sep_words
  sep_apply vsets_eq h cfg st
  have haddr_len := h_1.addr_len
  have hu : u < cfg.n := h_1.lt_n u (h_1.mem_ts_iff.mpr hmT)
  obtain ⟨ts₁, ts₂, hts, hnot1, hnot2, hbu⟩ := h_1.split_of_mem hmT
  have hbu' : addr[u]'(by wr_omega) = cfg.poolBase + blockSpan st.cap ts₁ := by
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hbu
  have hsplit : vsetsBlocks cfg.poolBase st.cap st.S ts =
      vsetsBlocks cfg.poolBase st.cap st.S ts₁ *
      idxSet (cfg.poolBase + blockSpan st.cap ts₁) (st.cap u) ∅ *
      vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂ := by
    rw [hts, vsetsBlocks_split, hempty, shiftDown_empty]
  sep_apply hsplit
  rw [← hbu']
  sep_run
  have hI' : VSetInv cfg (vsetsFillAllState st u) ts addr touched :=
    h_1.updateSet hmT fun c hc => Finset.mem_Icc.mp hc
  have hrejoin : vsetsBlocks cfg.poolBase st.cap st.S ts₁ *
      idxSet (addr[u]'(by wr_omega)) (st.cap u) (Finset.range (st.cap u)) *
      vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂ =
      vsetsBlocks cfg.poolBase (vsetsFillAllState st u).cap (vsetsFillAllState st u).S ts := by
    rw [hts, vsetsBlocks_split, hbu']
    dsimp only [vsetsFillAllState]
    rw [Function.update_self, shiftDown_Icc]
    rw [vsetsBlocks_congr (fun _ _ => rfl) (fun v hv =>
      (Function.update_of_ne (fun heq : v = u => hnot1 (heq ▸ hv)) _ _).symm)]
    rw [vsetsBlocks_congr (fun _ _ => rfl) (fun v hv =>
      (Function.update_of_ne (fun heq : v = u => hnot2 (heq ▸ hv)) _ _).symm)]
  sep_apply hrejoin
  have hcap_eq : st.cap = (vsetsFillAllState st u).cap := rfl
  rw [hcap_eq]
  sep_apply vsets_intro hI'
  sep_entail

theorem vsetsFillAll_meetsPriv {w : ℕ} {p : Program} {f fFill : ℕ}
    (hp : p.procs[f]? = some (vsetsFillAll fFill))
    (hFill : MeetsPriv w p fFill (idxSetFillAllSpec.withCost fun N _ => 45 * N + 30)) :
    MeetsPriv w p f (vsetsFillAllSpec.withCost fun x _ => 45 * x.2.1.cap x.2.2 + 65) :=
  fun isPriv => vsetsFillAll_omeets isPriv hp (hFill isPriv)

theorem vsetsFillAll_meets {w : ℕ} {p : Program} {f fFill : ℕ}
    (hp : p.procs[f]? = some (vsetsFillAll fFill))
    (hFill : Meets w p fFill (idxSetFillAllSpec.withCost fun N _ => 45 * N + 30)) :
    Meets w p f (vsetsFillAllSpec.withCost fun x _ => 45 * x.2.1.cap x.2.2 + 65) :=
  meets_iff_omeets_none.mpr
    (vsetsFillAll_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hFill))

/-! ### Clear -/

wram_def vsetsClear (fClear : ℕ) (h) {
  k := mem[h]
  addrBase := mem[h + 2]
  touchedBase := mem[h + 3]
  while 0 < k {
    k := k - 1
    u := mem[touchedBase + k]
    b := mem[addrBase + u]
    r := fClear(b)
    mem[addrBase + u] := 0
    mem[touchedBase + k] := 0
  }
  mem[h] := 0
  mem[h + 1] := 0
  mem[h + 2] := 0
  mem[h + 3] := 0
  mem[h + 4] := 0
  return 0
}

/-- Clear all touched vertices in `O(st.totalCard + st.T.card + 1)` time (never scanning `V`),
returning all four memory regions completely zeroed. -/
def vsetsClearSpec : Spec (VSetCfg × VSetState) where
  pre := fun (cfg, st) args => ⨆ (h : ℕ), ⌜args = [h]⌝ * vsets h cfg st
  post := fun (cfg, _) args v => ⨆ (h : ℕ), ⌜args = [h] ∧ v = 0⌝ *
    Assn.free h 5 * Assn.free cfg.addrBase cfg.n *
    Assn.free cfg.touchedBase cfg.maxT * Assn.free cfg.poolBase cfg.poolCap

/-- Loop state index for `vsetsClear`. -/
structure VSetClearIdx where
  st : VSetState
  ts : List ℕ
  addr : List ℕ
  touched : List ℕ
  u : ℕ
  b : ℕ
  r : ℕ

private theorem vsetsClear_omeets {w : ℕ} {p : Program} {f fClear : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (vsetsClear fClear))
    (hClear : OMeets (Oracle.priv isPriv) w p fClear
      ((idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      ((vsetsClearSpec.withCost fun x _ =>
        55 * x.2.totalCard + 115 * x.2.T.card + 100).toOSpec Unit) := by
  sep_enter ⟨cfg, st⟩
  sep_words
  sep_apply vsets_eq h cfg st
  have hts_card := h_1.length_eq_card
  sep_run
  sep_while
    (fun s : VSetClearIdx =>
      (⟨[h, s.ts.length, cfg.addrBase, cfg.touchedBase, s.u, s.b, s.r], (),
        VSetInv cfg s.st s.ts s.addr s.touched,
        55 * s.st.totalCard + 115 * s.ts.length + 60,
        [h ↦ ts.length, h + 1 ↦ blockSpan st.cap ts,
          h + 2 ↦ cfg.addrBase, h + 3 ↦ cfg.touchedBase, h + 4 ↦ cfg.poolBase,
          Assn.list cfg.addrBase s.addr, Assn.list cfg.touchedBase s.touched,
          vsetsBlocks cfg.poolBase s.st.cap s.st.S s.ts,
          Assn.free (cfg.poolBase + blockSpan s.st.cap s.ts)
            (cfg.poolCap - blockSpan s.st.cap s.ts)]⟩ : OSInv Unit))
    (fun s => s.ts.length)
    from ⟨st, ts, addr, touched, 0, 0, 0⟩ with s
  · rcases s with ⟨st', ts', addr', touched', u0, b0, r0⟩
    dsimp only at hcond hinv ⊢
    obtain ⟨ts'', u, rfl⟩ : ∃ ts'' u, ts' = ts'' ++ [u] := by
      have hne : ts' ≠ [] := List.ne_nil_of_length_pos hcond
      exact ⟨ts'.dropLast, ts'.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hlen_snoc : (ts'' ++ [u]).length = ts''.length + 1 := by simp
    have haddr_len := hinv.addr_len
    have htouch_len := hinv.touched_len
    have hlen_le := hinv.len_le
    have hspan_le := hinv.span_le
    have hu_lt : u < cfg.n := hinv.lt_n u (by simp)
    have hu_T : u ∈ st'.T := hinv.mem_ts_iff.mp (by simp)
    have ht_last : touched'[ts''.length]'(by rw [htouch_len]; wr_omega) = u := by
      have ht := hinv.touched_active ts''.length (by simp)
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at ht
      rwa [List.getD_eq_getElem _ _ (by rw [htouch_len]; wr_omega)] at ht
    have ha_u : addr'[u]'(by rw [haddr_len]; exact hu_lt) =
        cfg.poolBase + blockSpan st'.cap ts'' := by
      have ha := hinv.addr_active ts''.length (by simp)
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
        List.take_left'] at ha
      rwa [List.getD_eq_getElem _ _ (by rw [haddr_len]; exact hu_lt)] at ha
    have hblk_snoc : vsetsBlocks cfg.poolBase st'.cap st'.S (ts'' ++ [u]) =
        vsetsBlocks cfg.poolBase st'.cap st'.S ts'' *
        idxSet (cfg.poolBase + blockSpan st'.cap ts'') (st'.cap u) (shiftDown (st'.S u)) :=
      vsetsBlocks_snoc cfg.poolBase st'.cap st'.S ts'' u
    sep_apply hblk_snoc
    have hpos_u : ∀ y ∈ st'.S u, 1 ≤ y := fun y hy =>
      (hinv.subset_Icc u (by simp) y hy).1
    have hcard_u : (shiftDown (st'.S u)).card = (st'.S u).card := card_shiftDown hpos_u
    have hpop := hinv.pop
    dsimp only at hpop
    have hnotu : u ∉ ts'' := by
      have hnd := hinv.nodup; rw [List.nodup_append] at hnd
      exact fun hm => hnd.2.2 u hm u (List.mem_cons_self ..) rfl
    have hblks_upd : vsetsBlocks cfg.poolBase st'.cap st'.S ts'' =
        vsetsBlocks cfg.poolBase st'.cap (Function.update st'.S u ∅) ts'' :=
      vsetsBlocks_congr (fun _ _ => rfl) fun v hv =>
        (Function.update_of_ne (fun heq : v = u => hnotu (heq ▸ hv)) _ _).symm
    have hspan_snoc : blockSpan st'.cap (ts'' ++ [u]) =
        blockSpan st'.cap ts'' + (2 * st'.cap u + 2) := by
      rw [blockSpan_append]; simp
    have hfree_merge :
        Assn.free (cfg.poolBase + blockSpan st'.cap ts'') (2 * st'.cap u + 2) *
        Assn.free (cfg.poolBase + blockSpan st'.cap (ts'' ++ [u]))
          (cfg.poolCap - blockSpan st'.cap (ts'' ++ [u])) =
        Assn.free (cfg.poolBase + blockSpan st'.cap ts'')
          (cfg.poolCap - blockSpan st'.cap ts'') := by
      rw [hspan_snoc, ← Nat.add_assoc, ← Assn.free_add']
      congr 1; wr_omega
    have htot := VSetState.totalCard_pop hu_T
    sep_step; sep_step
    have hkeq : k = ts''.length := by wr_omega
    subst hkeq
    rw [ht_last]
    sep_step
    rw [ha_u]
    sep_run
    sep_apply hblks_upd
    sep_apply hfree_merge
    sep_exists (⟨⟨st'.T.erase u, st'.cap, Function.update st'.S u ∅⟩,
      ts'', addr'.set u 0, touched'.set ts''.length 0, u,
      cfg.poolBase + blockSpan st'.cap ts'', 0⟩ : VSetClearIdx)
  · rcases s with ⟨st', ts', addr', touched', u0, b0, r0⟩
    dsimp only at hcond hinv ⊢
    have hnil : ts' = [] := List.eq_nil_of_length_eq_zero (by wr_omega)
    subst hnil
    rw [hinv.addr_eq_replicate_of_nil, hinv.touched_eq_replicate_of_nil]
    simp only [blockSpan_nil, vsetsBlocks_nil, add_zero, Nat.sub_zero]
    sep_run
    rw [← Assn.free, ← Assn.free]
    sep_apply free_of_vsetsHeader_zero h
    sep_entail

theorem vsetsClear_meetsPriv {w : ℕ} {p : Program} {f fClear : ℕ}
    (hp : p.procs[f]? = some (vsetsClear fClear))
    (hClear : MeetsPriv w p fClear (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45)) :
    MeetsPriv w p f (vsetsClearSpec.withCost fun x _ =>
      55 * x.2.totalCard + 115 * x.2.T.card + 100) :=
  fun isPriv => vsetsClear_omeets isPriv hp (hClear isPriv)

theorem vsetsClear_meets {w : ℕ} {p : Program} {f fClear : ℕ}
    (hp : p.procs[f]? = some (vsetsClear fClear))
    (hClear : Meets w p fClear (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45)) :
    Meets w p f (vsetsClearSpec.withCost fun x _ =>
      55 * x.2.totalCard + 115 * x.2.T.card + 100) :=
  meets_iff_omeets_none.mpr
    (vsetsClear_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hClear))

/-! ### Costs up to a constant -/

variable {w : ℕ} {p : Program} {f : ℕ}

theorem vsetsFillAll_meetsPrivO {fFill : ℕ} (hp : p.procs[f]? = some (vsetsFillAll fFill))
    (hFill : MeetsPriv w p fFill (idxSetFillAllSpec.withCost fun N _ => 45 * N + 30)) :
    MeetsPrivO w p f vsetsFillAllSpec fun x _ => x.2.1.cap x.2.2 + 1 :=
  MeetsPrivO.of_meetsPriv (vsetsFillAll_meetsPriv hp hFill) (by wram_dominated)

theorem vsetsFillAll_meetsO {fFill : ℕ} (hp : p.procs[f]? = some (vsetsFillAll fFill))
    (hFill : Meets w p fFill (idxSetFillAllSpec.withCost fun N _ => 45 * N + 30)) :
    MeetsO w p f vsetsFillAllSpec fun x _ => x.2.1.cap x.2.2 + 1 :=
  MeetsO.of_meets (vsetsFillAll_meets hp hFill) (by wram_dominated)

theorem vsetsClear_meetsPrivO {fClear : ℕ} (hp : p.procs[f]? = some (vsetsClear fClear))
    (hClear : MeetsPriv w p fClear (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45)) :
    MeetsPrivO w p f vsetsClearSpec fun x _ => x.2.totalCard + x.2.T.card + 1 :=
  MeetsPrivO.of_meetsPriv (vsetsClear_meetsPriv hp hClear) (by wram_dominated)

theorem vsetsClear_meetsO {fClear : ℕ} (hp : p.procs[f]? = some (vsetsClear fClear))
    (hClear : Meets w p fClear (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45)) :
    MeetsO w p f vsetsClearSpec fun x _ => x.2.totalCard + x.2.T.card + 1 :=
  MeetsO.of_meets (vsetsClear_meets hp hClear) (by wram_dominated)

/-! ### The module -/

/-- All vertex-block procedures, by name (calling `idxSetMod` procedures by name). -/
def vsetsMod : Module String :=
  ⟨[("vsetsInit", fun _ => vsetsInit),
    ("vsetsTouch", fun idx => vsetsTouch (idx "idxSetInit")),
    ("vsetsInsert", fun idx => vsetsInsert (idx "idxSetCap") (idx "idxSetInsert")),
    ("vsetsDelete", fun idx => vsetsDelete (idx "idxSetDelete")),
    ("vsetsMem", fun idx => vsetsMem (idx "idxSetMem")),
    ("vsetsSize", fun idx => vsetsSize (idx "idxSetSize")),
    ("vsetsAny", fun idx => vsetsAny (idx "idxSetGet")),
    ("vsetsFillAll", fun idx => vsetsFillAll (idx "idxSetFillAll")),
    ("vsetsClear", fun idx => vsetsClear (idx "idxSetClear"))]⟩

theorem vsetsMod_noRand : vsetsMod.NoRand := by
  unfold vsetsMod; wram_no_rand

/-- Every procedure of `vsetsMod` meets its `MeetsPrivO` specification in any program that places
both `idxSetMod` and `vsetsMod`. -/
theorem vsetsMod_meetsPrivO {idx : String → ℕ}
    (hi : idxSetMod.Placed p idx) (hv : vsetsMod.Placed p idx) :
    MeetsPrivO w p (idx "vsetsInit") vsetsInitSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "vsetsTouch") vsetsTouchSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "vsetsInsert") vsetsInsertSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "vsetsDelete") vsetsDeleteSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "vsetsMem") vsetsMemSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "vsetsSize") vsetsSizeSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "vsetsAny") vsetsAnySpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "vsetsFillAll") vsetsFillAllSpec (fun x _ => x.2.1.cap x.2.2 + 1) ∧
    MeetsPrivO w p (idx "vsetsClear") vsetsClearSpec (fun x _ => x.2.totalCard + x.2.T.card + 1) := by
  have hInit := idxSetInit_meetsPriv (w := w) (hi.get (n := "idxSetInit") (b := fun _ => idxSetInit) (by simp [idxSetMod]))
  have hCap := idxSetCap_meetsPriv (w := w) (hi.get (n := "idxSetCap") (b := fun _ => idxSetCap) (by simp [idxSetMod]))
  have hIns := idxSetInsert_meetsPriv (w := w) (hi.get (n := "idxSetInsert") (b := fun _ => idxSetInsert) (by simp [idxSetMod]))
  have hDel := idxSetDelete_meetsPriv (w := w) (hi.get (n := "idxSetDelete") (b := fun _ => idxSetDelete) (by simp [idxSetMod]))
  have hMem := idxSetMem_meetsPriv (w := w) (hi.get (n := "idxSetMem") (b := fun _ => idxSetMem) (by simp [idxSetMod]))
  have hSize := idxSetSize_meetsPriv (w := w) (hi.get (n := "idxSetSize") (b := fun _ => idxSetSize) (by simp [idxSetMod]))
  have hGet := idxSetGet_meetsPriv (w := w) (hi.get (n := "idxSetGet") (b := fun _ => idxSetGet) (by simp [idxSetMod]))
  have hFill := idxSetFillAll_meetsPriv (w := w) (hi.get (n := "idxSetFillAll") (b := fun _ => idxSetFillAll) (by simp [idxSetMod]))
  have hClear := idxSetClear_meetsPriv (w := w) (hi.get (n := "idxSetClear") (b := fun _ => idxSetClear) (by simp [idxSetMod]))
  exact
    ⟨vsetsInit_meetsPrivO (hv.get (n := "vsetsInit") (b := fun _ => vsetsInit) (by simp [vsetsMod])),
     vsetsTouch_meetsPrivO (hv.get (n := "vsetsTouch") (b := fun idx => vsetsTouch (idx "idxSetInit")) (by simp [vsetsMod])) hInit,
     vsetsInsert_meetsPrivO (hv.get (n := "vsetsInsert") (b := fun idx => vsetsInsert (idx "idxSetCap") (idx "idxSetInsert")) (by simp [vsetsMod])) hCap hIns,
     vsetsDelete_meetsPrivO (hv.get (n := "vsetsDelete") (b := fun idx => vsetsDelete (idx "idxSetDelete")) (by simp [vsetsMod])) hDel,
     vsetsMem_meetsPrivO (hv.get (n := "vsetsMem") (b := fun idx => vsetsMem (idx "idxSetMem")) (by simp [vsetsMod])) hMem,
     vsetsSize_meetsPrivO (hv.get (n := "vsetsSize") (b := fun idx => vsetsSize (idx "idxSetSize")) (by simp [vsetsMod])) hSize,
     vsetsAny_meetsPrivO (hv.get (n := "vsetsAny") (b := fun idx => vsetsAny (idx "idxSetGet")) (by simp [vsetsMod])) hGet,
     vsetsFillAll_meetsPrivO (hv.get (n := "vsetsFillAll") (b := fun idx => vsetsFillAll (idx "idxSetFillAll")) (by simp [vsetsMod])) hFill,
     vsetsClear_meetsPrivO (hv.get (n := "vsetsClear") (b := fun idx => vsetsClear (idx "idxSetClear")) (by simp [vsetsMod])) hClear⟩

/-- Every procedure of `vsetsMod` meets its `O`-specification in any program that places both
`idxSetMod` and `vsetsMod`. -/
theorem vsetsMod_meetsO {idx : String → ℕ}
    (hi : idxSetMod.Placed p idx) (hv : vsetsMod.Placed p idx) :
    MeetsO w p (idx "vsetsInit") vsetsInitSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "vsetsTouch") vsetsTouchSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "vsetsInsert") vsetsInsertSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "vsetsDelete") vsetsDeleteSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "vsetsMem") vsetsMemSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "vsetsSize") vsetsSizeSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "vsetsAny") vsetsAnySpec (fun _ _ => 1) ∧
    MeetsO w p (idx "vsetsFillAll") vsetsFillAllSpec (fun x _ => x.2.1.cap x.2.2 + 1) ∧
    MeetsO w p (idx "vsetsClear") vsetsClearSpec (fun x _ => x.2.totalCard + x.2.T.card + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := vsetsMod_meetsPrivO (w := w) hi hv
  exact ⟨h1.meetsO, h2.meetsO, h3.meetsO, h4.meetsO, h5.meetsO, h6.meetsO,
    h7.meetsO, h8.meetsO, h9.meetsO⟩

end Vizing
