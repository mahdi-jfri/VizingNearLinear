module

public import Vizing.Sec3Prog.Lemma32CopyStep
public import Vizing.Sec3Prog.Lemma32FootStep

/-!
# Frozen-base heap pinning for `lemma32AdvanceCopy` (`Lemma32PinBase`)

Proves that `lemma32AdvanceCopy` (and its callees `alg1ForFillEnds`, `alg1ForViewPrep`,
`alg1ForViewSetup`, `lemma32StepForSetup`, `lemma32StepWhile`) never modifies any cell of the
concrete frozen-base heap `h_base` satisfying `bipBaseFrozen`:

* `pinAssn P h0`: pins an assertion `P` to an exact concrete heap `h0`.
* `zeroCredit_bipBaseFrozen`: `bipBaseFrozen` holds zero credits.
* `pinAssn_bipBaseFrozen_split_m` / `pinAssn_bipBaseFrozen_join_m`: read `mem[bh + 1] = cfg.m`
  directly under `sep_step` without losing heap pinning.
* `pin_swap_heap`: swaps a post-heap's `bipBaseFrozen` witness back to the original `h_base`
  whenever `h_base.In mem'` and the remaining post-heap stays inside the remaining pre-heap's
  address domain.
* Exact domain characterizations for `Assn.list`, `Assn.free`, `pathUF`, `alg1ForPrepMem`,
  `alg1ForViewLiveMem`, `alg1CopyMem`, `copySlotMem`, and `bipView`.
* `lemma32AdvanceCopy_pin_meets`: exact `Meets` specification of `lemma32AdvanceCopy` preserving
  `pinAssn (bipBaseFrozen bh cfg G χ_base missL0) h_base`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

open EdgeGraph Bipartite

namespace Sec3

/-! ### 1. `pinAssn`, `ZeroCredit`, `pin_swap_heap`, and `Meets.run_step` -/

/-- Pin an assertion `P` to the exact concrete heap `h0`. -/
def pinAssn (P : Assn) (h0 : Heap) : Assn :=
  fun h c => h = h0 ∧ P h c

/-- Exact-heap zero-credit remainder assertion (used to temporarily split one read-only cell out
of `pinAssn (bipBaseFrozen ...)`). -/
def exactHeapAssn (h0 : Heap) : Assn :=
  fun h c => h = h0 ∧ c = 0

theorem pinAssn_le (P : Assn) (h0 : Heap) : pinAssn P h0 ≤ P :=
  fun _ _ h => h.2

theorem pinAssn_intro {P : Assn} {h0 : Heap} {c : ℤ} (hP : P h0 c) :
    pinAssn P h0 h0 c :=
  ⟨rfl, hP⟩

theorem noDebt_pinAssn {P : Assn} (hP : Assn.NoDebt P) (h0 : Heap) :
    Assn.NoDebt (pinAssn P h0) :=
  fun h c hc => hP h c hc.2

instance Affine.pinAssn {P : Assn} [hA : Affine P] {h0 : Heap} :
    Affine (pinAssn P h0) :=
  ⟨noDebt_pinAssn hA.noDebt h0⟩

instance Affine.exactHeapAssn {h0 : Heap} : Affine (exactHeapAssn h0) :=
  ⟨fun _ _ h => by rw [h.2]⟩

theorem WordFact.pinAssn {w : ℕ} {P : Assn} {Q : Prop} (h : WordFact w P Q) (h0 : Heap) :
    WordFact w (pinAssn P h0) Q :=
  fun h' c hc hok => h h' c hc.2 hok

instance AtomWords.pinAssn {w : ℕ} {P : Assn} {Q : Prop} [hA : AtomWords w P Q] {h0 : Heap} :
    AtomWords w (pinAssn P h0) Q :=
  ⟨WordFact.pinAssn hA.words h0⟩

/-- An assertion carries zero credits in every satisfying state. -/
def ZeroCredit (P : Assn) : Prop :=
  ∀ h c, P h c → c = 0

theorem zeroCredit_pure (p : Prop) : ZeroCredit ⌜p⌝ := by
  rintro _ _ ⟨_, _, rfl⟩; rfl

theorem zeroCredit_pointsTo (a v : ℕ) : ZeroCredit (a ↦ v) := by
  rintro _ _ ⟨_, rfl⟩; rfl

theorem zeroCredit_mul {P Q : Assn} (hP : ZeroCredit P) (hQ : ZeroCredit Q) :
    ZeroCredit (P * Q) := by
  rintro _ _ ⟨h1, h2, c1, c2, _, _, rfl, hp, hq⟩
  rw [hP h1 c1 hp, hQ h2 c2 hq, add_zero]

theorem zeroCredit_iSup {ι : Type*} {P : ι → Assn} (hP : ∀ i, ZeroCredit (P i)) :
    ZeroCredit (⨆ i, P i) := by
  rintro h c hc
  simp only [Assn.iSup_apply] at hc
  obtain ⟨i, hi⟩ := hc
  exact hP i h c hi

theorem zeroCredit_list (a : ℕ) (l : List ℕ) : ZeroCredit (Assn.list a l) := by
  induction l generalizing a with
  | nil => rintro _ _ ⟨_, rfl⟩; rfl
  | cons x xs ih =>
    rw [Assn.list_cons]
    exact zeroCredit_mul (zeroCredit_pointsTo a x) (ih (a + 1))

theorem zeroCredit_free (a k : ℕ) : ZeroCredit (Assn.free a k) :=
  zeroCredit_list a (List.replicate k 0)

theorem zeroCredit_idxSetList (b n : ℕ) (L : List ℕ) : ZeroCredit (idxSetList b n L) := by
  rw [idxSetList_eq]
  refine zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => ?_
  exact zeroCredit_mul
    (zeroCredit_mul
      (zeroCredit_mul
        (zeroCredit_mul (zeroCredit_pure _) (zeroCredit_pointsTo _ _))
        (zeroCredit_pointsTo _ _))
      (zeroCredit_list _ _))
    (zeroCredit_list _ _)

theorem zeroCredit_vsetsBlocksList (pool : ℕ) (cap : ℕ → ℕ) (L : ℕ → List ℕ) (ts : List ℕ) :
    ZeroCredit (vsetsBlocksList pool cap L ts) := by
  induction ts generalizing pool with
  | nil => rintro _ _ ⟨_, rfl⟩; rfl
  | cons u us ih =>
    simp only [vsetsBlocksList]
    exact zeroCredit_mul (zeroCredit_idxSetList _ _ _) (ih _)

theorem zeroCredit_vsetsFrozen (h : ℕ) (cfg : VSetCfg) (st : VSetState) (L : ℕ → List ℕ) :
    ZeroCredit (vsetsFrozen h cfg st L) := by
  unfold vsetsFrozen
  refine zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => ?_
  repeat (first | apply zeroCredit_mul | apply zeroCredit_pure | apply zeroCredit_pointsTo |
    apply zeroCredit_list | apply zeroCredit_vsetsBlocksList)

theorem zeroCredit_colorCount (a M maxC : ℕ) (cnt : ℕ → ℕ) :
    ZeroCredit (colorCount a M maxC cnt) := by
  unfold colorCount
  refine zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
    zeroCredit_iSup fun _ => ?_
  repeat (first | apply zeroCredit_mul | apply zeroCredit_pure | apply zeroCredit_pointsTo |
    apply zeroCredit_list)

theorem zeroCredit_bipBaseHeader (h : ℕ) (cfg : BipBaseCfg) :
    ZeroCredit (bipBaseHeader h cfg) := by
  unfold bipBaseHeader
  exact zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
    (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
    (zeroCredit_mul (zeroCredit_pointsTo _ _) (zeroCredit_pointsTo _ _))
    (zeroCredit_pointsTo _ _)) (zeroCredit_pointsTo _ _)) (zeroCredit_pointsTo _ _))
    (zeroCredit_pointsTo _ _)) (zeroCredit_pointsTo _ _)) (zeroCredit_pointsTo _ _))
    (zeroCredit_pointsTo _ _)) (zeroCredit_pointsTo _ _)) (zeroCredit_pointsTo _ _))
    (zeroCredit_pointsTo _ _)

theorem zeroCredit_bipBaseFrozen (h : ℕ) (cfg : BipBaseCfg) (G : EdgeGraph (Fin cfg.n) (Fin cfg.m))
    (χ : Fin cfg.m → Option ℕ) (missL0 : ℕ → List ℕ) :
    ZeroCredit (bipBaseFrozen h cfg G χ missL0) := by
  unfold bipBaseFrozen
  refine zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
    zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => zeroCredit_iSup fun _ =>
    zeroCredit_iSup fun _ => zeroCredit_iSup fun _ => ?_
  exact zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
    (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
    (zeroCredit_mul (zeroCredit_pure _) (zeroCredit_bipBaseHeader _ _))
    (zeroCredit_list _ _)) (zeroCredit_list _ _)) (zeroCredit_list _ _))
    (zeroCredit_list _ _)) (zeroCredit_colorCount _ _ _ _)) (zeroCredit_list _ _))
    (zeroCredit_list _ _)) (zeroCredit_list _ _)) (zeroCredit_vsetsFrozen _ _ _ _)

theorem bipBaseFrozen_bh1_some {bh : ℕ} {cfg : BipBaseCfg}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ : Fin cfg.m → Option ℕ} {missL0 : ℕ → List ℕ}
    {h_base : Heap} {c : ℤ} (hf : bipBaseFrozen bh cfg G χ missL0 h_base c) :
    h_base (bh + 1) = some cfg.m := by
  let mem : ℕ → ℕ := fun a => (h_base a).getD 0
  have hin : h_base.In mem := fun a v hav => by simp [mem, hav]
  have hraw := BaseRawOk.of_bipBaseFrozen hf hin
  have hne := hraw.hdr_in 1 (by omega)
  have hval := hraw.hdr_vals.1
  cases h1 : h_base (bh + 1) with
  | none => exact absurd h1 hne
  | some v =>
    have hv : v = cfg.m := by simpa [mem, h1] using hval
    rw [hv]

/-- Split `bh + 1 ↦ cfg.m` out of `pinAssn (bipBaseFrozen ...)` so `sep_step` can read
`m := mem[bh + 1]` without losing the concrete heap witness `h_base`. -/
theorem pinAssn_bipBaseFrozen_split_m (bh : ℕ) (cfg : BipBaseCfg)
    (G : EdgeGraph (Fin cfg.n) (Fin cfg.m)) (χ : Fin cfg.m → Option ℕ)
    (missL0 : ℕ → List ℕ) (h_base : Heap) :
    pinAssn (bipBaseFrozen bh cfg G χ missL0) h_base ≤
      ⌜h_base (bh + 1) = some cfg.m ∧ bipBaseFrozen bh cfg G χ missL0 h_base 0⌝ *
      (bh + 1 ↦ cfg.m) *
      exactHeapAssn (fun a => if a = bh + 1 then none else h_base a) := by
  rintro h c ⟨heq, hb⟩
  subst h
  have hc0 : c = 0 := zeroCredit_bipBaseFrozen bh cfg G χ missL0 h_base c hb
  subst hc0
  have hm : h_base (bh + 1) = some cfg.m := bipBaseFrozen_bh1_some hb
  set h_rem : Heap := fun a => if a = bh + 1 then none else h_base a
  have hd : (Heap.single (bh + 1) cfg.m).Disjoint h_rem := fun a => by
    by_cases ha : a = bh + 1
    · subst ha; exact Or.inr (by simp [h_rem])
    · exact Or.inl (by simp [Heap.single, ha])
  have hu : (Heap.single (bh + 1) cfg.m).union h_rem = h_base := by
    funext a
    rw [Heap.union_apply]
    by_cases ha : a = bh + 1
    · subst ha; simp [Heap.single, hm]
    · simp [Heap.single, h_rem, ha]
  refine ⟨Heap.single (bh + 1) cfg.m, h_rem, 0, 0, hd, hu.symm, rfl, ?_, ⟨rfl, rfl⟩⟩
  rw [Assn.pure_mul_apply]
  exact ⟨⟨hm, hb⟩, rfl, rfl⟩

/-- Rejoin `bh + 1 ↦ cfg.m` with `exactHeapAssn` back into `pinAssn (bipBaseFrozen ...)`. -/
theorem pinAssn_bipBaseFrozen_join_m {bh : ℕ} {cfg : BipBaseCfg}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ : Fin cfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {h_base : Heap}
    (hm : h_base (bh + 1) = some cfg.m) (hb : bipBaseFrozen bh cfg G χ missL0 h_base 0) :
    (bh + 1 ↦ cfg.m) *
    exactHeapAssn (fun a => if a = bh + 1 then none else h_base a) ≤
      pinAssn (bipBaseFrozen bh cfg G χ missL0) h_base := by
  rintro _ _ ⟨h1, h2, c1, c2, _, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have hu : (Heap.single (bh + 1) cfg.m).union (fun a => if a = bh + 1 then none else h_base a) = h_base := by
    funext a
    rw [Heap.union_apply]
    by_cases ha : a = bh + 1
    · subst ha; simp [Heap.single, hm]
    · simp [Heap.single, ha]
  rw [hu, add_zero]
  exact ⟨rfl, hb⟩

/-- Core heap-swapping lemma: if `h_base` is preserved in `mem'` and every cell of `h_rest'`
lies inside the domain of `h_rest` (which was disjoint from `h_base`), then replacing `h_base'`
by `h_base` produces a valid, disjoint, in-memory, `AddrOk` post-heap `h_base.union h_rest'`. -/
theorem pin_swap_heap {w : ℕ} {h_base h_rest hf h_base' h_rest' h_gc : Heap} {mem' : ℕ → ℕ}
    (hd_pre : h_base.Disjoint h_rest)
    (hd_fr : (h_base.union h_rest).Disjoint hf)
    (hok_pre : (h_base.union h_rest).AddrOk w)
    (hd_post1 : h_base'.Disjoint h_rest')
    (hd_post2 : (h_base'.union h_rest').Disjoint h_gc)
    (hd_post_fr : ((h_base'.union h_rest').union h_gc).Disjoint hf)
    (hin_post : (((h_base'.union h_rest').union h_gc).union hf).In mem')
    (hok_post : ((h_base'.union h_rest').union h_gc).AddrOk w)
    (hbase_in' : h_base.In mem')
    (hdom : ∀ a, h_rest' a ≠ none → h_rest a ≠ none) :
    h_base.Disjoint h_rest' ∧
    (h_base.union h_rest').Disjoint hf ∧
    ((h_base.union h_rest').union hf).In mem' ∧
    (h_base.union h_rest').AddrOk w := by
  have hd_br' : h_base.Disjoint h_rest' := fun a => by
    by_cases hr : h_rest' a = none
    · exact Or.inr hr
    · exact Or.inl ((hd_pre a).resolve_right (hdom a hr))
  have hd_b_hf : h_base.Disjoint hf := (Heap.disjoint_union_left.mp hd_fr).1
  have hd_r'_hf : h_rest'.Disjoint hf :=
    (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_post_fr).1).2
  have hd_new_hf : (h_base.union h_rest').Disjoint hf :=
    Heap.disjoint_union_left.mpr ⟨hd_b_hf, hd_r'_hf⟩
  have hin_all := (Heap.in_union hd_post_fr).mp hin_post
  have hin_br' := (Heap.in_union hd_post2).mp hin_all.1
  have hin_r' : h_rest'.In mem' := ((Heap.in_union hd_post1).mp hin_br'.1).2
  have hin_new : ((h_base.union h_rest').union hf).In mem' :=
    (Heap.in_union hd_new_hf).mpr ⟨(Heap.in_union hd_br').mpr ⟨hbase_in', hin_r'⟩, hin_all.2⟩
  have hok_b : h_base.AddrOk w := (Heap.addrOk_union.mp hok_pre).1
  have hok_r' : h_rest'.AddrOk w :=
    (Heap.addrOk_union.mp (Heap.addrOk_union.mp hok_post).1).2
  have hok_new : (h_base.union h_rest').AddrOk w :=
    Heap.addrOk_union.mpr ⟨hok_b, hok_r'⟩
  exact ⟨hd_br', hd_new_hf, hin_new, hok_new⟩

/-- Lift a `Meets` proof across an actual `Runs` execution, extracting the post-heap `h_own'`
disjoint from any frame `h_fr` along with `h_fr.In st'.mem` and `WordsOk w st'`. -/
theorem Meets.run_step {w : ℕ} {p : Program} {ω : ℕ → Bool} {f : ℕ} {α : Type*}
    {S : Spec α} {x : α} {args : List ℕ} {body : Stmt}
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {k : ℕ}
    {h_own h_fr : Heap} {c : ℤ}
    (hM : Meets w p f S) (hp : p.procs[f]? = some body)
    (hpre : S.pre x args h_own c)
    (hd : h_own.Disjoint h_fr) (hin : (h_own.union h_fr).In mem)
    (hok : h_own.AddrOk w) (hw : WordsOk w (startState args mem pos))
    (hrun : Runs w p ω body (startState args mem pos) o st' k) :
    ∃ h_own' c', (S.post x args o.value * Assn.gc) h_own' c' ∧
      h_own'.Disjoint h_fr ∧ (h_own'.union h_fr).In st'.mem ∧
      h_own'.AddrOk w ∧ WordsOk w st' ∧ (k : ℤ) + c' ≤ c := by
  obtain ⟨body', hp', htri⟩ := hM
  rw [hp] at hp'; cases hp'
  have hP : (⌜(startState args mem pos).regs = argRegs args⌝ * S.pre x args) h_own c := by
    rw [Assn.pure_mul_apply]; exact ⟨rfl, hpre⟩
  obtain ⟨o', st'', k', h', c', hrun', hpost, hd', hin', hok', hcost⟩ :=
    htri x args (startState args mem pos) ω h_own h_fr c hP hd hin hok hw
  obtain ⟨rfl, rfl, rfl⟩ := Runs.det hrun hrun'
  exact ⟨h', c', hpost, hd', hin', hok', (Runs.wordsOk hrun hw).1, hcost⟩

theorem wordsOk_startState_of_evalArgs {w : ℕ} {st : State} {args : List Expr} {vs : List ℕ}
    (hw : WordsOk w st) (he : evalArgs w st args = some vs) :
    WordsOk w (startState vs st.mem st.pos) := by
  refine wordsOk_startState (fun v hv => ?_) hw.2
  induction args generalizing vs with
  | nil => simp [evalArgs] at he; subst he; simp at hv
  | cons e es ih =>
    simp only [evalArgs] at he
    cases he1 : e.eval w st with
    | none => simp [he1] at he
    | some x =>
      simp only [he1] at he
      cases he2 : evalArgs w st es with
      | none => simp [he2] at he
      | some xs =>
        simp only [he2, Option.some.injEq] at he
        subst he
        rcases List.mem_cons.mp hv with rfl | hxs
        · exact Expr.eval_lt hw.1 hw.2 he1
        · exact ih he2 hxs

theorem wordsOk_assign {w : ℕ} {st : State} (r : ℕ) {v : ℕ} {e : Expr}
    (hw : WordsOk w st) (he : e.eval w st = some v) :
    WordsOk w { st with regs := Function.update st.regs r v } :=
  ⟨fun i => by
    by_cases hi : i = r
    · subst hi; simp [Expr.eval_lt hw.1 hw.2 he]
    · simp [Function.update_of_ne hi, hw.1 i],
   hw.2⟩

theorem wordsOk_call_ret {w : ℕ} {st sc : State} (r : ℕ) {v : ℕ}
    (hw : WordsOk w st) (hwc : WordsOk w sc) (hv : v < 2 ^ w) :
    WordsOk w { mem := sc.mem, regs := Function.update st.regs r v, pos := sc.pos } :=
  ⟨fun i => by
    by_cases hi : i = r
    · subst hi; simp [hv]
    · simp [Function.update_of_ne hi, hw.1 i],
   hwc.2⟩

theorem zeroCredit_alg1CopyMem (cs : ℕ) (ccfg : Alg1CopyCfg) {n m : ℕ}
    (G : EdgeGraph (Fin n) (Fin m)) (phiL cL : List (Fin m)) (remCap trunc : ℕ) :
    ZeroCredit (alg1CopyMem cs ccfg G phiL cL remCap trunc) := by
  rw [alg1CopyMem_unfold]; unfold alg1CopyHdr
  exact zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul
    (zeroCredit_mul (zeroCredit_mul (zeroCredit_mul (zeroCredit_pure _) (zeroCredit_list _ _))
    (zeroCredit_list _ _)) (zeroCredit_list _ _)) (zeroCredit_list _ _)) (zeroCredit_list _ _))
    (zeroCredit_free _ _)) (zeroCredit_free _ _)) (zeroCredit_free _ _)

private theorem list_get_in {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hl : Assn.list a l h c) (hin : h.In mem) {i : ℕ} (hi : i < l.length) :
    mem (a + i) = l[i]'hi := by
  induction l generalizing a h c i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [Assn.list_cons] at hl
    obtain ⟨h1, h2, _, _, hd, rfl, _, ⟨rfl, _⟩, h2'⟩ := hl
    obtain ⟨hin1, hin2⟩ := (Heap.in_union hd).mp hin
    cases i with
    | zero => simpa using hin1 a x (by simp [Heap.single])
    | succ j =>
      have := ih h2' hin2 (i := j) (by simpa using hi)
      rw [show a + (j + 1) = a + 1 + j by omega]
      exact this

private theorem eval_add_mul_const_reg {w : ℕ} {st : State} {r1 k r2 v : ℕ}
    (h : Expr.eval w st (.bin .add (.reg r1) (.bin .mul (.const k) (.reg r2))) = some v) :
    v = st.regs r1 + k * st.regs r2 := by
  obtain ⟨x, y, hx, hy, hv⟩ := eval_bin_eq h
  obtain ⟨a, b, ha, hb, hy'⟩ := eval_bin_eq hy
  simp only [Expr.eval, Option.some.injEq] at hx hb
  have ha' := eval_const_eq ha
  rw [hv, ← hx, hy', ha', ← hb]; rfl

private theorem eval_add_mul_reg_reg {w : ℕ} {st : State} {r1 r2 r3 v : ℕ}
    (h : Expr.eval w st (.bin .add (.reg r1) (.bin .mul (.reg r2) (.reg r3))) = some v) :
    v = st.regs r1 + st.regs r2 * st.regs r3 := by
  obtain ⟨x, y, hx, hy, hv⟩ := eval_bin_eq h
  obtain ⟨a, b, ha, hb, hy'⟩ := eval_bin_eq hy
  simp only [Expr.eval, Option.some.injEq] at hx ha hb
  rw [hv, ← hx, hy', ← ha, ← hb]; rfl

private theorem m_le_sq_pin (n m : ℕ) : m ≤ (n + m + 2) ^ 2 := by
  have : m ≤ (n + m + 2) * (n + m + 2) := by nlinarith
  simpa only [sq] using this

private theorem ten_m_mul_le_sq_pin (n m : ℕ) : 10 * m * (34 * m + 1) ≤ 1000 * (n + m + 2) ^ 2 := by
  have : 10 * m * (34 * m + 1) ≤ 1000 * ((n + m + 2) * (n + m + 2)) := by nlinarith
  simpa only [sq] using this

private theorem state_eq_startState {st : State} {args : List ℕ} (hρ : st.regs = argRegs args) :
    st = startState args st.mem st.pos := by
  cases st; simp only [startState] at hρ ⊢; exact congrArg (State.mk _ · _) hρ

/-! ### 2. Exact heap domains of our data structures -/

theorem pointsTo_dom {a v : ℕ} {h : Heap} {c : ℤ} (hp : (a ↦ v) h c) (x : ℕ) :
    h x ≠ none ↔ x = a := by
  rcases hp with ⟨rfl, _⟩
  simp [Heap.single]

theorem pure_dom {p : Prop} {h : Heap} {c : ℤ} (hp : ⌜p⌝ h c) (x : ℕ) :
    h x = none := by
  rcases hp with ⟨_, rfl, _⟩; rfl

theorem credit_dom {k : ℤ} {h : Heap} {c : ℤ} (hc : ($ k) h c) (x : ℕ) :
    h x = none := by
  rcases hc with ⟨rfl, _⟩; rfl

theorem union_ne_none_iff {h₁ h₂ : Heap} (x : ℕ) :
    (h₁.union h₂) x ≠ none ↔ h₁ x ≠ none ∨ h₂ x ≠ none := by
  rw [Heap.union_apply]
  cases h₁ x <;> simp

theorem list_dom {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ} (hl : Assn.list a l h c) (x : ℕ) :
    h x ≠ none ↔ a ≤ x ∧ x < a + l.length := by
  induction l generalizing a h c with
  | nil =>
    rcases hl with ⟨rfl, _⟩
    simp
  | cons v vs ih =>
    rw [Assn.list_cons] at hl
    obtain ⟨h1, h2, c1, c2, _, rfl, _, hp, hvs⟩ := hl
    rw [union_ne_none_iff, pointsTo_dom hp, ih hvs]
    simp only [List.length_cons]
    omega

theorem free_dom {a k : ℕ} {h : Heap} {c : ℤ} (hf : Assn.free a k h c) (x : ℕ) :
    h x ≠ none ↔ a ≤ x ∧ x < a + k := by
  simpa [List.length_replicate] using list_dom hf x

theorem pathUF_dom {a V : ℕ} {st : PathUFState} {h : Heap} {c : ℤ}
    (hp : pathUF a V st h c) (x : ℕ) :
    h x ≠ none ↔ a ≤ x ∧ x < a + 7 * V := by
  simp only [pathUF, Assn.iSup_apply] at hp
  obtain ⟨arr, d, h1⟩ := hp
  obtain ⟨hI, harr⟩ := Assn.pure_mul_apply.mp h1
  unfold pathUFArraysAssn at harr
  obtain ⟨h6, h7, _, _, _, rfl, _, h6', h7'⟩ := harr
  obtain ⟨h5, h6a, _, _, _, rfl, _, h5', h6a'⟩ := h6'
  obtain ⟨h4, h5a, _, _, _, rfl, _, h4', h5a'⟩ := h5'
  obtain ⟨h3, h4a, _, _, _, rfl, _, h3', h4a'⟩ := h4'
  obtain ⟨h2, h3a, _, _, _, rfl, _, h2', h3a'⟩ := h3'
  obtain ⟨h1a, h2a, _, _, _, rfl, _, h1a', h2a'⟩ := h2'
  simp only [union_ne_none_iff, list_dom h1a', list_dom h2a', list_dom h3a',
    list_dom h4a', list_dom h5a', list_dom h6a', list_dom h7',
    hI.parent_len, hI.size_len, hI.relFlip_len, hI.end1_len, hI.end2_len,
    hI.miss1_len, hI.miss2_len]
  omega

theorem alg1ForPrepMem_dom {forScr m kAB : ℕ} {eList abBits eu ev actBuf lu lv : List ℕ}
    {h : Heap} {c : ℤ}
    (heL : eList.length ≤ m) (habL : abBits.length = kAB) (hkAB : kAB ≤ m)
    (heuL : eu.length = eList.length) (hevL : ev.length = eList.length)
    (hactL : actBuf.length = 2 * eList.length) (hluL : lu.length = eList.length)
    (hlvL : lv.length = eList.length)
    (hp : alg1ForPrepMem forScr m kAB eList abBits eu ev actBuf lu lv h c) (x : ℕ) :
    h x ≠ none ↔ forScr + 1 ≤ x ∧ x < forScr + (8 * m + 2) := by
  unfold alg1ForPrepMem alg1PrepABMem alg1PrepEndsMem alg1PrepMapMem at hp
  obtain ⟨h12, h3, _, _, _, rfl, _, h12', h3'⟩ := hp
  obtain ⟨h1, h2, _, _, _, rfl, _, h1', h2'⟩ := h12'
  obtain ⟨ha3, ha4, _, _, _, rfl, _, ha3', ha4'⟩ := h1'
  obtain ⟨ha2, ha2b, _, _, _, rfl, _, ha2', ha2b'⟩ := ha3'
  obtain ⟨ha1, ha1b, _, _, _, rfl, _, ha1', ha1b'⟩ := ha2'
  obtain ⟨hb3, hb4, _, _, _, rfl, _, hb3', hb4'⟩ := h2'
  obtain ⟨hb2, hb2b, _, _, _, rfl, _, hb2', hb2b'⟩ := hb3'
  obtain ⟨hb1, hb1b, _, _, _, rfl, _, hb1', hb1b'⟩ := hb2'
  obtain ⟨hc5, hc6, _, _, _, rfl, _, hc5', hc6'⟩ := h3'
  obtain ⟨hc4, hc4b, _, _, _, rfl, _, hc4', hc4b'⟩ := hc5'
  obtain ⟨hc3, hc3b, _, _, _, rfl, _, hc3', hc3b'⟩ := hc4'
  obtain ⟨hc2, hc2b, _, _, _, rfl, _, hc2', hc2b'⟩ := hc3'
  obtain ⟨hc1, hc1b, _, _, _, rfl, _, hc1', hc1b'⟩ := hc2'
  simp only [union_ne_none_iff, list_dom ha1', free_dom ha1b', list_dom ha2b', free_dom ha4',
    list_dom hb1', free_dom hb1b', list_dom hb2b', free_dom hb4',
    list_dom hc1', free_dom hc1b', list_dom hc2b', free_dom hc3b', list_dom hc4b', free_dom hc6']
  omega

theorem alg1ForViewLiveMem_dom {vNodeBase forScr n m Δ α β : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {Φ₀ : Finset (Fin m)} {χ_mid : Fin m → Option ℕ}
    {L : ForViewLiveState G Δ α β} {h : Heap} {c : ℤ}
    (hInv : ForViewLiveInv G Δ α β Φ₀ χ_mid L)
    (hm : alg1ForViewLiveMem vNodeBase forScr n m L h c) (x : ℕ) :
    h x ≠ none ↔ (vNodeBase ≤ x ∧ x < vNodeBase + n) ∨
      (forScr ≤ x ∧ x < forScr + alg1ForScratchSize m) := by
  have hK_le : L.M.K ≤ m := hInv.K_le
  have hsum : L.kAB + L.kPhi = L.M.K := hInv.pufInv.sum_eq
  have hV_le : L.M.V ≤ 2 * m := by have := hInv.vNodeInv.v_le_cap; omega
  have hvNodeL : L.vNode.length = n := hInv.vNodeInv.vNode_len
  have hactBufL : L.actBuf.length = 2 * L.M.K := hInv.vNodeInv.actBuf_len
  have heIdL : L.M.edgeId.length = L.M.K := L.M.edgeId_len
  have hluL : L.M.edgeLU.length = L.M.K := L.M.edgeLU_len
  have hlvL : L.M.edgeLV.length = L.M.K := L.M.edgeLV_len
  have hebL : L.eb.length = L.M.K := hInv.pufInv.graphInv.edgeBase_len
  have hactL : L.act.length = L.kPhi := hInv.pufInv.act_len
  have hincL : L.inc.length = L.M.V := hInv.pufInv.inc_len
  unfold alg1ForViewLiveMem at hm
  obtain ⟨h13, h14, _, _, _, rfl, _, h13', h14'⟩ := hm
  obtain ⟨h12, h13b, _, _, _, rfl, _, h12', h13b'⟩ := h13'
  obtain ⟨h11, h12b, _, _, _, rfl, _, h11', h12b'⟩ := h12'
  obtain ⟨h10, h11b, _, _, _, rfl, _, h10', h11b'⟩ := h11'
  obtain ⟨h9, h10b, _, _, _, rfl, _, h9', h10b'⟩ := h10'
  obtain ⟨h8, h9b, _, _, _, rfl, _, h8', h9b'⟩ := h9'
  obtain ⟨h7, h8b, _, _, _, rfl, _, h7', h8b'⟩ := h8'
  obtain ⟨h6, h7b, _, _, _, rfl, _, h6', h7b'⟩ := h7'
  obtain ⟨h5, h6b, _, _, _, rfl, _, h5', h6b'⟩ := h6'
  obtain ⟨h4, h5b, _, _, _, rfl, _, h4', h5b'⟩ := h5'
  obtain ⟨h3, h4b, _, _, _, rfl, _, h3', h4b'⟩ := h4'
  obtain ⟨h2, h3b, _, _, _, rfl, _, h2', h3b'⟩ := h3'
  obtain ⟨h1, h2b, _, _, _, rfl, _, h1', h2b'⟩ := h2'
  have hprep := alg1ForPrepMem_dom (by omega) hInv.abBits_len (by omega)
    (by rw [hInv.eu_len, heIdL]) (by rw [hInv.ev_len, heIdL])
    (by rw [hactBufL, heIdL]) (by rw [hluL, heIdL]) (by rw [hlvL, heIdL]) h3b' x
  simp only [union_ne_none_iff, pointsTo_dom h1', list_dom h2b', hprep, pathUF_dom h4b',
    free_dom h5b', list_dom h6b', free_dom h7b', list_dom h8b', free_dom h9b',
    list_dom h10b', free_dom h11b', list_dom h12b', free_dom h13b', free_dom h14',
    hvNodeL, hebL, hactL, hincL, hInv.out_len]
  unfold alg1ForScratchSize
  omega

theorem alg1CopyMem_dom {cb n m Δ : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {phiL cL : List (Fin m)} {remCap trunc : ℕ} {h : Heap} {c : ℤ}
    (hm : alg1CopyMem cb (copyBlockCfg cb n m Δ) G phiL cL remCap trunc h c) (x : ℕ) :
    h x ≠ none ↔ cb ≤ x ∧ x < copyBlockVNode cb n m Δ := by
  rw [alg1CopyMem_unfold] at hm
  unfold alg1CopyHdr at hm
  obtain ⟨h7, h8, _, _, _, rfl, _, h7', h8'⟩ := hm
  obtain ⟨h6, h7b, _, _, _, rfl, _, h6', h7b'⟩ := h7'
  obtain ⟨h5, h6b, _, _, _, rfl, _, h5', h6b'⟩ := h6'
  obtain ⟨h4, h5b, _, _, _, rfl, _, h4', h5b'⟩ := h5'
  obtain ⟨h3, h4b, _, _, _, rfl, _, h3', h4b'⟩ := h4'
  obtain ⟨h2, h3b, _, _, _, rfl, _, h2', h3b'⟩ := h3'
  obtain ⟨h1, h2b, _, _, _, rfl, _, h1', h2b'⟩ := h2'
  obtain ⟨h0, h1b, _, _, _, rfl, _, h0', h1b'⟩ := h1'
  rcases h0' with ⟨⟨_, _, _, _, _, hrem_le, _, _⟩, rfl, _⟩
  simp only [union_ne_none_iff, Heap.empty, ne_eq, not_true_eq_false, false_or,
    list_dom h1b', list_dom h2b', list_dom h3b', list_dom h4b', list_dom h5b',
    free_dom h6b', free_dom h7b', free_dom h8',
    List.length_cons, List.length_nil, List.length_append, List.length_replicate,
    length_vInPhiList, length_inPhiCList, length_edgeNatList]
  dsimp only [copyBlockCfg, copyBlockVNode] at hrem_le ⊢
  omega

theorem copySlotMem_dom {ctrlBase copyBase n m Δ α β j : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {U : Finset (Fin m)} {χ_base : Fin m → Option ℕ}
    {baseABL : List ℕ} {tick : ℕ} {S : CopySlotState G Δ α β} {χ : Fin m → Option ℕ} {ns : ℕ}
    {h : Heap} {c : ℤ}
    (hInv : CopySlotInv G U χ_base baseABL j tick S χ ns)
    (hm : copySlotMem ctrlBase copyBase n m Δ j S h c) (x : ℕ) :
    h x ≠ none ↔
      (ctrlBase + 8 * j ≤ x ∧ x < ctrlBase + 8 * j + 8) ∨
      (copyBlockAddr copyBase n m Δ j ≤ x ∧
        x < copyBlockAddr copyBase n m Δ j + copyBlockStride n m Δ) := by
  unfold copySlotMem at hm
  obtain ⟨h12, h3, _, _, _, rfl, _, h12', h3'⟩ := hm
  obtain ⟨h1, h2, _, _, _, rfl, _, h1', h2'⟩ := h12'
  have hdom1 := list_dom h1' x
  rw [length_copySlotCtrlList] at hdom1
  have hdom2 := alg1CopyMem_dom h2' x
  have hdom3 : h3 x ≠ none ↔
      (copyBlockVNode (copyBlockAddr copyBase n m Δ j) n m Δ ≤ x ∧
        x < copyBlockVNode (copyBlockAddr copyBase n m Δ j) n m Δ + n) ∨
      (copyBlockForScr (copyBlockAddr copyBase n m Δ j) n m Δ ≤ x ∧
        x < copyBlockForScr (copyBlockAddr copyBase n m Δ j) n m Δ + alg1ForScratchSize m) := by
    have hph := hInv.phase_inv
    cases hSfl : S.forLive with
    | none =>
      unfold copySlotForMem at h3'; rw [hSfl] at h3'
      obtain ⟨ha, hb, _, _, _, rfl, _, ha', hb'⟩ := h3'
      simp only [union_ne_none_iff, free_dom ha', free_dom hb']
    | some L =>
      unfold copySlotForMem at h3'; rw [hSfl] at h3'
      have hFLI : ForViewLiveInv G Δ α β S.phiL.toFinset χ L := by
        cases hSp : S.phase <;> rw [hSp] at hph
        · exact absurd hSfl (by rw [hph.1]; simp)
        · exact absurd hSfl (by rw [hph.1]; simp)
        · obtain ⟨L0, hfl0, _, _, _, _, _, _, _, _, _, hFLI0, _⟩ := hph
          rw [hSfl] at hfl0; cases hfl0; exact hFLI0
        · exact absurd hSfl (by rw [hph.1]; simp)
      exact alg1ForViewLiveMem_dom hFLI h3' x
  simp only [union_ne_none_iff, hdom1, hdom2, hdom3]
  unfold copyBlockVNode copyBlockForScr copyBlockStride alg1ForScratchSize
  dsimp only
  omega

/-- Exact domain of any `bipView` heap: depends ONLY on `(vh, vcfg)`! -/
theorem bipView_dom_any {vh : ℕ} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)} {χ_base χ_view : Fin vcfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {numSets : ℕ} {h : Heap} {c : ℤ}
    (hv : bipView vh vcfg G χ_base χ_view missL0 numSets h c) (x : ℕ) :
    h x ≠ none ↔
      (vh ≤ x ∧ x < vh + 18) ∨
      (vcfg.ovPhiBase ≤ x ∧ x < vcfg.ovPhiBase + vcfg.m) ∨
      (vcfg.modEdgesBase ≤ x ∧ x < vcfg.modEdgesBase + vcfg.cap) ∨
      (vcfg.ovIncBase ≤ x ∧ x < vcfg.ovIncBase + vcfg.n * vcfg.Δ) ∨
      (vcfg.modIncBase ≤ x ∧ x < vcfg.modIncBase + 4 * vcfg.cap) ∨
      (vcfg.cursorBase ≤ x ∧ x < vcfg.cursorBase + vcfg.n) ∨
      (vcfg.modCurBase ≤ x ∧ x < vcfg.modCurBase + 2 * vcfg.cap) ∨
      (vcfg.freedHeadBase ≤ x ∧ x < vcfg.freedHeadBase + vcfg.n) ∨
      (vcfg.freedColBase ≤ x ∧ x < vcfg.freedColBase + 2 * vcfg.cap) ∨
      (vcfg.freedNextBase ≤ x ∧ x < vcfg.freedNextBase + 2 * vcfg.cap) ∨
      (vcfg.freedVertBase ≤ x ∧ x < vcfg.freedVertBase + 2 * vcfg.cap) := by
  simp only [bipView, Assn.iSup_apply] at hv
  obtain ⟨A, hv1⟩ := hv
  obtain ⟨h10, hfV, _, _, _, rfl, _, h10', hfV'⟩ := hv1
  obtain ⟨h9, hfN, _, _, _, rfl, _, h9', hfN'⟩ := h10'
  obtain ⟨h8, hfC, _, _, _, rfl, _, h8', hfC'⟩ := h9'
  obtain ⟨h7, hfH, _, _, _, rfl, _, h7', hfH'⟩ := h8'
  obtain ⟨h6, hmC, _, _, _, rfl, _, h6', hmC'⟩ := h7'
  obtain ⟨h5, hcu, _, _, _, rfl, _, h5', hcu'⟩ := h6'
  obtain ⟨h4, hmI, _, _, _, rfl, _, h4', hmI'⟩ := h5'
  obtain ⟨h3, hoI, _, _, _, rfl, _, h3', hoI'⟩ := h4'
  obtain ⟨h2, hmE, _, _, _, rfl, _, h2', hmE'⟩ := h3'
  obtain ⟨h1, hoP, _, _, _, rfl, _, h1', hoP'⟩ := h2'
  obtain ⟨h0, hhdr, _, _, _, rfl, _, h0', hhdr'⟩ := h1'
  obtain ⟨hI, hcred⟩ := Assn.pure_mul_apply.mp h0'
  have h0none : h0 x = none := credit_dom hcred x
  have hhdr_list : bipViewHeader vh vcfg A =
      Assn.list vh [vcfg.n, vcfg.m, vcfg.Δ, vcfg.cap,
        A.numModEdges, A.numModInc, A.numModCur, A.freedUsed,
        vcfg.ovPhiBase, vcfg.modEdgesBase, vcfg.ovIncBase, vcfg.modIncBase,
        vcfg.cursorBase, vcfg.modCurBase, vcfg.freedHeadBase, vcfg.freedColBase,
        vcfg.freedNextBase, vcfg.freedVertBase] := by
    unfold bipViewHeader
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
  rw [hhdr_list] at hhdr'
  simp only [union_ne_none_iff, h0none, ne_eq, not_true_eq_false, false_or,
    list_dom hhdr', list_dom hoP', list_dom hmE', list_dom hoI', list_dom hmI',
    list_dom hcu', list_dom hmC', list_dom hfH', list_dom hfC', list_dom hfN', list_dom hfV',
    List.length_cons, List.length_nil,
    hI.ovPhi_len, hI.modEdges_len, hI.ovInc_len, hI.modInc_len, hI.cursor_len,
    hI.modCur_len, hI.freedHead_len, hI.freedCol_len, hI.freedNext_len, hI.freedVert_len,
    or_assoc]

theorem bipView_dom {vh n m Δ cap ns : ℕ}
    {G : EdgeGraph (Fin n) (Fin m)} {χ_base χ_view : Fin m → Option ℕ} {missL0 : ℕ → List ℕ}
    {h : Heap} {c : ℤ}
    (hv : bipView vh (BipViewCfg.sequential vh n m Δ cap) G χ_base χ_view missL0 ns h c) (x : ℕ) :
    h x ≠ none ↔ viewRW vh n m Δ cap x := by
  rw [bipView_dom_any hv x]
  dsimp only [BipViewCfg.sequential, viewRW, bipViewSpace]
  omega

/-! ### 3. `alg1ForFillEnds_mem_preserves` and `alg1ForFillEndsFrozen_pin_meets` -/

/-- `alg1ForFillEnds` makes zero procedure calls and stores only to
`[euBase, euBase + K) ∪ [evBase, evBase + K)`. -/
theorem alg1ForFillEnds_mem_preserves {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {bh eIds K euBase evBase pos : ℕ} {mem : ℕ → ℕ} {o : Outcome} {st' : State} {k : ℕ}
    (hrun : Runs w p ω alg1ForFillEnds (startState [bh, eIds, K, euBase, evBase] mem pos) o st' k) :
    ∀ a, ¬(euBase ≤ a ∧ a < euBase + K) → ¬(evBase ≤ a ∧ a < evBase + K) →
      st'.mem a = mem a := by
  dsimp only [alg1ForFillEnds] at hrun
  obtain ⟨v5, _, hev5, h1, rfl⟩ := runs_seq_assign hrun
  obtain ⟨v6, _, hev6, h2, rfl⟩ := runs_seq_assign h1
  set W : ℕ → Prop := fun a => (euBase ≤ a ∧ a < euBase + K) ∨ (evBase ≤ a ∧ a < evBase + K)
  set Inv : ℕ → State → Prop := fun _ s => s.regs 2 = K ∧ s.regs 3 = euBase ∧ s.regs 4 = evBase
  obtain ⟨stL, _, _, hfl, _, hret, rfl⟩ := footRuns_forRange_seq (R := fun _ => True) (W := W)
    (Inv := Inv) (by omega : (7 : ℕ) ≠ 2)
    (fun i s oo ss cc hIs hi hri hb => by
      obtain ⟨hK, heu, hev⟩ := hIs
      obtain ⟨ve, _, heve, hb2, rfl⟩ := runs_seq_assign hb
      obtain ⟨xu, vu, _, hxu, hvu, hb3, rfl⟩ := runs_seq_store hb2
      obtain ⟨xv, vv, hxv, hvv, rfl, rfl, rfl⟩ := runs_store_iff.mp hb3
      have hxu_eq : xu = euBase + i := by
        have := eval_add_reg_reg hxu; simpa [heu, hri] using this
      have hxv_eq : xv = evBase + i := by
        have := eval_add_reg_reg hxv; simpa [hev, hri] using this
      have hi_lt : i < K := by omega
      have hri_all : ∀ {st1 : State} {e : Expr}, e.ReadsIn w st1 (fun _ => True) := by
        intro st1 e; induction e with
        | const _ | reg _ => trivial
        | load _ ih => exact ⟨ih, fun _ _ => trivial⟩
        | bin _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
      refine ⟨rfl, .seq_norm _ _ _ _ _ _ _ _ (.assign _ _ _ _ hri_all heve)
        (.seq_norm _ _ _ _ _ _ _ _ (.store _ _ _ _ _ hri_all hri_all hxu hvu (Or.inl (by subst hxu_eq; omega)))
        (.store _ _ _ _ _ hri_all hri_all hxv hvv (Or.inr (by subst hxv_eq; omega)))),
        by simp [hri], by simp [hK], ⟨by simp [hK], by simp [heu], by simp [hev]⟩⟩)
    ⟨by simp [startState], by simp [startState], by simp [startState]⟩ h2
  obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
  intro a hna hnb
  exact hfl.mem_preserves a (fun hw => hw.elim hna hnb)

/-- Pinned specification of `alg1ForFillEnds` on a frozen base heap `h_base`. -/
def alg1ForFillEndsFrozenPinSpec (h_base : Heap) :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × List ℕ) where
  pre := fun ⟨cfg, G, χ, missL0, eList⟩ args => ⨆ (bh : ℕ) (eIds : ℕ) (euBase : ℕ) (evBase : ℕ),
    ⌜args = [bh, eIds, eList.length, euBase, evBase] ∧
      (∀ e ∈ eList, e < cfg.m)⌝ *
    pinAssn (bipBaseFrozen bh cfg G χ missL0) h_base *
    Assn.list eIds eList *
    Assn.free euBase eList.length *
    Assn.free evBase eList.length
  post := fun ⟨cfg, G, χ, missL0, eList⟩ args v => ⨆ (bh : ℕ) (eIds : ℕ) (euBase : ℕ) (evBase : ℕ)
      (eu : List ℕ) (ev : List ℕ),
    ⌜args = [bh, eIds, eList.length, euBase, evBase] ∧ v = 0 ∧
      eu.length = eList.length ∧ ev.length = eList.length ∧
      (∀ i, i < eList.length → ∃ hu : eu.getD i 0 < cfg.n, ∃ hv : ev.getD i 0 < cfg.n,
        ∃ he : eList.getD i 0 < cfg.m,
          G.ends ⟨eList.getD i 0, he⟩ = s(⟨eu.getD i 0, hu⟩, ⟨ev.getD i 0, hv⟩))⌝ *
    pinAssn (bipBaseFrozen bh cfg G χ missL0) h_base *
    Assn.list eIds eList *
    Assn.list euBase eu *
    Assn.list evBase ev

theorem alg1ForFillEndsFrozen_pin_meets {w : ℕ} {p : Program} {f : ℕ} {h_base : Heap} {F : ℕ → ℕ}
    (hp : p.procs[f]? = some alg1ForFillEnds)
    (hFE : Meets w p f (alg1ForFillEndsFrozenSpec.withCost fun x _ => F x.2.2.2.2.length)) :
    Meets w p f ((alg1ForFillEndsFrozenPinSpec h_base).withCost fun x _ =>
      F x.2.2.2.2.length) := by
  refine ⟨alg1ForFillEnds, hp, fun ⟨cfg, G, χ, missL0, eList⟩ args st ω h hf c hP hd hin hok hw => ?_⟩
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hP
  obtain ⟨h_s, h_cred, c_s, c_cred, hd_cs, rfl, rfl, hs', hcred'⟩ := hpre
  have hc_empty : h_cred = Heap.empty := by rcases hcred' with ⟨rfl, _⟩; rfl
  subst hc_empty; rw [Heap.union_empty] at hd hin hok
  simp only [alg1ForFillEndsFrozenPinSpec, Assn.iSup_apply] at hs'
  obtain ⟨bh, eIds, euBase, evBase, h4⟩ := hs'
  obtain ⟨h3, h_ev, c3, c_ev, hd3, rfl, rfl, h3', h_ev'⟩ := h4
  obtain ⟨h2, h_eu, c2, c_eu, hd2, rfl, rfl, h2', h_eu'⟩ := h3'
  obtain ⟨h1, h_eIds, c1, c_eIds, hd1, rfl, rfl, h1', h_eIds'⟩ := h2'
  obtain ⟨⟨hargs, heLt⟩, h_b_pin⟩ := Assn.pure_mul_apply.mp h1'
  rcases h_b_pin with ⟨heq_b, h_b_orig⟩
  subst h1
  have hcb0 : c1 = 0 := zeroCredit_bipBaseFrozen bh cfg G χ missL0 h_base c1 h_b_orig
  set h_rest := (h_eIds.union h_eu).union h_ev
  have hd_br : h_base.Disjoint h_rest := by
    simp only [h_rest, Heap.disjoint_union_left, Heap.disjoint_union_right] at hd1 hd2 hd3 ⊢
    exact ⟨⟨hd1, hd2.1⟩, hd3.1.1⟩
  have h_eq : ((h_base.union h_eIds).union h_eu).union h_ev = h_base.union h_rest := by
    simp only [h_rest, Heap.union_assoc]
  have hpre_unpin : (alg1ForFillEndsFrozenSpec.withCost fun x _ => F x.2.2.2.2.length).pre
      ⟨cfg, G, χ, missL0, eList⟩ args (((h_base.union h_eIds).union h_eu).union h_ev)
      ((c1 + c_eIds + c_eu + c_ev) + c_cred) := by
    refine ⟨((h_base.union h_eIds).union h_eu).union h_ev, Heap.empty,
      c1 + c_eIds + c_eu + c_ev, c_cred, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl,
      ?_, hcred'⟩
    simp only [alg1ForFillEndsFrozenSpec, Assn.iSup_apply]
    refine ⟨bh, eIds, euBase, evBase, (h_base.union h_eIds).union h_eu, h_ev,
      c1 + c_eIds + c_eu, c_ev, hd3, rfl, rfl, ?_, h_ev'⟩
    refine ⟨h_base.union h_eIds, h_eu, c1 + c_eIds, c_eu, hd2, rfl, rfl, ?_, h_eu'⟩
    refine ⟨h_base, h_eIds, c1, c_eIds, hd1, rfl, rfl, ?_, h_eIds'⟩
    rw [Assn.pure_mul_apply]; exact ⟨⟨hargs, heLt⟩, h_b_orig⟩
  have hst_eq : st = startState args st.mem st.pos := state_eq_startState hρ
  obtain ⟨body', hp', htri⟩ := hFE
  rw [hp] at hp'; cases hp'
  obtain ⟨o, st', k, h', c', hrun, hpost, hd', hin', hok', hcost⟩ :=
    htri ⟨cfg, G, χ, missL0, eList⟩ args st ω (((h_base.union h_eIds).union h_eu).union h_ev) hf
      ((c1 + c_eIds + c_eu + c_ev) + c_cred)
      (by dsimp only; rw [Assn.pure_mul_apply]; exact ⟨hρ, hpre_unpin⟩) hd hin hok hw
  have hrun_s : Runs w p ω alg1ForFillEnds
      (startState [bh, eIds, eList.length, euBase, evBase] st.mem st.pos) o st' k := by
    rw [← hargs, ← hst_eq]; exact hrun
  have hpres := alg1ForFillEnds_mem_preserves hrun_s
  have hin_base0 : h_base.In st.mem := by
    rw [h_eq] at hin
    exact ((Heap.in_union hd_br).mp ((Heap.in_union (h_eq ▸ hd)).mp hin).1).1
  have hbase_in' : h_base.In st'.mem := fun a v hav => by
    have hna : ¬(euBase ≤ a ∧ a < euBase + eList.length) := fun ha => by
      have heu_ne : h_eu a ≠ none := (free_dom h_eu' a).mpr ha
      have hdisj : h_base.Disjoint h_eu := (Heap.disjoint_union_left.mp hd2).1
      rcases hdisj a with hnone | hnone
      · rw [hnone] at hav; cases hav
      · exact heu_ne hnone
    have hnb : ¬(evBase ≤ a ∧ a < evBase + eList.length) := fun hb => by
      have hev_ne : h_ev a ≠ none := (free_dom h_ev' a).mpr hb
      have hdisj : h_base.Disjoint h_ev :=
        (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd3).1).1
      rcases hdisj a with hnone | hnone
      · rw [hnone] at hav; cases hav
      · exact hev_ne hnone
    rw [hpres a hna hnb]; exact hin_base0 a v hav
  obtain ⟨h_main, h_gc, c_main, c_gc, hd_gc, rfl, rfl, hmain', hgc'⟩ := hpost
  simp only [alg1ForFillEndsFrozenSpec, Spec.withCost, Assn.iSup_apply] at hmain'
  obtain ⟨bh', eIds', euBase', evBase', eu, ev, hp4⟩ := hmain'
  obtain ⟨hp3, h_ev_p, cp3, c_ev_p, hdp3, rfl, rfl, hp3', h_ev_p'⟩ := hp4
  obtain ⟨hp2, h_eu_p, cp2, c_eu_p, hdp2, rfl, rfl, hp2', h_eu_p'⟩ := hp3'
  obtain ⟨hp1, h_eIds_p, cp1, c_eIds_p, hdp1, rfl, rfl, hp1', h_eIds_p'⟩ := hp2'
  obtain ⟨⟨hargs', ho0, heuL, hevL, hends⟩, h_b_p⟩ := Assn.pure_mul_apply.mp hp1'
  rw [hargs] at hargs'
  injection hargs' with hbh_eq hargs1
  injection hargs1 with heIds_eq hargs2
  injection hargs2 with _ hargs3
  injection hargs3 with heu_eq hargs4
  injection hargs4 with hev_eq _
  subst hbh_eq heIds_eq heu_eq hev_eq
  have hcp1_0 : cp1 = 0 := zeroCredit_bipBaseFrozen bh cfg G χ missL0 hp1 cp1 h_b_p
  set h_rest' := (h_eIds_p.union h_eu_p).union h_ev_p
  have hd_b'_r' : hp1.Disjoint h_rest' := by
    simp only [h_rest', Heap.disjoint_union_left, Heap.disjoint_union_right] at hdp1 hdp2 hdp3 ⊢
    exact ⟨⟨hdp1, hdp2.1⟩, hdp3.1.1⟩
  have h_eq' : ((hp1.union h_eIds_p).union h_eu_p).union h_ev_p = hp1.union h_rest' := by
    simp only [h_rest', Heap.union_assoc]
  have hdom : ∀ a, h_rest' a ≠ none → h_rest a ≠ none := fun a ha => by
    simp only [h_rest, h_rest', union_ne_none_iff, list_dom h_eIds_p', list_dom h_eu_p',
      list_dom h_ev_p', list_dom h_eIds', free_dom h_eu', free_dom h_ev', heuL, hevL] at ha ⊢
    exact ha
  rw [h_eq] at hd hin hok
  rw [h_eq'] at hd_gc hd' hin' hok'
  obtain ⟨hd_new, hd_new_hf, hin_new, hok_new⟩ :=
    pin_swap_heap hd_br hd hok hd_b'_r' hd_gc hd' hin' hok' hbase_in' hdom
  refine ⟨o, st', k, h_base.union h_rest', cp1 + c_eIds_p + c_eu_p + c_ev_p + c_gc, hrun,
    ?_, hd_new_hf, hin_new, hok_new, hcost⟩
  have hd_1' : h_base.Disjoint h_eIds_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_right] at hd_new; exact hd_new.1.1
  have hd_2' : (h_base.union h_eIds_p).Disjoint h_eu_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_new hdp2 ⊢
    exact ⟨hd_new.1.2, hdp2.2⟩
  have hd_3' : ((h_base.union h_eIds_p).union h_eu_p).Disjoint h_ev_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_new hdp3 ⊢
    exact ⟨⟨hd_new.2, hdp3.1.2⟩, hdp3.2⟩
  refine ⟨h_base.union h_rest', Heap.empty, cp1 + c_eIds_p + c_eu_p + c_ev_p, c_gc,
    Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, hgc'⟩
  simp only [alg1ForFillEndsFrozenPinSpec, Spec.withCost, Assn.iSup_apply]
  refine ⟨bh, eIds, euBase, evBase, eu, ev, ?_⟩
  rw [show h_base.union h_rest' = ((h_base.union h_eIds_p).union h_eu_p).union h_ev_p by
    simp only [h_rest', Heap.union_assoc]]
  refine ⟨(h_base.union h_eIds_p).union h_eu_p, h_ev_p, cp1 + c_eIds_p + c_eu_p, c_ev_p,
    hd_3', rfl, rfl, ?_, h_ev_p'⟩
  refine ⟨h_base.union h_eIds_p, h_eu_p, cp1 + c_eIds_p, c_eu_p, hd_2', rfl, rfl, ?_, h_eu_p'⟩
  refine ⟨h_base, h_eIds_p, cp1, c_eIds_p, hd_1', rfl, rfl, ?_, h_eIds_p'⟩
  rw [Assn.pure_mul_apply]
  exact ⟨⟨hargs, ho0, heuL, hevL, hends⟩, rfl, by rw [hcp1_0, ← hcb0]; exact h_b_orig⟩

/-! ### 4. Pinned `alg1ForViewPrep`, `alg1ForViewSetup`, and `lemma32StepForSetup` -/

/-- Pinned specification of `alg1ForViewPrep`. -/
def alg1ForViewPrepPinSpec (h_base : Heap) : Spec Alg1ForViewPrepData where
  pre D args := ⨆ (bh : ℕ) (vh : ℕ) (abInfo : ℕ) (phiBase : ℕ)
      (vNodeBase : ℕ) (forScr : ℕ),
    ⌜args = [bh, vh, abInfo, phiBase, D.phiL.length, vNodeBase, forScr] ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧ D.α ≠ D.β ∧
      BaseABSpec D.G D.χ_base D.α D.β D.kBaseA D.baseABL ∧
      D.phiL.Nodup ∧
      (∀ e ∈ D.phiL, ∃ he : e < D.cfg.m, ⟨e, he⟩ ∈ D.Φ ∧ D.χ_view ⟨e, he⟩ = none) ∧
      (∀ e ∈ D.Φ, e.1 ∈ D.phiL)⌝ *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    Assn.list abInfo [D.α, D.β, D.baseAB, D.kBaseA, D.baseABL.length] *
    Assn.list D.baseAB D.baseABL *
    Assn.list phiBase D.phiL *
    Assn.free vNodeBase D.cfg.n *
    Assn.free forScr (8 * D.cfg.m + 3)
  post D args kAB := ⨆ (bh : ℕ) (vh : ℕ) (abInfo : ℕ) (phiBase : ℕ)
      (vNodeBase : ℕ) (forScr : ℕ) (V : ℕ) (eList : List ℕ) (abBits : List ℕ)
      (eu : List ℕ) (ev : List ℕ) (vNode : List ℕ) (actBuf : List ℕ) (lu : List ℕ) (lv : List ℕ),
    ⌜args = [bh, vh, abInfo, phiBase, D.phiL.length, vNodeBase, forScr] ∧
      Alg1ForPrepPost D.toPrepAB kAB V eList abBits eu ev vNode actBuf lu lv⌝ *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.χ_view D.missL0 D.numSets *
    Assn.list abInfo [D.α, D.β, D.baseAB, D.kBaseA, D.baseABL.length] *
    Assn.list D.baseAB D.baseABL *
    Assn.list phiBase D.phiL *
    (forScr ↦ V) *
    Assn.list vNodeBase vNode *
    alg1ForPrepMem forScr D.cfg.m kAB eList abBits eu ev actBuf lu lv *
    Assn.free (forScr + (8 * D.cfg.m + 2)) 1

private theorem free_forScr_prep_blocks_pin (base m : ℕ) :
    Assn.free base (8 * m + 3) =
      (base ↦ 0) *
      Assn.free (base + 1) (2 * m + 1) *
      Assn.free (base + (2 * m + 2)) (2 * m) *
      Assn.free (base + (4 * m + 2)) (4 * m) *
      Assn.free (base + (8 * m + 2)) 1 := by
  have h0 : Assn.free base (8 * m + 3) =
      Assn.free base (8 * m + 2) * Assn.free (base + (8 * m + 2)) 1 := by
    simpa [show 8 * m + 3 - (8 * m + 2) = 1 by omega] using
      free_split (a := base) (k := 8 * m + 2) (n := 8 * m + 3) (by omega)
  have h1 : Assn.free base (8 * m + 2) = (base ↦ 0) * Assn.free (base + 1) (8 * m + 1) := by
    have hs := free_split (a := base) (k := 1) (n := 8 * m + 2) (by omega)
    have h1' : Assn.free base 1 = (base ↦ 0) := by simp [Assn.free, Assn.list]
    rw [h1'] at hs
    simpa [show 8 * m + 2 - 1 = 8 * m + 1 by omega] using hs
  have h2 : Assn.free (base + 1) (8 * m + 1) =
      Assn.free (base + 1) (2 * m + 1) * Assn.free (base + (2 * m + 2)) (6 * m) := by
    simpa [show base + 1 + (2 * m + 1) = base + (2 * m + 2) by omega,
      show 8 * m + 1 - (2 * m + 1) = 6 * m by omega] using
      free_split (a := base + 1) (k := 2 * m + 1) (n := 8 * m + 1) (by omega)
  have h3 : Assn.free (base + (2 * m + 2)) (6 * m) =
      Assn.free (base + (2 * m + 2)) (2 * m) * Assn.free (base + (4 * m + 2)) (4 * m) := by
    simpa [show base + (2 * m + 2) + 2 * m = base + (4 * m + 2) by omega,
      show 6 * m - 2 * m = 4 * m by omega] using
      free_split (a := base + (2 * m + 2)) (k := 2 * m) (n := 6 * m) (by omega)
  rw [h0, h1, h2, h3]; simp only [mul_assoc]

theorem alg1ForViewPrep_pin_meets {w : ℕ} {p : Program} {h_base : Heap}
    {f fExtractAB fCopyPhi fFillEnds fMapVerts K1 K2 K3 K4 : ℕ}
    (hp : p.procs[f]? = some (alg1ForViewPrep fExtractAB fCopyPhi fFillEnds fMapVerts))
    (h1 : Meets w p fExtractAB (alg1ForViewExtractABSpec.withCost fun D _ =>
      K1 * (D.baseABL.length + D.numSets + 1)))
    (h2 : Meets w p fCopyPhi (alg1ForCopyPhiSpec.withCost fun x _ => K2 * (x.1.length + 1)))
    (h3 : Meets w p fFillEnds ((alg1ForFillEndsFrozenPinSpec h_base).withCost fun x _ =>
      K3 * (x.2.2.2.2.length + 1)))
    (h4 : Meets w p fMapVerts (pathUFMapVertsSpec.withCost fun x _ => K4 * (x.2.1 + 1))) :
    Meets w p f ((alg1ForViewPrepPinSpec h_base).withCost fun D _ =>
      K1 * (D.baseABL.length + D.numSets + 1) +
      (K2 + K3 + K4 + 20) * (D.G.colorCount D.χ_view D.α + D.G.colorCount D.χ_view D.β +
        D.phiL.length + 1) + 200) := by
  sep_enter D with hα hβ hαβ hBase hphiNd hphiMem hphiSurj
  have hfs_list : Assn.free forScr (8 * D.cfg.m + 3) =
      Assn.list forScr (List.replicate (8 * D.cfg.m + 3) 0) := rfl
  sep_apply hfs_list.le
  sep_words
  have hfs_bound : forScr + (8 * D.cfg.m + 3) ≤ 2 ^ w := by
    have hne : List.replicate (8 * D.cfg.m + 3) 0 ≠ [] := by simp
    simpa only [List.length_replicate] using
      ‹List.replicate (8 * D.cfg.m + 3) 0 ≠ [] →
        forScr + (List.replicate (8 * D.cfg.m + 3) 0).length ≤ 2 ^ w› hne
  sep_apply hfs_list.symm.le
  -- Read `m := mem[bh + 1]` while preserving `pinAssn (bipBaseFrozen ...) h_base`.
  sep_apply pinAssn_bipBaseFrozen_split_m bh D.cfg D.G D.χ_base D.missL0 h_base
  have hbh1_m : h_base (bh + 1) = some D.cfg.m := ‹h_base (bh + 1) = some D.cfg.m›
  have hbh_orig : bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 h_base 0 :=
    ‹bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 h_base 0›
  sep_step
  have hm_eq : m = D.cfg.m := hm
  subst hm_eq
  sep_apply pinAssn_bipBaseFrozen_join_m hbh1_m hbh_orig
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hα_1 hβ_1 hbaseAB hkBaseA hkBaseAB
  subst hα_1 hβ_1 hbaseAB hkBaseA hkBaseAB
  sep_apply (free_forScr_prep_blocks_pin forScr D.cfg.m).le
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hb1 : Assn.free (forScr + 1) (2 * D.cfg.m + 1) =
      Assn.free (forScr + 1) (D.cfg.m + 1) * Assn.free (forScr + (D.cfg.m + 2)) D.cfg.m := by
    simpa [show forScr + 1 + (D.cfg.m + 1) = forScr + (D.cfg.m + 2) by omega,
      show 2 * D.cfg.m + 1 - (D.cfg.m + 1) = D.cfg.m by omega] using
      free_split (a := forScr + 1) (k := D.cfg.m + 1) (n := 2 * D.cfg.m + 1) (by omega)
  sep_apply hb1.le
  sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, D.χ_view, D.missL0, D.numSets,
      D.α, D.β, D.kBaseA, D.baseABL⟩ : Alg1ViewExtractData)
    with heAB_nd heAB_lt hkAB_le heAB_len habBits_len habSpec habSurj hkAB_eq
  have hdisj : ∀ x ∈ eAB, x ∉ D.phiL := by
    intro x hxe hxp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxe
    obtain ⟨_, he1, hcol⟩ := habSpec i (by omega)
    obtain ⟨he2, _, hnone⟩ := hphiMem _ hxp
    have hget := List.getD_eq_getElem eAB (n := i) 0 hi
    have hfin : (⟨eAB.getD i 0, he1⟩ : Fin D.cfg.m) = ⟨eAB[i]'hi, he2⟩ := Fin.ext hget
    rw [hfin, hnone] at hcol
    simp at hcol
  have hcomb_nd : (eAB ++ D.phiL).Nodup :=
    List.nodup_append.mpr ⟨heAB_nd, hphiNd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hcomb_lt : ∀ x ∈ eAB ++ D.phiL, x < D.cfg.m := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact heAB_lt x h1
    · exact (hphiMem x h2).1
  have hK_le : kAB + D.phiL.length ≤ D.cfg.m := by
    have hsub : (eAB ++ D.phiL).toFinset ⊆ Finset.range D.cfg.m := fun x hx =>
      Finset.mem_range.mpr (hcomb_lt x (List.mem_toFinset.mp hx))
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hcomb_nd, List.length_append, Finset.card_range] at hc
    omega
  have hsplitPhi : Assn.free (forScr + 1 + kAB) (D.cfg.m + 1 - kAB) =
      Assn.free (forScr + 1 + kAB) D.phiL.length *
      Assn.free (forScr + 1 + (kAB + D.phiL.length)) (D.cfg.m + 1 - (kAB + D.phiL.length)) := by
    simpa [show forScr + 1 + kAB + D.phiL.length = forScr + 1 + (kAB + D.phiL.length) by omega,
      show D.cfg.m + 1 - kAB - D.phiL.length = D.cfg.m + 1 - (kAB + D.phiL.length) by omega] using
      free_split (a := forScr + 1 + kAB) (k := D.phiL.length) (n := D.cfg.m + 1 - kAB) (by omega)
  sep_apply hsplitPhi.le
  sep_step from (D.phiL, kAB)
  set eList := eAB ++ D.phiL
  have heList_len : eList.length = kAB + D.phiL.length := by simp [eList, heAB_len, hkAB_eq]
  have hjoinE : Assn.list (forScr + 1) eAB * Assn.list (forScr + 1 + kAB) D.phiL =
      Assn.list (forScr + 1) eList := by
    rw [Assn.list_append, heAB_len, hkAB_eq]
  sep_apply hjoinE.le
  sep_step; subst hK
  have hb2 : Assn.free (forScr + (2 * D.cfg.m + 2)) (2 * D.cfg.m) =
      Assn.free (forScr + (2 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (2 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.free (forScr + (3 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (3 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) := by
    have h1 := free_split (a := forScr + (2 * D.cfg.m + 2)) (k := D.cfg.m) (n := 2 * D.cfg.m) (by omega)
    rw [show forScr + (2 * D.cfg.m + 2) + D.cfg.m = forScr + (3 * D.cfg.m + 2) by omega,
      show 2 * D.cfg.m - D.cfg.m = D.cfg.m by omega] at h1
    rw [h1, free_split (a := forScr + (2 * D.cfg.m + 2)) (by omega : eList.length ≤ D.cfg.m),
      free_split (a := forScr + (3 * D.cfg.m + 2)) (by omega : eList.length ≤ D.cfg.m)]
    simp only [mul_assoc]
  sep_apply hb2.le
  sep_step from (⟨D.cfg, D.G, D.χ_base, D.missL0, eList⟩ :
    Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) ×
      (Fin cfg.m → Option ℕ) × (ℕ → List ℕ) × List ℕ)
    with _ heuL hevL hendsSpec
  have hfold1 :
      Assn.list (forScr + 1) eList *
      Assn.free (forScr + 1 + (kAB + D.phiL.length)) (D.cfg.m + 1 - (kAB + D.phiL.length)) *
      Assn.list (forScr + (D.cfg.m + 2)) abBits *
      Assn.free (forScr + (D.cfg.m + 2) + kAB) (D.cfg.m - kAB) =
      alg1PrepABMem forScr D.cfg.m kAB eList abBits := by
    unfold alg1PrepABMem; rw [heList_len]
  sep_apply hfold1.le
  have hb3 : Assn.free (forScr + (4 * D.cfg.m + 2)) (4 * D.cfg.m) =
      Assn.free (forScr + (4 * D.cfg.m + 2)) (2 * eList.length) *
      Assn.free (forScr + (4 * D.cfg.m + 2) + 2 * eList.length) (2 * D.cfg.m - 2 * eList.length) *
      Assn.free (forScr + (6 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (6 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.free (forScr + (7 * D.cfg.m + 2)) eList.length *
      Assn.free (forScr + (7 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) := by
    have h1 := free_split (a := forScr + (4 * D.cfg.m + 2)) (k := 2 * D.cfg.m) (n := 4 * D.cfg.m) (by omega)
    rw [show forScr + (4 * D.cfg.m + 2) + 2 * D.cfg.m = forScr + (6 * D.cfg.m + 2) by omega,
      show 4 * D.cfg.m - 2 * D.cfg.m = 2 * D.cfg.m by omega] at h1
    have h2 := free_split (a := forScr + (6 * D.cfg.m + 2)) (k := D.cfg.m) (n := 2 * D.cfg.m) (by omega)
    rw [show forScr + (6 * D.cfg.m + 2) + D.cfg.m = forScr + (7 * D.cfg.m + 2) by omega,
      show 2 * D.cfg.m - D.cfg.m = D.cfg.m by omega] at h2
    rw [h1, h2, free_split (a := forScr + (4 * D.cfg.m + 2)) (by omega : 2 * eList.length ≤ 2 * D.cfg.m),
      free_split (a := forScr + (6 * D.cfg.m + 2)) (by omega : eList.length ≤ D.cfg.m),
      free_split (a := forScr + (7 * D.cfg.m + 2)) (by omega : eList.length ≤ D.cfg.m)]
    simp only [mul_assoc]
  sep_apply hb3.le
  have hends_lt : ∀ i < eList.length, eu.getD i 0 < D.cfg.n ∧ ev.getD i 0 < D.cfg.n := fun i hi => by
    obtain ⟨hu, hv, _, _⟩ := hendsSpec i hi; exact ⟨hu, hv⟩
  sep_step from (D.cfg.n, eList.length, eu, ev) with _ hVN hluL hlvL hmapSpec
  have hfoldAll :
      alg1PrepABMem forScr D.cfg.m kAB eList abBits *
      Assn.list (forScr + (2 * D.cfg.m + 2)) eu *
      Assn.free (forScr + (2 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.list (forScr + (3 * D.cfg.m + 2)) ev *
      Assn.free (forScr + (3 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.list (forScr + (4 * D.cfg.m + 2)) actBuf *
      Assn.free (forScr + (4 * D.cfg.m + 2) + 2 * eList.length) (2 * D.cfg.m - 2 * eList.length) *
      Assn.list (forScr + (6 * D.cfg.m + 2)) lu *
      Assn.free (forScr + (6 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) *
      Assn.list (forScr + (7 * D.cfg.m + 2)) lv *
      Assn.free (forScr + (7 * D.cfg.m + 2) + eList.length) (D.cfg.m - eList.length) =
      alg1ForPrepMem forScr D.cfg.m kAB eList abBits eu ev actBuf lu lv := by
    unfold alg1ForPrepMem alg1PrepEndsMem alg1PrepMapMem
    rw [heuL, hevL, hVN.actBuf_len, hluL, hlvL]
    simp only [mul_assoc]
  sep_apply hfoldAll.le
  sep_run
  · have hK2 : K2 * (D.phiL.length + 1) ≤
        K2 * (D.G.colorCount D.χ_view D.α + D.G.colorCount D.χ_view D.β + D.phiL.length + 1) :=
      Nat.mul_le_mul_left K2 (by omega)
    simp only [eList, List.length_append, heAB_len]
    push_cast at hK2 ⊢
    linarith only [hK2]
  · refine ⟨hkAB_eq, hK_le, heList_len, hcomb_nd, hcomb_lt, by omega, ?_, ?_, ?_, ?_,
      heuL, hevL, hendsSpec, hVN, hluL, hlvL, hmapSpec⟩
    · intro i hi
      have hget : eList.getD i 0 = eAB.getD i 0 := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ _ (by omega)]
      simp only [hget]; exact habSpec i (by omega)
    · intro e hcol
      obtain ⟨i, hi, hge⟩ := habSurj e hcol
      refine ⟨i, by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega),
        ← List.getD_eq_getElem _ _ (by omega)]
      exact hge
    · intro j hj
      dsimp only [Alg1ForViewPrepData.toPrepAB] at hj ⊢
      have hget : eList.getD (kAB + j) 0 = D.phiL[j]'hj := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
        simp only [heAB_len, hkAB_eq, Nat.add_sub_cancel_left]
      simp only [hget]
      obtain ⟨he, hmem, _⟩ := hphiMem _ (List.getElem_mem hj)
      exact ⟨he, hmem⟩
    · intro e heΦ
      dsimp only [Alg1ForViewPrepData.toPrepAB] at heΦ ⊢
      obtain ⟨j, hj, hge⟩ := List.mem_iff_getElem.mp (hphiSurj e heΦ)
      refine ⟨j, hj, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
      simpa only [heAB_len, hkAB_eq, Nat.add_sub_cancel_left] using hge

/-- Pinned specification of `alg1ForViewSetup`. -/
def alg1ForViewSetupPinSpec (h_base : Heap) : Spec Alg1ForViewSetupData where
  pre D args := ⨆ (bh : ℕ) (vh : ℕ) (abInfo : ℕ) (phiBase : ℕ)
      (vNodeBase : ℕ) (forScr : ℕ),
    ⌜args = [bh, vh, abInfo, phiBase, D.phiL.length, vNodeBase, forScr] ∧
      D.G.toSimpleGraph.IsBipartite ∧ D.G.IsMatching D.U ∧
      D.stMid.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.stMid.β ∈ Finset.Icc 1 D.cfg.Δ ∧ D.stMid.α ≠ D.stMid.β ∧
      BaseABSpec D.G D.χ_base D.stMid.α D.stMid.β D.kBaseA D.baseABL ∧
      WhileInv D.G D.cfg.Δ D.U D.χ_base D.stMid.α D.stMid.β D.stMid ∧
      D.phiL.Nodup ∧
      (∀ e ∈ D.phiL, ∃ he : e < D.cfg.m, ⟨e, he⟩ ∈ D.stMid.Φ ∧ D.stMid.χ ⟨e, he⟩ = none) ∧
      (∀ e ∈ D.stMid.Φ, e.1 ∈ D.phiL)⌝ *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.stMid.χ D.missL0 D.numSets *
    Assn.list abInfo [D.stMid.α, D.stMid.β, D.baseAB, D.kBaseA, D.baseABL.length] *
    Assn.list D.baseAB D.baseABL *
    Assn.list phiBase D.phiL *
    Assn.free vNodeBase D.cfg.n *
    Assn.free forScr (alg1ForScratchSize D.cfg.m)
  post D args kAB := ⨆ (bh : ℕ) (vh : ℕ) (abInfo : ℕ) (phiBase : ℕ)
      (vNodeBase : ℕ) (forScr : ℕ) (L : ForViewLiveState D.G D.cfg.Δ D.stMid.α D.stMid.β),
    ⌜args = [bh, vh, abInfo, phiBase, D.phiL.length, vNodeBase, forScr] ∧
      kAB = D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β ∧
      L.kAB = kAB ∧ L.kPhi = D.phiL.length ∧
      L.fSt = initForLoopState D.stMid ∧ L.forIdx = 0 ∧
      ForViewLiveInv D.G D.cfg.Δ D.stMid.α D.stMid.β D.stMid.Φ D.stMid.χ L⌝ *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    bipView vh (D.vcfg.withDims D.cfg.n D.cfg.m D.cfg.Δ) D.G D.χ_base D.stMid.χ D.missL0 D.numSets *
    Assn.list abInfo [D.stMid.α, D.stMid.β, D.baseAB, D.kBaseA, D.baseABL.length] *
    Assn.list D.baseAB D.baseABL *
    Assn.list phiBase D.phiL *
    alg1ForViewLiveMem vNodeBase forScr D.cfg.n D.cfg.m L

theorem alg1ForViewSetup_pin_meets {w : ℕ} {p : Program} {h_base : Heap}
    {f fPrep fInitUF KPrep KInit : ℕ}
    (hp : p.procs[f]? = some (alg1ForViewSetup fPrep fInitUF))
    (hPrep : Meets w p fPrep ((alg1ForViewPrepPinSpec h_base).withCost fun D _ =>
      KPrep * (D.baseABL.length + D.numSets +
        D.G.colorCount D.χ_view D.α + D.G.colorCount D.χ_view D.β + D.phiL.length + 1)))
    (hInit : Meets w p fInitUF (alg1ForViewInitUFSpec.withCost fun D _ =>
      KInit * ((D.kAB + D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)))) :
    Meets w p f ((alg1ForViewSetupPinSpec h_base).withCost fun D _ =>
      KPrep * (D.baseABL.length + D.numSets +
        D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β + D.phiL.length + 1) +
      KInit * ((D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β +
        D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 80) := by
  sep_enter D with hbip hU hα hβ hαβ hBase hWInv hphiNd hphiMem hphiSurj
  sep_words
  sep_apply pinAssn_bipBaseFrozen_split_m bh D.cfg D.G D.χ_base D.missL0 h_base
  have hbh1_m : h_base (bh + 1) = some D.cfg.m := ‹h_base (bh + 1) = some D.cfg.m›
  have hbh_orig : bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 h_base 0 :=
    ‹bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 h_base 0›
  sep_step
  have hm_eq : m = D.cfg.m := hm
  subst hm_eq
  sep_apply pinAssn_bipBaseFrozen_join_m hbh1_m hbh_orig
  have hfs_split : Assn.free forScr (alg1ForScratchSize D.cfg.m) =
      Assn.free forScr (8 * D.cfg.m + 3) *
      Assn.free (forScr + (8 * D.cfg.m + 3)) (19 * D.cfg.m + 1) := by
    unfold alg1ForScratchSize
    simpa [show 27 * D.cfg.m + 4 - (8 * D.cfg.m + 3) = 19 * D.cfg.m + 1 by omega] using
      free_split (a := forScr) (k := 8 * D.cfg.m + 3) (n := 27 * D.cfg.m + 4) (by omega)
  sep_apply hfs_split.le
  sep_step from (⟨D.cfg, D.vcfg, D.G, D.χ_base, D.stMid.χ, D.missL0, D.numSets,
      D.stMid.α, D.stMid.β, D.baseAB, D.kBaseA, D.baseABL, D.stMid.Φ, D.phiL⟩ : Alg1ForViewPrepData)
    with hPrepPost
  sep_step
  have hrejoin :
      Assn.free (forScr + (8 * D.cfg.m + 2)) 1 *
      Assn.free (forScr + (8 * D.cfg.m + 3)) (19 * D.cfg.m + 1) =
      Assn.free (forScr + (8 * D.cfg.m + 2)) (19 * D.cfg.m + 2) := by
    simpa [show forScr + (8 * D.cfg.m + 2) + 1 = forScr + (8 * D.cfg.m + 3) by omega,
      show 19 * D.cfg.m + 2 - 1 = 19 * D.cfg.m + 1 by omega] using
      (free_split (a := forScr + (8 * D.cfg.m + 2)) (k := 1) (n := 19 * D.cfg.m + 2) (by omega)).symm
  sep_apply hrejoin.le
  sep_step from (⟨D.cfg, D.G, D.stMid, D.U, D.χ_base, vNodeBase, kAB, V, D.phiL, eList, abBits, eu, ev,
      vNode, actBuf, lu, lv⟩ : Alg1ForViewInitUFData)
    with hLkAB hLkPhi hLV hLfSt hLidx hLiveInv
  have hkAB_eq : kAB = D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β :=
    hPrepPost.kAB_eq
  sep_run
  rw [hkAB_eq]; push_cast; linarith

/-- Pinned specification of `lemma32StepForSetup`. -/
def lemma32StepForSetupPinSpec (w stepCred KSetup KStep : ℕ) (h_base : Heap) :
    Spec Lemma32CopyStepData where
  pre D args := ⨆ (bh : ℕ) (hdr : ℕ),
    ⌜args = [bh, hdr, D.j, D.tick] ∧
      Lemma32BatchCtxValid w D hdr ∧
      D.S.phase = .forSetupPhase ∧ D.S.clock = D.tick ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick D.S D.χ D.ns⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S) *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j D.S *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base D.χ D.missL0 D.ns
  post D args ret := ⨆ (bh : ℕ) (hdr : ℕ) (S' : CopySlotState D.G D.cfg.Δ D.α D.β),
    ⌜args = [bh, hdr, D.j, D.tick] ∧ ret = 0 ∧
      S'.phase = .forPhase ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick S' D.χ D.ns⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S') *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j S' *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base D.χ D.missL0 D.ns

theorem lemma32StepForSetup_pin_meets {w : ℕ} {p : Program} {h_base : Heap}
    {f fForViewSetup stepCred KSetup KStep KPrep KInit : ℕ}
    (hp : p.procs[f]? = some (lemma32StepForSetup fForViewSetup))
    (hFVS_pin : Meets w p fForViewSetup ((alg1ForViewSetupPinSpec h_base).withCost fun D _ =>
      KPrep * (D.baseABL.length + D.numSets +
        D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β + D.phiL.length + 1) +
      KInit * ((D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β +
        D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 80))
    (hSFS : Meets w p f ((lemma32StepForSetupSpec w stepCred KSetup KStep).withCost fun _ _ => 0)) :
    Meets w p f ((lemma32StepForSetupPinSpec w stepCred KSetup KStep h_base).withCost fun _ _ => 0) := by
  refine ⟨lemma32StepForSetup fForViewSetup, hp, fun D args st ω h hf c hP hd hin hok hw => ?_⟩
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hP
  obtain ⟨h_s, h_c0, c_s, c_c0, _, rfl, rfl, hs', hc0'⟩ := hpre
  have hc0_e : h_c0 = Heap.empty := by rcases hc0' with ⟨rfl, _⟩; rfl
  subst hc0_e; rw [Heap.union_empty] at hd hin hok
  simp only [lemma32StepForSetupPinSpec, Assn.iSup_apply] at hs'
  obtain ⟨bh, hdr, h5⟩ := hs'
  obtain ⟨h4, h_view, c4, c_view, hd4, rfl, rfl, h4', h_view'⟩ := h5
  obtain ⟨h3, h_slot, c3, c_slot, hd3, rfl, rfl, h3', h_slot'⟩ := h4'
  obtain ⟨h2, h_bab, c2, c_bab, hd2, rfl, rfl, h2', h_bab'⟩ := h3'
  obtain ⟨h1, h_hdr, c1, c_hdr, hd1, rfl, rfl, h1', h_hdr'⟩ := h2'
  obtain ⟨h0, h_b_pin, c0, c_b, hd0, rfl, rfl, h0', ⟨heq_b, h_b_orig⟩⟩ := h1'
  subst h_b_pin
  obtain ⟨⟨hargs, hCtx, hph, hclk, hInv⟩, hpot'⟩ := Assn.pure_mul_apply.mp h0'
  have h0_e : h0 = Heap.empty := by rcases hpot' with ⟨rfl, _⟩; rfl
  subst h0_e; rw [Heap.empty_union] at hd1 hd2 hd3 hd4 hd hin hok
  have hcb0 : c_b = 0 := zeroCredit_bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 h_base c_b h_b_orig
  set h_rest := ((h_hdr.union h_bab).union h_slot).union h_view
  have h_eq : (((h_base.union h_hdr).union h_bab).union h_slot).union h_view = h_base.union h_rest := by
    simp only [h_rest, Heap.union_assoc]
  have hd_br : h_base.Disjoint h_rest := by
    simp only [h_rest, Heap.disjoint_union_left, Heap.disjoint_union_right] at hd1 hd2 hd3 hd4 ⊢
    exact ⟨⟨⟨hd1, hd2.1⟩, hd3.1.1⟩, hd4.1.1.1⟩
  -- Run unpinned `hSFS`
  have hpre_unpin : ((lemma32StepForSetupSpec w stepCred KSetup KStep).withCost fun _ _ => 0).pre D args
      ((((h_base.union h_hdr).union h_bab).union h_slot).union h_view)
      ((c0 + c_b + c_hdr + c_bab + c_slot + c_view) + c_c0) := by
    refine ⟨_, Heap.empty, _, c_c0, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, hc0'⟩
    simp only [lemma32StepForSetupSpec, Assn.iSup_apply]
    refine ⟨bh, hdr, _, h_view, _, c_view, hd4, rfl, rfl, ?_, h_view'⟩
    refine ⟨_, h_slot, _, c_slot, hd3, rfl, rfl, ?_, h_slot'⟩
    refine ⟨_, h_bab, _, c_bab, hd2, rfl, rfl, ?_, h_bab'⟩
    refine ⟨h_base, h_hdr, c0 + c_b, c_hdr, hd1, rfl, rfl, ?_, h_hdr'⟩
    refine ⟨Heap.empty, h_base, c0, c_b, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl, ?_, h_b_orig⟩
    rw [Assn.pure_mul_apply]; exact ⟨⟨hargs, hCtx, hph, hclk, hInv⟩, hpot'⟩
  obtain ⟨body', hp', htri⟩ := hSFS
  rw [hp] at hp'; cases hp'
  obtain ⟨o, st', k, h', c', hrun, hpost, hd', hin', hok', hcost⟩ :=
    htri D args st ω ((((h_base.union h_hdr).union h_bab).union h_slot).union h_view) hf
      ((c0 + c_b + c_hdr + c_bab + c_slot + c_view) + c_c0)
      (by dsimp only; rw [Assn.pure_mul_apply]; exact ⟨hρ, hpre_unpin⟩) hd hin hok hw
  -- Prove `h_base.In st'.mem` directly from `hFVS_pin.run_step` + 5 stores to `ctrl + 0..5`!
  have hbase_in' : h_base.In st'.mem := by
    set ctrlBase := parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ
    set copyBase := parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ
    set copyStride := copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ
    set baseV := parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ
    set cap := parViewCap D.cfg.m D.cfg.Δ
    set cb := copyBlockAddr copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j
    set vh := bipViewAddr baseV D.cfg.n D.cfg.m D.cfg.Δ cap D.j
    have hph_inv := hInv.phase_inv
    rw [hph] at hph_inv
    obtain ⟨hfl, htr0, _, _, hWInv, _, _⟩ := hph_inv
    have hst_eq : st = startState [bh, hdr, D.j, D.tick] st.mem st.pos := by
      rw [← hargs]; exact state_eq_startState hρ
    have hrun' := hrun
    rw [hst_eq] at hrun'
    dsimp only [lemma32StepForSetup] at hrun'
    -- Unpack the 15 assigns before `fForViewSetup`
    obtain ⟨vn, _, hevn, r1, rfl⟩ := runs_seq_assign hrun'
    obtain ⟨vm, _, hevm, r2, rfl⟩ := runs_seq_assign r1
    obtain ⟨vB, _, hevB, r3, rfl⟩ := runs_seq_assign r2
    obtain ⟨vcb0, _, hevcb0, r4, rfl⟩ := runs_seq_assign r3
    obtain ⟨vcpb, _, hevcpb, r5, rfl⟩ := runs_seq_assign r4
    obtain ⟨vcps, _, hevcps, r6, rfl⟩ := runs_seq_assign r5
    obtain ⟨vbv, _, hevbv, r7, rfl⟩ := runs_seq_assign r6
    obtain ⟨vvs, _, hevvs, r8, rfl⟩ := runs_seq_assign r7
    obtain ⟨vctrl, _, hevctrl, r9, rfl⟩ := runs_seq_assign r8
    obtain ⟨vcb, _, hevcb, r10, rfl⟩ := runs_seq_assign r9
    obtain ⟨vvh, _, hevvh, r11, rfl⟩ := runs_seq_assign r10
    obtain ⟨vphiA, _, hevphiA, r12, rfl⟩ := runs_seq_assign r11
    obtain ⟨vlenP, _, hevlenP, r13, rfl⟩ := runs_seq_assign r12
    obtain ⟨vvn, _, hevvn, r14, rfl⟩ := runs_seq_assign r13
    obtain ⟨vfs, _, hevfs, r15, rfl⟩ := runs_seq_assign r14
    obtain ⟨vs1, body1, o1, sc1, k1, _, ha1, hp1_f, hb1, r16, rfl⟩ := runs_seq_call r15
    -- Extract sub-heaps from `h_hdr`, `h_slot`
    have hin_all := (Heap.in_union hd).mp hin
    have hin4 := (Heap.in_union hd4).mp hin_all.1
    have hin3 := (Heap.in_union hd3).mp hin4.1
    have hin2 := (Heap.in_union hd2).mp hin3.1
    have hin1 := (Heap.in_union hd1).mp hin2.1
    have hok4 := Heap.addrOk_union.mp hok
    have hok3 := Heap.addrOk_union.mp hok4.1
    have hok2 := Heap.addrOk_union.mp hok3.1
    have hok1 := Heap.addrOk_union.mp hok2.1
    -- Split `h_hdr` into `abInfo` (5 words) and tail (15 words), and `h_slot` into `ctrl`, `copyMem`, `vNode`, `forScr`
    rw [parBatchHdr_split_abInfo] at h_hdr'
    obtain ⟨h_abi, h_htail, _, _, hd_hdr_sp, rfl, _, h_abi', h_htail'⟩ := h_hdr'
    have hslot_u : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j D.S =
        Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList D.S) *
        (alg1CopyHdr cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.S.phiL.length D.S.cL.length D.S.remCap D.S.trunc *
          Assn.list (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ).phiArr (edgeNatList D.S.phiL) *
          alg1CopyRestNoPhi (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap D.S.trunc) *
        (Assn.free (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n *
          Assn.free (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) (alg1ForScratchSize D.cfg.m)) := by
      unfold copySlotMem copySlotForMem
      rw [hfl]
      exact congrArg (fun X => Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList D.S) * X *
        (Assn.free (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n *
          Assn.free (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) (alg1ForScratchSize D.cfg.m)))
        (alg1CopyMem_hdr_phi_split cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap D.S.trunc)
    rw [hslot_u] at h_slot'
    obtain ⟨hs12, hs_for, _, _, hds_12, rfl, _, hs12', hs_for'⟩ := h_slot'
    obtain ⟨h_ctrl, hs_cp, _, _, hds_cc, rfl, _, h_ctrl', hs_cp'⟩ := hs12'
    obtain ⟨hs_hp, h_cpRest, _, _, hds_hr, rfl, _, hs_hp', h_cpRest'⟩ := hs_cp'
    obtain ⟨h_cpHdr, h_phiArr, _, _, hds_hp, rfl, _, h_cpHdr', h_phiArr'⟩ := hs_hp'
    obtain ⟨h_vNode, h_forScr, _, _, hds_vf, rfl, _, h_vNode', h_forScr'⟩ := hs_for'
    -- Verify the loaded header & copyBlock values
    have hin_hdr_f := (Heap.in_union hd_hdr_sp).mp hin1.2
    have hgt : ∀ i (hi : i < 15), st.mem (hdr + (5 + i)) =
        [D.cfg.n, D.cfg.m, D.cfg.Δ, parCopies D.cfg.n, parBudget D.cfg.m D.cfg.Δ,
         parMaxDraws D.cfg.m D.cfg.Δ, D.uList.length, D.mask, parTapeBase hdr D.cfg.m,
         ctrlBase, copyBase, copyStride, baseV, bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap, cap][i]'hi := by
      intro i hi
      simpa [Nat.add_assoc] using list_get_in h_htail' hin_hdr_f.2 (i := i) hi
    have hvn : vn = D.cfg.n := by
      have := eval_load_reg_const hevn; simpa [startState, hgt 0 (by omega)] using this
    have hvm : vm = D.cfg.m := by
      have := eval_load_reg_const hevm; simpa [startState, hgt 1 (by omega)] using this
    have hvB : vB = parBudget D.cfg.m D.cfg.Δ := by
      have := eval_load_reg_const hevB; simpa [startState, hgt 4 (by omega)] using this
    have hvcb0 : vcb0 = ctrlBase := by
      have := eval_load_reg_const hevcb0; simpa [startState, hgt 9 (by omega)] using this
    have hvcpb : vcpb = copyBase := by
      have := eval_load_reg_const hevcpb; simpa [startState, hgt 10 (by omega)] using this
    have hvcps : vcps = copyStride := by
      have := eval_load_reg_const hevcps; simpa [startState, hgt 11 (by omega)] using this
    have hvbv : vbv = baseV := by
      have := eval_load_reg_const hevbv; simpa [startState, hgt 12 (by omega)] using this
    have hvvs : vvs = bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap := by
      have := eval_load_reg_const hevvs; simpa [startState, hgt 13 (by omega)] using this
    subst vn vm vB vcb0 vcpb vcps vbv vvs
    have hvctrl : vctrl = ctrlBase + 8 * D.j := by
      have := eval_add_mul_const_reg hevctrl; simpa [startState] using this
    have hvcb : vcb = cb := by
      have := eval_add_mul_reg_reg hevcb; simpa [startState, cb, copyBlockAddr] using this
    have hvvh : vvh = vh := by
      have := eval_add_mul_reg_reg hevvh; simpa [startState, vh, bipViewAddr] using this
    subst vctrl vcb vvh
    have hin_slot_12 := (Heap.in_union hds_12).mp hin3.2
    have hin_slot_cc := (Heap.in_union hds_cc).mp hin_slot_12.1
    have hin_slot_hr := (Heap.in_union hds_hr).mp hin_slot_cc.2
    have hin_slot_hp := (Heap.in_union hds_hp).mp hin_slot_hr.1
    have hin_slot_vf := (Heap.in_union hds_vf).mp hin_slot_12.2
    have hok_hdr_f := Heap.addrOk_union.mp hok1.2
    have hok_slot_12 := Heap.addrOk_union.mp hok3.2
    have hok_slot_cc := Heap.addrOk_union.mp hok_slot_12.1
    have hok_slot_hr := Heap.addrOk_union.mp hok_slot_cc.2
    have hok_slot_hp := Heap.addrOk_union.mp hok_slot_hr.1
    have hok_slot_vf := Heap.addrOk_union.mp hok_slot_12.2
    have hvphiA : vphiA = (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ).phiArr := by
      have h2' := list_get_in h_cpHdr' hin_slot_hp.1 (i := 2) (by simp)
      have := eval_load_reg_const hevphiA; simpa [startState] using this.trans h2'
    have hvlenP : vlenP = D.S.phiL.length := by
      have h7' := list_get_in h_cpHdr' hin_slot_hp.1 (i := 7) (by simp)
      have := eval_load_reg_const hevlenP; simpa [startState] using this.trans h7'
    subst vphiA hvlenP
    have hvvn : vvn = copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ := by
      obtain ⟨x1, y1, hx1, hy1, he1⟩ := eval_bin_eq hevvn
      obtain ⟨x2, y2, hx2, hy2, he2⟩ := eval_bin_eq hx1
      obtain ⟨x3, y3, hx3, hy3, he3⟩ := eval_bin_eq hx2
      have hx3' := eval_add_reg_const hx3
      obtain ⟨a4, b4, ha4, hb4, hy1'⟩ := eval_bin_eq hy1
      simp only [Expr.eval, Option.some.injEq] at hy2 hy3 hb4
      have ha4' := eval_const_eq ha4
      rw [he1, he2, he3, hx3', ← hy3, ← hy2, hy1', ha4', ← hb4]
      simp [startState, BinOp.eval, copyBlockVNode]
    have hvfs : vfs = copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ := by
      have h1' := eval_add_reg_reg hevfs
      simp only [Function.update_self, Function.update_of_ne (by decide : (4 : ℕ) ≠ 17),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 16),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 14),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 13),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 12),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 11),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 10),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 9),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 8),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 6),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 5)] at h1'
      rw [h1', hvvn]; unfold copyBlockVNode copyBlockForScr; omega
    subst vvn vfs
    have hvs1 : vs1 = [bh, vh, hdr, (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ).phiArr,
        D.S.phiL.length, copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ,
        copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ] := by
      simp [evalArgs, Expr.eval, startState] at ha1; exact ha1.symm
    subst vs1
    clear hevn hevm hevB hevcb0 hevcpb hevcps hevbv hevvs hevctrl hevcb hevvh hevphiA hevlenP hevvn hevfs
      r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 ha1
    have hwords1 : WordsOk w (startState [bh, vh, hdr,
        (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ).phiArr, D.S.phiL.length,
        copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ,
        copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ] st.mem st.pos) := by
      have hscr := hCtx.scr_end
      have hwb := hCtx.wb
      have hbh_w : bh < 2 ^ w := by have := hw.1 0; rw [hρ, hargs] at this; simpa [argRegs] using this
      have hhdr_w : hdr < 2 ^ w := by have := hw.1 1; rw [hρ, hargs] at this; simpa [argRegs] using this
      have hcb_end : cb + copyStride ≤ 2 ^ w := by
        have h1 : D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤
            parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by
          simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ) hCtx.j_lt
        unfold lemma32ParScratchSize at hscr; dsimp only at hscr
        change parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ +
          D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w
        unfold parCopyBase parCtrlBase parTapeBase; omega
      have hvh_w : vh < 2 ^ w := by
        have h1 : D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) +
            bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) ≤
            parCopies D.cfg.n * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) := by
          simpa only [Nat.succ_mul] using
            Nat.mul_le_mul_right (bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ)) hCtx.j_lt
        have hpos : 0 < bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) := by
          unfold bipViewSpace; omega
        unfold lemma32ParScratchSize at hscr; dsimp only at hscr
        unfold bipMultiViewSpace at hscr
        change parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ +
          D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) < 2 ^ w
        unfold parBaseV parCopyBase parCtrlBase parTapeBase; omega
      have hcs_def : copyStride = 2 * D.cfg.n + 28 * D.cfg.m + 4 * parBudget D.cfg.m D.cfg.Δ + 20 := rfl
      have hphiA_w : (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ).phiArr < 2 ^ w := by
        dsimp only [copyBlockCfg]; omega
      have hvn_w : copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w := by
        unfold copyBlockVNode; omega
      have hfs_w : copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w := by
        unfold copyBlockForScr; omega
      have hlenP_w : D.S.phiL.length < 2 ^ w := by
        have h1 := hInv.pc_rem_le
        have h2 := parBudget_le D.cfg.m D.cfg.Δ hCtx.Δ_ge
        have hsq := m_le_sq_pin D.cfg.n D.cfg.m
        unfold lemma32ParWordBound at hwb; omega
      refine wordsOk_startState (fun v hv => ?_) hw.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    -- Call `hFVS_pin.run_step` on `h_own_s := (((((h_base ∪ h_view) ∪ h_abi) ∪ h_bab) ∪ h_phiArr) ∪ h_vNode) ∪ h_forScr`!
    let h_own_s : Heap := (((((h_base.union h_view).union h_abi).union h_bab).union h_phiArr).union h_vNode).union h_forScr
    have hd_all_s : h_base.Disjoint h_view ∧ (h_base.union h_view).Disjoint h_abi ∧
        ((h_base.union h_view).union h_abi).Disjoint h_bab ∧
        (((h_base.union h_view).union h_abi).union h_bab).Disjoint h_phiArr ∧
        ((((h_base.union h_view).union h_abi).union h_bab).union h_phiArr).Disjoint h_vNode ∧
        (((((h_base.union h_view).union h_abi).union h_bab).union h_phiArr).union h_vNode).Disjoint h_forScr := by
      simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd1 hd2 hd3 hd4 hds_12 hds_cc hds_hr hds_hp hds_vf ⊢
      exact ⟨hd4.1.1.1,
        ⟨hd1.1, hd4.1.1.2.1.symm⟩,
        ⟨⟨hd2.1, hd4.1.2.symm⟩, hd2.2.1⟩,
        ⟨⟨⟨hd3.1.2.1.2.1.1, hd4.2.1.2.1.2.symm⟩, hd3.1.2.1.2.1.2.1⟩, hd3.1.2.1.2.2⟩,
        ⟨⟨⟨⟨hd3.2.1.1.1, hd4.2.2.1.symm⟩, hd3.2.1.1.2.1⟩, hd3.2.1.2⟩, hds_12.1.2.1.2⟩,
        ⟨⟨⟨⟨⟨hd3.2.2.1.1, hd4.2.2.2.symm⟩, hd3.2.2.1.2.1⟩, hd3.2.2.2⟩, hds_12.2.2.1.2⟩, hds_vf⟩⟩
    have hin_own_s : h_own_s.In st.mem := by
      refine (Heap.in_union hd_all_s.2.2.2.2.2).mpr ⟨(Heap.in_union hd_all_s.2.2.2.2.1).mpr
        ⟨(Heap.in_union hd_all_s.2.2.2.1).mpr ⟨(Heap.in_union hd_all_s.2.2.1).mpr
        ⟨(Heap.in_union hd_all_s.2.1).mpr ⟨(Heap.in_union hd_all_s.1).mpr ⟨hin1.1, hin4.2⟩,
          hin_hdr_f.1⟩, hin2.2⟩, hin_slot_hp.2⟩, hin_slot_vf.1⟩, hin_slot_vf.2⟩
    have hok_own_s : h_own_s.AddrOk w :=
      Heap.addrOk_union.mpr ⟨Heap.addrOk_union.mpr
        ⟨Heap.addrOk_union.mpr ⟨Heap.addrOk_union.mpr
        ⟨Heap.addrOk_union.mpr ⟨Heap.addrOk_union.mpr ⟨hok1.1, hok4.2⟩,
          hok_hdr_f.1⟩, hok2.2⟩, hok_slot_hp.2⟩, hok_slot_vf.1⟩, hok_slot_vf.2⟩
    let stMid : BipExtState (Fin D.cfg.m) := ⟨D.χ, D.S.phiL.toFinset, D.S.cL.toFinset, D.α, D.β⟩
    let SD : Alg1ForViewSetupData :=
      ⟨D.cfg, BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap, D.G, D.χ_base, D.missL0, D.ns,
       stMid, D.U, parBaseAB hdr, D.kBaseA, D.baseABL, edgeNatList D.S.phiL⟩
    have hphiNd : D.S.phiL.Nodup := by
      unfold alg1CopyRestNoPhi at h_cpRest'
      obtain ⟨r6, _, _, _, _, _, _, r6', _⟩ := h_cpRest'
      obtain ⟨r5, _, _, _, _, _, _, r5', _⟩ := r6'
      obtain ⟨r4, _, _, _, _, _, _, r4', _⟩ := r5'
      obtain ⟨r3, _, _, _, _, _, _, r3', _⟩ := r4'
      obtain ⟨r2, _, _, _, _, _, _, r2', _⟩ := r3'
      obtain ⟨r1', _, _, _, _, _, _, r1'', _⟩ := r2'
      obtain ⟨r0', _, _, _, _, _, _, r0'', _⟩ := r1''
      exact r0''.1.2.2.1
    let costS : ℕ :=
      KPrep * (SD.baseABL.length + SD.numSets +
        SD.G.colorCount SD.stMid.χ SD.stMid.α + SD.G.colorCount SD.stMid.χ SD.stMid.β + SD.phiL.length + 1) +
      KInit * ((SD.G.colorCount SD.stMid.χ SD.stMid.α + SD.G.colorCount SD.stMid.χ SD.stMid.β +
        SD.phiL.length + 1) * (Nat.log 2 (max SD.cfg.n 2) + 1)) + 80
    have hpre_s : ((alg1ForViewSetupPinSpec h_base).withCost fun D _ =>
        KPrep * (D.baseABL.length + D.numSets +
          D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β + D.phiL.length + 1) +
        KInit * ((D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β +
          D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 80).pre SD
        [bh, vh, hdr, (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ).phiArr,
         D.S.phiL.length, copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ,
         copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ] h_own_s
        ((0 + c_view + 0 + 0 + 0 + 0 + 0) + (costS : ℤ)) := by
      refine ⟨h_own_s, Heap.empty, 0 + c_view + 0 + 0 + 0 + 0 + 0, (costS : ℤ),
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, ⟨rfl, rfl⟩⟩
      simp only [alg1ForViewSetupPinSpec, Assn.iSup_apply]
      refine ⟨bh, vh, hdr, (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ).phiArr,
        copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ, copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ,
        _, h_forScr, _, 0, hd_all_s.2.2.2.2.2, rfl, rfl, ?_,
        by rw [← zeroCredit_free _ _ _ _ h_forScr']; exact h_forScr'⟩
      refine ⟨_, h_vNode, _, 0, hd_all_s.2.2.2.2.1, rfl, rfl, ?_,
        by rw [← zeroCredit_free _ _ _ _ h_vNode']; exact h_vNode'⟩
      refine ⟨_, h_phiArr, _, 0, hd_all_s.2.2.2.1, rfl, rfl, ?_,
        by rw [← zeroCredit_list _ _ _ _ h_phiArr']; exact h_phiArr'⟩
      refine ⟨_, h_bab, _, 0, hd_all_s.2.2.1, rfl, rfl, ?_,
        by rw [← zeroCredit_list _ _ _ _ h_bab']; exact h_bab'⟩
      refine ⟨_, h_abi, _, 0, hd_all_s.2.1, rfl, rfl, ?_,
        by rw [← zeroCredit_list _ _ _ _ h_abi']; exact h_abi'⟩
      refine ⟨h_base, h_view, 0, c_view, hd_all_s.1, rfl, rfl, ?_, h_view'⟩
      rw [Assn.pure_mul_apply]
      refine ⟨⟨by simp [SD, length_edgeNatList], hCtx.bip, hCtx.u_match, hCtx.α_in, hCtx.β_in,
        hCtx.αβ, hCtx.baseAB, hWInv, ?_, ?_, ?_⟩, rfl, by rw [← hcb0]; exact h_b_orig⟩
      · exact hphiNd.map fun a b h => Fin.ext h
      · intro e he
        obtain ⟨f', hf', rfl⟩ := List.mem_map.mp he
        have hf_phi : f' ∈ D.S.phiL.toFinset := List.mem_toFinset.mpr hf'
        refine ⟨f'.2, hf_phi, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp hWInv.disjoint hf_phi
          ((hWInv.C_eq f' (hWInv.Phi_sub hf_phi)).mp hne)
      · intro e he
        exact List.mem_map.mpr ⟨e, List.mem_toFinset.mp he, rfl⟩
    obtain ⟨h_s', _, hpost_s, _, hin_s', _, _, _⟩ :=
      Meets.run_step hFVS_pin hp1_f hpre_s (Heap.disjoint_empty_right _)
        (by rw [Heap.union_empty]; exact hin_own_s) hok_own_s hwords1 hb1
    -- Extract `h_base.In sc1.mem` from `hpost_s`!
    have hin_s_m : h_s'.In sc1.mem := by rw [Heap.union_empty] at hin_s'; exact hin_s'
    obtain ⟨h_sm, _, _, _, hd_sgc, rfl, _, h_sm', _⟩ := hpost_s
    simp only [alg1ForViewSetupPinSpec, Spec.withCost, Assn.iSup_apply] at h_sm'
    obtain ⟨bh', vh', abInfo', phiB', vn', fs', L', hsp6⟩ := h_sm'
    obtain ⟨hsp5, _, _, _, hdp5, rfl, _, hsp5', _⟩ := hsp6
    obtain ⟨hsp4, _, _, _, hdp4, rfl, _, hsp4', _⟩ := hsp5'
    obtain ⟨hsp3, _, _, _, hdp3, rfl, _, hsp3', _⟩ := hsp4'
    obtain ⟨hsp2, _, _, _, hdp2, rfl, _, hsp2', _⟩ := hsp3'
    obtain ⟨hsp1, _, _, _, hdp1, rfl, _, hsp1', _⟩ := hsp2'
    obtain ⟨_, ⟨heq_b1, _⟩⟩ := Assn.pure_mul_apply.mp hsp1'
    subst hsp1
    have hbase_in1 : h_base.In sc1.mem :=
      ((Heap.in_union hdp1).mp ((Heap.in_union hdp2).mp ((Heap.in_union hdp3).mp
        ((Heap.in_union hdp4).mp ((Heap.in_union hdp5).mp
        ((Heap.in_union hd_sgc).mp hin_s_m).1).1).1).1).1).1
    -- Remaining 5 stores are at `ctrl + 0, +1, +3, +4, +5`, all disjoint from `h_base`!
    obtain ⟨x0, v0, _, hx0, _, r17, rfl⟩ := runs_seq_store r16
    obtain ⟨x1, v1, _, hx1, _, r18, rfl⟩ := runs_seq_store r17
    obtain ⟨x3, v3, _, hx3, _, r19, rfl⟩ := runs_seq_store r18
    obtain ⟨x4, v4, _, hx4, _, r20, rfl⟩ := runs_seq_store r19
    obtain ⟨x5, v5, _, hx5, _, r21, rfl⟩ := runs_seq_store r20
    obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp r21
    have hx0_eq : x0 = ctrlBase + 8 * D.j := by simpa [Expr.eval, startState] using hx0.symm
    have hx1_eq : x1 = ctrlBase + 8 * D.j + 1 := by
      have := eval_add_reg_const hx1; simpa [startState] using this
    have hx3_eq : x3 = ctrlBase + 8 * D.j + 3 := by
      have := eval_add_reg_const hx3; simpa [startState] using this
    have hx4_eq : x4 = ctrlBase + 8 * D.j + 4 := by
      have := eval_add_reg_const hx4; simpa [startState] using this
    have hx5_eq : x5 = ctrlBase + 8 * D.j + 5 := by
      have := eval_add_reg_const hx5; simpa [startState] using this
    subst x0 x1 x3 x4 x5
    have hdisj_b_ctrl : h_base.Disjoint h_ctrl := by
      simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd3
      exact hd3.1.1.1.1
    have hnot_in_b : ∀ i < 8, h_base (ctrlBase + 8 * D.j + i) = none := fun i hi => by
      have hne : h_ctrl (ctrlBase + 8 * D.j + i) ≠ none :=
        (list_dom h_ctrl' _).mpr ⟨by omega, by rw [length_copySlotCtrlList]; omega⟩
      exact (hdisj_b_ctrl _).resolve_right hne
    intro a v hav
    have ha_ne : ∀ i < 8, a ≠ ctrlBase + 8 * D.j + i := fun i hi heq => by
      subst heq; rw [hnot_in_b i hi] at hav; cases hav
    have ha0 : a ≠ ctrlBase + 8 * D.j := by simpa using ha_ne 0 (by omega)
    simp only [Function.update_of_ne (ha_ne 5 (by omega)), Function.update_of_ne (ha_ne 4 (by omega)),
      Function.update_of_ne (ha_ne 3 (by omega)), Function.update_of_ne (ha_ne 1 (by omega)),
      Function.update_of_ne ha0]
    exact hbase_in1 a v hav
  -- Unpack `hpost` and swap `h_base'` back to `h_base` via `pin_swap_heap`!
  obtain ⟨h_main, h_gc, c_main, c_gc, hd_gc, rfl, rfl, hmain', hgc'⟩ := hpost
  simp only [lemma32StepForSetupSpec, Spec.withCost, Assn.iSup_apply] at hmain'
  obtain ⟨bh', hdr', S', hp5⟩ := hmain'
  obtain ⟨hp4, h_view_p, cp4, c_view_p, hdp4, rfl, rfl, hp4', h_view_p'⟩ := hp5
  obtain ⟨hp3, h_slot_p, cp3, c_slot_p, hdp3, rfl, rfl, hp3', h_slot_p'⟩ := hp4'
  obtain ⟨hp2, h_bab_p, cp2, c_bab_p, hdp2, rfl, rfl, hp2', h_bab_p'⟩ := hp3'
  obtain ⟨hp1, h_hdr_p, cp1, c_hdr_p, hdp1, rfl, rfl, hp1', h_hdr_p'⟩ := hp2'
  obtain ⟨hp0, h_b_p, cp0, c_bp, hdp0, rfl, rfl, hp0', h_b_p'⟩ := hp1'
  obtain ⟨⟨hargs', ho0, hS'ph, hInv'⟩, hpot_p'⟩ := Assn.pure_mul_apply.mp hp0'
  rw [hargs] at hargs'
  injection hargs' with hbh_eq hargs1
  injection hargs1 with hhdr_eq _
  subst hbh_eq hhdr_eq
  have hp0_e : hp0 = Heap.empty := by rcases hpot_p' with ⟨rfl, _⟩; rfl
  subst hp0_e; rw [Heap.empty_union] at hdp1 hdp2 hdp3 hdp4 hd_gc hd' hin' hok'
  have hcbp0 : c_bp = 0 := zeroCredit_bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 h_b_p c_bp h_b_p'
  set h_rest' := ((h_hdr_p.union h_bab_p).union h_slot_p).union h_view_p
  have hd_b'_r' : h_b_p.Disjoint h_rest' := by
    simp only [h_rest', Heap.disjoint_union_left, Heap.disjoint_union_right] at hdp1 hdp2 hdp3 hdp4 ⊢
    exact ⟨⟨⟨hdp1, hdp2.1⟩, hdp3.1.1⟩, hdp4.1.1.1⟩
  have h_eq' : (((h_b_p.union h_hdr_p).union h_bab_p).union h_slot_p).union h_view_p =
      h_b_p.union h_rest' := by simp only [h_rest', Heap.union_assoc]
  have hdom : ∀ a, h_rest' a ≠ none → h_rest a ≠ none := fun a ha => by
    simp only [h_rest, h_rest', union_ne_none_iff, list_dom h_hdr_p', list_dom h_bab_p',
      copySlotMem_dom hInv' h_slot_p', bipView_dom h_view_p',
      list_dom h_hdr', list_dom h_bab', copySlotMem_dom hInv h_slot', bipView_dom h_view'] at ha ⊢
    exact ha
  rw [h_eq] at hd hin hok
  rw [h_eq'] at hd_gc hd' hin' hok'
  obtain ⟨hd_new, hd_new_hf, hin_new, hok_new⟩ :=
    pin_swap_heap hd_br hd hok hd_b'_r' hd_gc hd' hin' hok' hbase_in' hdom
  refine ⟨o, st', k, h_base.union h_rest', cp0 + c_bp + c_hdr_p + c_bab_p + c_slot_p + c_view_p + c_gc,
    hrun, ?_, hd_new_hf, hin_new, hok_new, hcost⟩
  have hd_1' : h_base.Disjoint h_hdr_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_right] at hd_new; exact hd_new.1.1.1
  have hd_2' : (h_base.union h_hdr_p).Disjoint h_bab_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_new hdp2 ⊢
    exact ⟨hd_new.1.1.2, hdp2.2⟩
  have hd_3' : ((h_base.union h_hdr_p).union h_bab_p).Disjoint h_slot_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_new hdp3 ⊢
    exact ⟨⟨hd_new.1.2, hdp3.1.2⟩, hdp3.2⟩
  have hd_4' : (((h_base.union h_hdr_p).union h_bab_p).union h_slot_p).Disjoint h_view_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_new hdp4 ⊢
    exact ⟨⟨⟨hd_new.2, hdp4.1.1.2⟩, hdp4.1.2⟩, hdp4.2⟩
  refine ⟨h_base.union h_rest', Heap.empty, cp0 + c_bp + c_hdr_p + c_bab_p + c_slot_p + c_view_p, c_gc,
    Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, hgc'⟩
  simp only [lemma32StepForSetupPinSpec, Spec.withCost, Assn.iSup_apply]
  refine ⟨bh, hdr, S', ?_⟩
  rw [show h_base.union h_rest' =
      (((h_base.union h_hdr_p).union h_bab_p).union h_slot_p).union h_view_p by
    simp only [h_rest', Heap.union_assoc]]
  refine ⟨_, h_view_p, _, c_view_p, hd_4', rfl, rfl, ?_, h_view_p'⟩
  refine ⟨_, h_slot_p, _, c_slot_p, hd_3', rfl, rfl, ?_, h_slot_p'⟩
  refine ⟨_, h_bab_p, _, c_bab_p, hd_2', rfl, rfl, ?_, h_bab_p'⟩
  refine ⟨h_base, h_hdr_p, cp0 + c_bp, c_hdr_p, hd_1', rfl, rfl, ?_, h_hdr_p'⟩
  refine ⟨Heap.empty, h_base, cp0, c_bp, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl,
    ?_, rfl, by rw [hcbp0, ← hcb0]; exact h_b_orig⟩
  rw [Assn.pure_mul_apply]; exact ⟨⟨hargs, ho0, hS'ph, hInv'⟩, hpot_p'⟩

/-! ### 5. Pinned `lemma32StepWhile` and `lemma32AdvanceCopy` -/

/-- Pinned specification of `lemma32StepWhile`. -/
def lemma32StepWhilePinSpec (w stepCred KSetup KStep : ℕ) (h_base : Heap) :
    Spec Lemma32CopyStepData where
  pre D args := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ),
    ⌜args = [bh, hdr, uArr, D.j, D.tick] ∧
      Lemma32BatchCtxValid w D hdr ∧
      D.S.phase = .whilePhase ∧ D.S.clock = D.tick ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick D.S D.χ D.ns⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S) *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j D.S *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base D.χ D.missL0 D.ns
  post D args ret := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ)
      (S' : CopySlotState D.G D.cfg.Δ D.α D.β) (χ' : Fin D.cfg.m → Option ℕ) (ns' : ℕ),
    ⌜args = [bh, hdr, uArr, D.j, D.tick] ∧ ret = 0 ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) S' χ' ns'⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S') *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j S' *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base χ' D.missL0 ns'

theorem lemma32StepWhile_pin_meets {w : ℕ} {p : Program} {h_base : Heap}
    {f fDrawEdge fWhileFinish stepCred KSetup KStep : ℕ}
    (P : Alg1StepProcs p)
    (hp : p.procs[f]? = some (lemma32StepWhile fDrawEdge P.fWhileStep fWhileFinish))
    (hDE : Meets w p fDrawEdge ((lemma32DrawEdgeSpec w).withCost fun D _ =>
      45 * tapeDrawSteps ⟨parTapeBase 0 D.m, D.drawPos, (D.j + 1) * parMaxDraws D.m D.Δ,
        D.lenU, 0, D.xs, D.tmpDraw⟩ + 130))
    (hWS : Meets w p P.fWhileStep ((alg1WhileStepSpec stepCred).withCost fun _ _ => 0))
    (hWF : Meets w p fWhileFinish ((lemma32WhileFinishSpec w).withCost fun _ _ => 110))
    (hSW : Meets w p f ((lemma32StepWhileSpec w stepCred KSetup KStep).withCost fun _ _ => 0)) :
    Meets w p f ((lemma32StepWhilePinSpec w stepCred KSetup KStep h_base).withCost fun _ _ => 0) := by
  refine ⟨lemma32StepWhile fDrawEdge P.fWhileStep fWhileFinish, hp,
    fun D args st ω h hf c hP hd hin hok hw => ?_⟩
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hP
  obtain ⟨h_s, h_c0, c_s, c_c0, _, rfl, rfl, hs', hc0'⟩ := hpre
  have hc0_e : h_c0 = Heap.empty := by rcases hc0' with ⟨rfl, _⟩; rfl
  subst hc0_e; rw [Heap.union_empty] at hd hin hok
  simp only [lemma32StepWhilePinSpec, Assn.iSup_apply] at hs'
  obtain ⟨bh, hdr, uArr, h6⟩ := hs'
  obtain ⟨h5, h_view, c5, c_view, hd5, rfl, rfl, h5', h_view'⟩ := h6
  obtain ⟨h4, h_slot, c4, c_slot, hd4, rfl, rfl, h4', h_slot'⟩ := h5'
  obtain ⟨h3, h_uArr, c3, c_uArr, hd3, rfl, rfl, h3', h_uArr'⟩ := h4'
  obtain ⟨h2, h_xs, c2, c_xs, hd2, rfl, rfl, h2', h_xs'⟩ := h3'
  obtain ⟨h1, h_hdr, c1, c_hdr, hd1, rfl, rfl, h1', h_hdr'⟩ := h2'
  obtain ⟨h0, h_b_pin, c0, c_b, hd0, rfl, rfl, h0', ⟨heq_b, h_b_orig⟩⟩ := h1'
  subst h_b_pin
  obtain ⟨⟨hargs, hCtx, hph, hclk, hInv⟩, hpot'⟩ := Assn.pure_mul_apply.mp h0'
  have h0_e : h0 = Heap.empty := by rcases hpot' with ⟨rfl, _⟩; rfl
  subst h0_e; rw [Heap.empty_union] at hd1 hd2 hd3 hd4 hd5 hd hin hok
  have hcb0 : c_b = 0 := zeroCredit_bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 h_base c_b h_b_orig
  set h_rest := (((h_hdr.union h_xs).union h_uArr).union h_slot).union h_view
  have h_eq : ((((h_base.union h_hdr).union h_xs).union h_uArr).union h_slot).union h_view =
      h_base.union h_rest := by simp only [h_rest, Heap.union_assoc]
  have hd_br : h_base.Disjoint h_rest := by
    simp only [h_rest, Heap.disjoint_union_left, Heap.disjoint_union_right] at hd1 hd2 hd3 hd4 hd5 ⊢
    exact ⟨⟨⟨⟨hd1, hd2.1⟩, hd3.1.1⟩, hd4.1.1.1⟩, hd5.1.1.1.1⟩
  -- Run unpinned `hSW`
  have hpre_unpin : ((lemma32StepWhileSpec w stepCred KSetup KStep).withCost fun _ _ => 0).pre D args
      (((((h_base.union h_hdr).union h_xs).union h_uArr).union h_slot).union h_view)
      ((c0 + c_b + c_hdr + c_xs + c_uArr + c_slot + c_view) + c_c0) := by
    refine ⟨_, Heap.empty, _, c_c0, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, hc0'⟩
    simp only [lemma32StepWhileSpec, Assn.iSup_apply]
    refine ⟨bh, hdr, uArr, _, h_view, _, c_view, hd5, rfl, rfl, ?_, h_view'⟩
    refine ⟨_, h_slot, _, c_slot, hd4, rfl, rfl, ?_, h_slot'⟩
    refine ⟨_, h_uArr, _, c_uArr, hd3, rfl, rfl, ?_, h_uArr'⟩
    refine ⟨_, h_xs, _, c_xs, hd2, rfl, rfl, ?_, h_xs'⟩
    refine ⟨h_base, h_hdr, c0 + c_b, c_hdr, hd1, rfl, rfl, ?_, h_hdr'⟩
    refine ⟨Heap.empty, h_base, c0, c_b, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl, ?_, h_b_orig⟩
    rw [Assn.pure_mul_apply]; exact ⟨⟨hargs, hCtx, hph, hclk, hInv⟩, hpot'⟩
  obtain ⟨body', hp', htri⟩ := hSW
  rw [hp] at hp'; cases hp'
  obtain ⟨o, st', k, h', c', hrun, hpost, hd', hin', hok', hcost⟩ :=
    htri D args st ω (((((h_base.union h_hdr).union h_xs).union h_uArr).union h_slot).union h_view) hf
      ((c0 + c_b + c_hdr + c_xs + c_uArr + c_slot + c_view) + c_c0)
      (by dsimp only; rw [Assn.pure_mul_apply]; exact ⟨hρ, hpre_unpin⟩) hd hin hok hw
  -- Prove `h_base.In st'.mem` directly via `hDE.run_step` + `footRuns_alg1WhileStep` + `hWS.run_step` + `hWF`!
  have hbase_in' : h_base.In st'.mem := by
    set ctrlBase := parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ
    set copyBase := parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ
    set copyStride := copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ
    set baseV := parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ
    set cap := parViewCap D.cfg.m D.cfg.Δ
    set cb := copyBlockAddr copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j
    set vh := bipViewAddr baseV D.cfg.n D.cfg.m D.cfg.Δ cap D.j
    have hph_inv := hInv.phase_inv
    rw [hph] at hph_inv
    obtain ⟨hfl, htr0, hrem1, _, hclk_eq, hWInv, _, _⟩ := hph_inv
    have hst_eq : st = startState [bh, hdr, uArr, D.j, D.tick] st.mem st.pos := by
      rw [← hargs]; exact state_eq_startState hρ
    have hrun' := hrun
    rw [hst_eq] at hrun'
    dsimp only [lemma32StepWhile] at hrun'
    have hin_all := (Heap.in_union hd).mp hin
    have hin5 := (Heap.in_union hd5).mp hin_all.1
    have hin4 := (Heap.in_union hd4).mp hin5.1
    have hin3 := (Heap.in_union hd3).mp hin4.1
    have hin2 := (Heap.in_union hd2).mp hin3.1
    have hin1 := (Heap.in_union hd1).mp hin2.1
    have hok5 := Heap.addrOk_union.mp hok
    have hok4 := Heap.addrOk_union.mp hok5.1
    have hok3 := Heap.addrOk_union.mp hok4.1
    have hok2 := Heap.addrOk_union.mp hok3.1
    have hok1 := Heap.addrOk_union.mp hok2.1
    -- Split `h_slot` into `h_ctrl`, `h_copy`, `h_forMem`
    have hslot_u : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j D.S =
        Assn.list (ctrlBase + 8 * D.j) [0, D.S.clock, D.S.drawPos, 0, 0, 0, D.S.tmpDraw, 0] *
        alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap 0 *
        copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
          (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m
          (none : Option (ForViewLiveState D.G D.cfg.Δ D.α D.β)) := by
      unfold copySlotMem copySlotCtrlList; rw [hph, hfl, htr0]; rfl
    rw [hslot_u] at h_slot'
    obtain ⟨hs12, h_forMem, c_s12, c_fm, hds_12, rfl, rfl, hs12', h_forMem'⟩ := h_slot'
    obtain ⟨h_ctrl, h_copy, c_ctrl, c_copy, hds_cc, rfl, rfl, h_ctrl', h_copy'⟩ := hs12'
    have hin_s12 := (Heap.in_union hds_12).mp hin4.2
    have hin_scc := (Heap.in_union hds_cc).mp hin_s12.1
    have hok_s12 := Heap.addrOk_union.mp hok4.2
    have hok_scc := Heap.addrOk_union.mp hok_s12.1
    -- Step 1: `exh := fDrawEdge(hdr, j)`
    obtain ⟨vs1, body1, o1, sc1, k1, _, ha1, hp1_f, hb1, r1, rfl⟩ := runs_seq_call hrun'
    have hvs1 : vs1 = [hdr, D.j] := by simp [evalArgs, Expr.eval, startState] at ha1; exact ha1.symm
    subst vs1
    have hwords1 := wordsOk_startState_of_evalArgs (by rw [hst_eq] at hw; exact hw) ha1
    set h_own1 := (h_hdr.union h_xs).union h_ctrl
    set h_fr1 := (((h_base.union h_uArr).union h_copy).union h_forMem).union h_view
    have hd_de_parts : h_hdr.Disjoint h_xs ∧ (h_hdr.union h_xs).Disjoint h_ctrl ∧ h_own1.Disjoint h_fr1 ∧
        h_base.Disjoint h_uArr ∧ (h_base.union h_uArr).Disjoint h_copy ∧
        ((h_base.union h_uArr).union h_copy).Disjoint h_forMem ∧
        (((h_base.union h_uArr).union h_copy).union h_forMem).Disjoint h_view := by
      simp only [h_own1, h_fr1, Heap.disjoint_union_left, Heap.disjoint_union_right] at hd1 hd2 hd3 hd4 hd5 hds_12 hds_cc ⊢
      exact ⟨hd2.2,
        ⟨hd4.1.1.1.1.2, hd4.1.1.1.2⟩,
        ⟨⟨⟨⟨⟨⟨hd1.symm, hd2.1.symm⟩, hd4.1.1.1.1.1.symm⟩,
            ⟨⟨hd3.1.2, hd3.2⟩, hd4.1.1.2.symm⟩⟩,
           ⟨⟨hd4.1.2.1.1.2, hd4.1.2.1.2⟩, hds_cc⟩⟩,
          ⟨⟨hd4.2.1.1.2, hd4.2.1.2⟩, hds_12.1⟩⟩,
         ⟨⟨hd5.1.1.1.2, hd5.1.1.2⟩, hd5.2.1.1⟩⟩,
        hd3.1.1,
        ⟨hd4.1.2.1.1.1, hd4.1.2.2⟩,
        ⟨⟨hd4.2.1.1.1, hd4.2.2⟩, hds_12.2⟩,
        ⟨⟨⟨hd5.1.1.1.1, hd5.1.2⟩, hd5.2.1.2⟩, hd5.2.2⟩⟩
    have hin_own1_fr1 : (h_own1.union h_fr1).In st.mem := by
      have ho : h_own1.In st.mem :=
        (Heap.in_union hd_de_parts.2.1).mpr ⟨(Heap.in_union hd_de_parts.1).mpr ⟨hin1.2, hin2.2⟩, hin_scc.1⟩
      have hf1 : h_fr1.In st.mem :=
        (Heap.in_union hd_de_parts.2.2.2.2.2.2).mpr ⟨(Heap.in_union hd_de_parts.2.2.2.2.2.1).mpr
          ⟨(Heap.in_union hd_de_parts.2.2.2.2.1).mpr ⟨(Heap.in_union hd_de_parts.2.2.2.1).mpr
            ⟨hin1.1, hin3.2⟩, hin_scc.2⟩, hin_s12.2⟩, hin5.2⟩
      exact (Heap.in_union hd_de_parts.2.2.1).mpr ⟨ho, hf1⟩
    have hok_own1 : h_own1.AddrOk w :=
      Heap.addrOk_union.mpr ⟨Heap.addrOk_union.mpr ⟨hok1.2, hok2.2⟩, hok_scc.1⟩
    set DE : Lemma32DrawEdgeData :=
      ⟨D.cfg.n, D.cfg.m, D.cfg.Δ, D.uList.length, D.mask, D.α, D.β, D.kBaseA, D.baseABL.length,
       D.xs, D.j, 0, D.S.clock, D.S.drawPos, 0, 0, 0, D.S.tmpDraw⟩
    set costDE : ℕ :=
      45 * tapeDrawSteps ⟨parTapeBase 0 DE.m, DE.drawPos, (DE.j + 1) * parMaxDraws DE.m DE.Δ,
        DE.lenU, 0, DE.xs, DE.tmpDraw⟩ + 130
    have hpre1 : ((lemma32DrawEdgeSpec w).withCost fun D _ =>
        45 * tapeDrawSteps ⟨parTapeBase 0 D.m, D.drawPos, (D.j + 1) * parMaxDraws D.m D.Δ,
          D.lenU, 0, D.xs, D.tmpDraw⟩ + 130).pre DE [hdr, D.j] h_own1 ((0 + 0 + 0) + (costDE : ℤ)) := by
      refine ⟨h_own1, Heap.empty, 0 + 0 + 0, (costDE : ℤ),
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, ⟨rfl, rfl⟩⟩
      simp only [lemma32DrawEdgeSpec, Assn.iSup_apply]
      refine ⟨hdr, h_hdr.union h_xs, h_ctrl, 0 + 0, 0, hd_de_parts.2.1, rfl, rfl, ?_,
        by rw [← zeroCredit_list _ _ _ _ h_ctrl']; exact h_ctrl'⟩
      refine ⟨h_hdr, h_xs, 0, 0, hd_de_parts.1, rfl, rfl, ?_,
        by rw [← zeroCredit_list _ _ _ _ h_xs']; exact h_xs'⟩
      rw [Assn.pure_mul_apply]
      refine ⟨⟨rfl, hCtx.j_lt, hCtx.xs_len, hInv.draw_hi, hCtx.scr_end, ?_⟩,
        by rw [← zeroCredit_list _ _ _ _ h_hdr']; exact h_hdr'⟩
      have := hCtx.wb; unfold lemma32ParWordBound at this; omega
    obtain ⟨h_de', _, hpost1, hd_de1, hin_de1, hok_de1, hw1, _⟩ :=
      Meets.run_step hDE hp1_f hpre1 hd_de_parts.2.2.1 hin_own1_fr1 hok_own1 hwords1 hb1
    have hin_fr1' : h_fr1.In sc1.mem := ((Heap.in_union hd_de1).mp hin_de1).2
    have hin_fr1_p : h_base.In sc1.mem ∧ h_uArr.In sc1.mem ∧ h_copy.In sc1.mem ∧
        h_forMem.In sc1.mem ∧ h_view.In sc1.mem := by
      have h4' := (Heap.in_union hd_de_parts.2.2.2.2.2.2).mp hin_fr1'
      have h3' := (Heap.in_union hd_de_parts.2.2.2.2.2.1).mp h4'.1
      have h2' := (Heap.in_union hd_de_parts.2.2.2.2.1).mp h3'.1
      have h1' := (Heap.in_union hd_de_parts.2.2.2.1).mp h2'.1
      exact ⟨h1'.1, h1'.2, h2'.2, h3'.2, h4'.2⟩
    -- Check branch `if exh == 1`
    obtain ⟨vc, _, hevc, hbr, rfl⟩ := runs_cond_iff.mp r1
    by_cases hvc : vc = 0
    · -- `exh ≠ 1` (`o1.value = 0`), so `tapeDrawModel = some (val, nextPos)`
      simp only [hvc, ↓reduceIte] at hbr
      obtain ⟨h_dem, _, _, _, hd_degc, rfl, _, h_dem', _⟩ := hpost1
      simp only [lemma32DrawEdgeSpec, Spec.withCost, Assn.iSup_apply] at h_dem'
      obtain ⟨hdr', hde2, h_ctrl1, _, _, hd_de2, rfl, _, hde2', h_ctrl1'⟩ := h_dem'
      obtain ⟨h_hdr1, h_xs1, _, _, hd_de1a, rfl, _, h_hdr1', h_xs1'⟩ := hde2'
      cases hmod : tapeDrawModel D.xs ((D.j + 1) * parMaxDraws D.cfg.m D.cfg.Δ) D.uList.length D.S.drawPos with
      | none =>
        rw [show DE.xs = D.xs from rfl, show DE.j = D.j from rfl, show DE.m = D.cfg.m from rfl,
          show DE.Δ = D.cfg.Δ from rfl, show DE.lenU = D.uList.length from rfl,
          show DE.drawPos = D.S.drawPos from rfl, hmod] at h_ctrl1'
        obtain ⟨⟨_, ho1_1⟩, _⟩ := Assn.pure_mul_apply.mp h_ctrl1'
        have hv1 : vc = 1 := by
          obtain ⟨x, y, hx, hy, hvc_eq⟩ := eval_bin_eq hevc
          simp only [Expr.eval, Function.update_self, Option.some.injEq] at hx
          have hy' := eval_const_eq hy
          rw [hvc_eq, ← hx, hy', ho1_1]; rfl
        omega
      | some vp =>
        rcases vp with ⟨val, nextPos⟩
        rw [show DE.xs = D.xs from rfl, show DE.j = D.j from rfl, show DE.m = D.cfg.m from rfl,
          show DE.Δ = D.cfg.Δ from rfl, show DE.lenU = D.uList.length from rfl,
          show DE.drawPos = D.S.drawPos from rfl, hmod] at h_ctrl1'
        obtain ⟨⟨hargs_de, ho1_0, _, _, hval_lt⟩, h_ctrl1''⟩ := Assn.pure_mul_apply.mp h_ctrl1'
        injection hargs_de with hhdr_eq _
        subst hhdr_eq
        -- Unpack the 13 assigns before `fWhileStep`
        obtain ⟨vα, _, hevα, r2, rfl⟩ := runs_seq_assign hbr
        obtain ⟨vβ, _, hevβ, r3, rfl⟩ := runs_seq_assign r2
        obtain ⟨vcb0, _, hevcb0, r4, rfl⟩ := runs_seq_assign r3
        obtain ⟨vcpb, _, hevcpb, r5, rfl⟩ := runs_seq_assign r4
        obtain ⟨vcps, _, hevcps, r6, rfl⟩ := runs_seq_assign r5
        obtain ⟨vbv, _, hevbv, r7, rfl⟩ := runs_seq_assign r6
        obtain ⟨vvs, _, hevvs, r8, rfl⟩ := runs_seq_assign r7
        obtain ⟨vctrl, _, hevctrl, r9, rfl⟩ := runs_seq_assign r8
        obtain ⟨vidx, _, hevidx, r10, rfl⟩ := runs_seq_assign r9
        obtain ⟨ve, _, heve, r11, rfl⟩ := runs_seq_assign r10
        obtain ⟨vcb, _, hevcb, r12, rfl⟩ := runs_seq_assign r11
        obtain ⟨vvh, _, hevvh, r13, rfl⟩ := runs_seq_assign r12
        obtain ⟨vrem, _, hevrem, r14, rfl⟩ := runs_seq_assign r13
        obtain ⟨vs2, body2, o2, sc2, k2, _, ha2, hp2_f, hb2, r15, rfl⟩ := runs_seq_call r14
        rw [P.hp_whileStep] at hp2_f; cases hp2_f
        -- Evaluate all loaded values from `h_hdr1'`, `h_ctrl1''`, `h_uArr'`, `h_copy'`
        have hin_dem : ((h_hdr1.union h_xs1).union h_ctrl1).In sc1.mem :=
          ((Heap.in_union hd_degc).mp ((Heap.in_union hd_de1).mp hin_de1).1).1
        have hin_de2 := (Heap.in_union hd_de2).mp hin_dem
        have hin_de1a := (Heap.in_union hd_de1a).mp hin_de2.1
        have hok_dem := (Heap.addrOk_union.mp hok_de1).1
        have hok_de2 := Heap.addrOk_union.mp hok_dem
        have hok_de1a := Heap.addrOk_union.mp hok_de2.1
        have hvα : vα = D.α := by
          have h0' := list_get_in h_hdr1' hin_de1a.1 (i := 0) (by simp)
          simp only [parBatchHdr, DE, List.getElem_cons_zero, Nat.add_zero] at h0'
          have := eval_load_reg_eq hevα; simpa [startState] using this.trans h0'
        have hvβ : vβ = D.β := by
          have h1' := list_get_in h_hdr1' hin_de1a.1 (i := 1) (by simp)
          simp only [parBatchHdr, DE, List.getElem_cons_zero, List.getElem_cons_succ] at h1'
          have := eval_load_reg_const hevβ; simpa [startState] using this.trans h1'
        have hvcb0 : vcb0 = ctrlBase := by
          have h14' := list_get_in h_hdr1' hin_de1a.1 (i := 14) (by simp)
          simp only [parBatchHdr, DE, List.getElem_cons_zero, List.getElem_cons_succ] at h14'
          have := eval_load_reg_const hevcb0; simpa [startState] using this.trans h14'
        have hvcpb : vcpb = copyBase := by
          have h15' := list_get_in h_hdr1' hin_de1a.1 (i := 15) (by simp)
          simp only [parBatchHdr, DE, List.getElem_cons_zero, List.getElem_cons_succ] at h15'
          have := eval_load_reg_const hevcpb; simpa [startState] using this.trans h15'
        have hvcps : vcps = copyStride := by
          have h16' := list_get_in h_hdr1' hin_de1a.1 (i := 16) (by simp)
          simp only [parBatchHdr, DE, List.getElem_cons_zero, List.getElem_cons_succ] at h16'
          have := eval_load_reg_const hevcps; simpa [startState] using this.trans h16'
        have hvbv : vbv = baseV := by
          have h17' := list_get_in h_hdr1' hin_de1a.1 (i := 17) (by simp)
          simp only [parBatchHdr, DE, List.getElem_cons_zero, List.getElem_cons_succ] at h17'
          have := eval_load_reg_const hevbv; simpa [startState] using this.trans h17'
        have hvvs : vvs = bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap := by
          have h18' := list_get_in h_hdr1' hin_de1a.1 (i := 18) (by simp)
          simp only [parBatchHdr, DE, List.getElem_cons_zero, List.getElem_cons_succ] at h18'
          have := eval_load_reg_const hevvs; simpa [startState] using this.trans h18'
        subst vα vβ vcb0 vcpb vcps vbv vvs
        have hvctrl : vctrl = ctrlBase + 8 * D.j := by
          have := eval_add_mul_const_reg hevctrl; simpa [startState] using this
        subst vctrl
        have hvidx : vidx = val := by
          have h6' := list_get_in h_ctrl1'' hin_de2.2 (i := 6) (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h6'
          have := eval_load_reg_const hevidx; simpa [startState] using this.trans h6'
        subst vidx
        have hve : ve = (D.uList[val]'hval_lt).1 := by
          have hu' := list_get_in h_uArr' hin_fr1_p.2.1 (i := val) (by rw [length_edgeNatList]; exact hval_lt)
          have := eval_load_reg_reg heve
          have hget : (edgeNatList D.uList)[val]'(by rw [length_edgeNatList]; exact hval_lt) = (D.uList[val]'hval_lt).1 := by
            simp [edgeNatList]
          simpa [startState, hget] using this.trans hu'
        subst ve
        have hvcb : vcb = cb := by
          have := eval_add_mul_reg_reg hevcb; simpa [startState, cb, copyBlockAddr] using this
        have hvvh : vvh = vh := by
          have := eval_add_mul_reg_reg hevvh; simpa [startState, vh, bipViewAddr] using this
        subst vcb vvh
        obtain ⟨hcp_raw, hcp_rem⟩ := CopyRawOk.of_alg1CopyMem h_copy' hin_fr1_p.2.2.1
        have hvrem : vrem = D.S.remCap := by
          have := eval_load_reg_const hevrem
          simpa [startState, hcp_rem.2.2] using this
        subst vrem
        have hvs2 : vs2 = [bh, vh, cb, (D.uList[val]'hval_lt).1, D.α, D.β] := by
          simp [evalArgs, Expr.eval, startState] at ha2; exact ha2.symm
        subst vs2
        clear hevα hevβ hevcb0 hevcpb hevcps hevbv hevvs hevctrl hevidx heve hevcb hevvh hevrem
          r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 ha2
        -- Step 2a: `footRuns_alg1WhileStep.mem_preserves` gives `h_base.In sc2.mem`!
        have hb_raw := BaseRawOk.of_bipBaseFrozen h_b_orig hin_fr1_p.1
        have hG_univ : D.G.edges = Finset.univ := by
          simp only [bipBaseFrozen, Assn.iSup_apply] at h_b_orig
          obtain ⟨uA, vA, bP, bI, cH, cP, cN, cL, h1⟩ := h_b_orig
          obtain ⟨h9, _, _, _, _, _, _, h9', _⟩ := h1
          obtain ⟨h8, _, _, _, _, _, _, h8', _⟩ := h9'
          obtain ⟨h7, _, _, _, _, _, _, h7', _⟩ := h8'
          obtain ⟨h6, _, _, _, _, _, _, h6', _⟩ := h7'
          obtain ⟨h5, _, _, _, _, _, _, h5', _⟩ := h6'
          obtain ⟨h4, _, _, _, _, _, _, h4', _⟩ := h5'
          obtain ⟨h3, _, _, _, _, _, _, h3', _⟩ := h4'
          obtain ⟨h2, _, _, _, _, _, _, h2', _⟩ := h3'
          obtain ⟨h1h, _, _, _, _, _, _, h1h', _⟩ := h2'
          exact (Assn.pure_mul_apply.mp h1h').1.graphRep.edges_univ
        obtain ⟨nE, nI, nC, nF, hnE, hnI, hnC, hnF, hv_raw⟩ :=
          ViewRawOk.of_bipView hG_univ h_view' hin_fr1_p.2.2.2.2
        have hslot_full : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j D.S
            ((h_ctrl.union h_copy).union h_forMem) (c_ctrl + c_copy + c_fm) := by
          rw [hslot_u]
          exact ⟨h_ctrl.union h_copy, h_forMem, c_ctrl + c_copy, c_fm, hds_12, rfl, rfl,
            ⟨h_ctrl, h_copy, c_ctrl, c_copy, hds_cc, rfl, rfl, h_ctrl', h_copy'⟩, h_forMem'⟩
        have hdisj_b_rw : ∀ a, copyRW cb vh D.cfg.n D.cfg.m D.cfg.Δ cap a → h_base a = none := by
          intro a ha
          rcases ha with hcb_a | hvh_a
          · have hne : ((h_ctrl.union h_copy).union h_forMem) a ≠ none :=
              (copySlotMem_dom hInv hslot_full a).mpr (Or.inr hcb_a)
            have hdb : h_base.Disjoint ((h_ctrl.union h_copy).union h_forMem) := by
              simp only [Heap.disjoint_union_left] at hd4; exact hd4.1.1.1
            exact (hdb a).resolve_right hne
          · have hne : h_view a ≠ none := (bipView_dom h_view' a).mpr hvh_a
            have hdb : h_base.Disjoint h_view := by
              simp only [Heap.disjoint_union_left] at hd5; exact hd5.1.1.1.1
            exact (hdb a).resolve_right hne
        have hdisj_vc : ∀ a, viewRW vh D.cfg.n D.cfg.m D.cfg.Δ cap a →
            ¬(cb ≤ a ∧ a < cb + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ) := by
          intro a hva hcba
          have hv_ne : h_view a ≠ none := (bipView_dom h_view' a).mpr hva
          have hs_ne : ((h_ctrl.union h_copy).union h_forMem) a ≠ none :=
            (copySlotMem_dom hInv hslot_full a).mpr (Or.inr hcba)
          have hdv : ((h_ctrl.union h_copy).union h_forMem).Disjoint h_view := (Heap.disjoint_union_left.mp hd5).2
          exact (hdv a).elim hs_ne hv_ne
        have hns_rem := hInv.ns_rem_le
        have hfoot := footRuns_alg1WhileStep (P := P) hb_raw hv_raw hcp_raw
          (D.uList[val]'hval_lt).2 (by have := hCtx.Δ_ge; omega)
          (Finset.mem_Icc.mp hCtx.α_in).2 (Finset.mem_Icc.mp hCtx.β_in).2
          (by rw [hcp_rem.2.2]; exact hrem1)
          (by rw [hcp_rem.2.2]; unfold cap parViewCap; omega)
          (by rw [hcp_rem.2.2]; unfold cap parViewCap; omega)
          (by unfold cap parViewCap; have := parBudget_pos D.cfg.m D.cfg.Δ; omega)
          (by rw [hcp_rem.2.2]; unfold cap parViewCap; omega)
          hdisj_b_rw hdisj_vc hb2
        have hbase_in2 : h_base.In sc2.mem := fun a v hav => by
          have hnotW : ¬ copyRW cb vh D.cfg.n D.cfg.m D.cfg.Δ cap a := fun hw' => by
            rw [hdisj_b_rw a hw'] at hav; cases hav
          have hmp := hfoot.mem_preserves a hnotW
          dsimp only [startState] at hmp
          rw [hmp]; exact hin_fr1_p.1 a v hav
        -- Step 2b: run `hWS.run_step` to get updated `h_copy2` (and `remAfter < remBefore`, etc.)
        -- while keeping `h_hdr1 ∪ h_ctrl1` in the frame!
        have hscr := hCtx.scr_end
        have hwb := hCtx.wb
        have hbh_w : bh < 2 ^ w := by have := hw.1 0; rw [hρ, hargs] at this; simpa [argRegs] using this
        have hhdr_w : hdr < 2 ^ w := by have := hw.1 1; rw [hρ, hargs] at this; simpa [argRegs] using this
        have hcb_w : cb < 2 ^ w := by
          have h1 : D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤
              parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by
            simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ) hCtx.j_lt
          have hpos : 0 < copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by unfold copyBlockStride; dsimp only; omega
          unfold lemma32ParScratchSize at hscr; dsimp only at hscr
          change parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ + D.j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w
          unfold parCopyBase parCtrlBase parTapeBase; omega
        have hvh_w : vh < 2 ^ w := by
          have h1 : D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) +
              bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) ≤
              parCopies D.cfg.n * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) := by
            simpa only [Nat.succ_mul] using
              Nat.mul_le_mul_right (bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ)) hCtx.j_lt
          have hpos : 0 < bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) := by
            unfold bipViewSpace; omega
          unfold lemma32ParScratchSize at hscr; dsimp only at hscr
          unfold bipMultiViewSpace at hscr
          change parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ +
            D.j * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) < 2 ^ w
          unfold parBaseV parCopyBase parCtrlBase parTapeBase; omega
        have hsq_m := m_le_sq_pin D.cfg.n D.cfg.m
        have hm_w : D.cfg.m < 2 ^ w := by unfold lemma32ParWordBound at hwb; omega
        have hΔ_w : D.cfg.Δ < 2 ^ w := lt_of_le_of_lt hCtx.Δ_le_m hm_w
        have hwords2 : WordsOk w (startState [bh, vh, cb, (D.uList[val]'hval_lt).1, D.α, D.β] sc1.mem sc1.pos) := by
          refine wordsOk_startState (fun v hv => ?_) hw1.2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hbh_w
          · exact hvh_w
          · exact hcb_w
          · exact lt_trans (D.uList[val]'hval_lt).2 hm_w
          · exact lt_of_le_of_lt (Finset.mem_Icc.mp hCtx.α_in).2 hΔ_w
          · exact lt_of_le_of_lt (Finset.mem_Icc.mp hCtx.β_in).2 hΔ_w
        let h_own2 : Heap := (h_base.union h_view).union h_copy
        let h_fr2 : Heap := h_hdr1.union h_ctrl1
        have hd_ws_parts : h_base.Disjoint h_view ∧ (h_base.union h_view).Disjoint h_copy ∧
            h_hdr1.Disjoint h_ctrl1 ∧ h_own2.Disjoint h_fr2 := by
          simp only [h_own2, h_fr2, h_fr1, Heap.disjoint_union_left, Heap.disjoint_union_right] at hd4 hd5 hd_de1 hd_de2 ⊢
          exact ⟨hd5.1.1.1.1,
            ⟨hd4.1.2.1.1.1, hd5.2.1.2.symm⟩,
            hd_de2.1,
            ⟨⟨⟨hd_de1.1.1.1.1.1.1.1.symm, hd_de1.2.1.1.1.symm⟩, hd_de1.1.1.2.1.1.1.symm⟩,
             ⟨⟨hd_de1.1.1.1.1.1.2.symm, hd_de1.2.1.2.symm⟩, hd_de1.1.1.2.1.2.symm⟩⟩⟩
        have hin_own2_fr2 : (h_own2.union h_fr2).In sc1.mem :=
          (Heap.in_union hd_ws_parts.2.2.2).mpr
            ⟨(Heap.in_union hd_ws_parts.2.1).mpr
              ⟨(Heap.in_union hd_ws_parts.1).mpr ⟨hin_fr1_p.1, hin_fr1_p.2.2.2.2⟩, hin_fr1_p.2.2.1⟩,
             (Heap.in_union hd_ws_parts.2.2.1).mpr ⟨hin_de1a.1, hin_de2.2⟩⟩
        have hok_own2 : h_own2.AddrOk w :=
          Heap.addrOk_union.mpr
            ⟨Heap.addrOk_union.mpr ⟨hok1.1, hok5.2⟩, hok_scc.2⟩
        let WSData : Alg1WhileStepData :=
          ⟨D.cfg, BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap,
           copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ, D.G, D.χ_base, D.χ, D.missL0, D.ns,
           D.U, D.S.phiL, D.S.cL, D.S.remCap, D.uList[val]'hval_lt, D.α, D.β⟩
        have he_in_U : D.uList[val]'hval_lt ∈ D.U := by
          rw [← hCtx.u_finset, List.mem_toFinset]; exact List.getElem_mem hval_lt
        have hpre2 : ((alg1WhileStepSpec stepCred).withCost fun _ _ => 0).pre WSData
            [bh, vh, cb, (D.uList[val]'hval_lt).1, D.α, D.β] h_own2
            (((stepCred * D.S.remCap : ℤ) + 0 + c_view + 0) + 0) := by
          refine ⟨h_own2, Heap.empty, _, 0, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl,
            ?_, ⟨rfl, rfl⟩⟩
          simp only [alg1WhileStepSpec, Assn.iSup_apply]
          refine ⟨bh, vh, cb, h_base.union h_view, h_copy, (stepCred * D.S.remCap : ℤ) + 0 + c_view, 0,
            hd_ws_parts.2.1, rfl, rfl, ?_, by
              rw [← zeroCredit_alg1CopyMem _ _ _ _ _ _ _ _ _ h_copy']; exact h_copy'⟩
          refine ⟨h_base, h_view, (stepCred * D.S.remCap : ℤ) + 0, c_view, hd_ws_parts.1, rfl, rfl, ?_, h_view'⟩
          refine ⟨Heap.empty, h_base, (stepCred * D.S.remCap : ℤ), 0, Heap.disjoint_empty_left _,
            (Heap.empty_union _).symm, rfl, ?_, by rw [← hcb0]; exact h_b_orig⟩
          rw [Assn.pure_mul_apply]
          exact ⟨⟨rfl, hrem1,
            by dsimp only [WSData, BipViewCfg.sequential, cap, parViewCap]; omega,
            hCtx.u_match, he_in_U, hCtx.α_in, hCtx.β_in, hCtx.αβ, hWInv⟩, rfl, rfl⟩
        obtain ⟨h_ws', _, hpost2, hd_ws2, hin_ws2, hok_ws2, hw2, _⟩ :=
          Meets.run_step hWS P.hp_whileStep hpre2 hd_ws_parts.2.2.2 hin_own2_fr2 hok_own2 hwords2 hb2
        obtain ⟨h_wsm, _, _, _, hd_wsgc, rfl, _, h_wsm', _⟩ := hpost2
        simp only [alg1WhileStepSpec, Spec.withCost, Assn.iSup_apply] at h_wsm'
        obtain ⟨bh2', vh2', cb2', χ2', ns2', phiL2', cL2', rem2', hws_3⟩ := h_wsm'
        obtain ⟨hws_2, h_copy2, _, _, hd_ws_c, rfl, _, hws_2', h_copy2'⟩ := hws_3
        obtain ⟨hws_1, h_view2, _, _, hd_ws_v, rfl, _, hws_1', h_view2'⟩ := hws_2'
        obtain ⟨hws_0, h_base2, _, _, hd_ws_b, rfl, _, hws_0', _⟩ := hws_1'
        obtain ⟨⟨hargs_ws, hrem2_lt, _, _, _, _⟩, _⟩ := Assn.pure_mul_apply.mp hws_0'
        injection hargs_ws with _ hwa1; injection hwa1 with _ hwa2; injection hwa2 with hcb2_eq _
        subst hcb2_eq
        -- Step 3: `r0 := fWhileFinish(hdr, ctrl, cb, tick, remBefore, trunc)` frames `h_base`!
        obtain ⟨vs3, body3, o3, sc3, k3, _, ha3, hp3_f, hb3, r16, rfl⟩ := runs_seq_call r15
        have hvs3 : vs3 = [hdr, ctrlBase + 8 * D.j, cb, D.tick, D.S.remCap, o2.value] := by
          simp [evalArgs, Expr.eval, startState] at ha3; exact ha3.symm
        subst vs3
        have hwords3 : WordsOk w (startState [hdr, ctrlBase + 8 * D.j, cb, D.tick, D.S.remCap, o2.value] sc2.mem sc2.pos) := by
          have hctrl_w : ctrlBase + 8 * D.j < 2 ^ w := by
            have h1 : 8 * (D.j + 1) ≤ 8 * parCopies D.cfg.n := Nat.mul_le_mul_left 8 hCtx.j_lt
            unfold lemma32ParScratchSize at hscr; dsimp only at hscr
            unfold ctrlBase parCtrlBase parTapeBase; omega
          have htick_w : D.tick < 2 ^ w := by
            have h1 := hCtx.tick_lt; unfold parMaxTick at h1
            have h2 := parBudget_le D.cfg.m D.cfg.Δ hCtx.Δ_ge
            unfold lemma32ParWordBound at hwb; omega
          have hrem_w : D.S.remCap < 2 ^ w := by
            have h1 := hInv.pc_rem_le
            have h2 := parBudget_le D.cfg.m D.cfg.Δ hCtx.Δ_ge
            unfold lemma32ParWordBound at hwb; omega
          refine wordsOk_startState (fun v hv => ?_) hw2.2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hhdr_w
          · exact hctrl_w
          · exact hcb_w
          · exact htick_w
          · exact hrem_w
          · exact (Runs.wordsOk hb2 hwords2).2
        -- Split `h_ctrl1''` (`Assn.list (ctrlBase + 8 * D.j) [0, clk, nextPos, 0, 0, 0, val, 0]`) into `(ctrl ↦ 0) * (ctrl + 1 ↦ clk) * rest`
        have hctrl_sp : Assn.list (ctrlBase + 8 * D.j) [0, D.S.clock, nextPos, 0, 0, 0, val, 0] =
            ((ctrlBase + 8 * D.j ↦ 0) * (ctrlBase + 8 * D.j + 1 ↦ D.S.clock)) *
            Assn.list (ctrlBase + 8 * D.j + 2) [nextPos, 0, 0, 0, val, 0] := by
          simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]
        rw [hctrl_sp] at h_ctrl1''
        obtain ⟨h_c01, h_c27, _, _, hd_c01, rfl, _, h_c01', _⟩ := h_ctrl1''
        obtain ⟨h_c0, h_c1, _, _, hd_c0_1, rfl, _, h_c0', h_c1'⟩ := h_c01'
        -- Assemble `h_own3 := ((h_hdr1 ∪ h_c0) ∪ h_c1) ∪ h_copy2` disjoint from `h_base`!
        let h_own3 : Heap := ((h_hdr1.union h_c0).union h_c1).union h_copy2
        have hd_copy2_base : h_copy2.Disjoint h_base := fun a => by
          by_cases hc2 : h_copy2 a = none
          · exact Or.inl hc2
          · refine Or.inr ?_
            have hc1 : h_copy a ≠ none := (alg1CopyMem_dom h_copy' a).mpr ((alg1CopyMem_dom h_copy2' a).mp hc2)
            exact (hd_ws_parts.2.1 a |> fun h' => (Heap.disjoint_union_left.mp hd_ws_parts.2.1).1 a).resolve_right hc1
        have hd_wf_parts : h_hdr1.Disjoint h_c0 ∧ (h_hdr1.union h_c0).Disjoint h_c1 ∧
            ((h_hdr1.union h_c0).union h_c1).Disjoint h_copy2 ∧ h_own3.Disjoint h_base := by
          have hd_hdr1_b : h_hdr1.Disjoint h_base := by
            have h1' : h_base.Disjoint h_fr2 := (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_ws_parts.2.2.2).1).1
            exact (Heap.disjoint_union_right.mp h1').1.symm
          have hd_c01_b : (h_c0.union h_c1).Disjoint h_base := by
            have h1' : h_base.Disjoint h_fr2 := (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_ws_parts.2.2.2).1).1
            have h2' : h_base.Disjoint ((h_c0.union h_c1).union h_c27) := (Heap.disjoint_union_right.mp h1').2
            exact (Heap.disjoint_union_right.mp h2').1.symm
          have hd_fr2_c2 : h_copy2.Disjoint h_fr2 :=
            (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hd_ws2).1).2
          simp only [h_own3, h_fr2, Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_ws_parts hd_c01 hd_c0_1 hd_hdr1_b hd_c01_b hd_fr2_c2 hd_copy2_base ⊢
          exact ⟨hd_ws_parts.2.2.1.1.1,
            ⟨hd_ws_parts.2.2.1.1.2, hd_c0_1⟩,
            ⟨⟨hd_fr2_c2.1.symm, hd_fr2_c2.2.1.1.symm⟩, hd_fr2_c2.2.1.2.symm⟩,
            ⟨⟨⟨hd_hdr1_b, hd_c01_b.1⟩, hd_c01_b.2⟩, hd_copy2_base⟩⟩
        have hin_fr2_2 : h_fr2.In sc2.mem := ((Heap.in_union hd_ws2).mp hin_ws2).2
        have hin_fr2_p := (Heap.in_union hd_ws_parts.2.2.1).mp hin_fr2_2
        have hin_c01_2 := (Heap.in_union hd_c01).mp hin_fr2_p.2 |>.1
        have hin_c0_1_2 := (Heap.in_union hd_c0_1).mp hin_c01_2
        have hin_copy2 : h_copy2.In sc2.mem :=
          ((Heap.in_union hd_ws_c).mp ((Heap.in_union hd_wsgc).mp ((Heap.in_union hd_ws2).mp hin_ws2).1).1).2
        have hin_own3_b : (h_own3.union h_base).In sc2.mem :=
          (Heap.in_union hd_wf_parts.2.2.2).mpr
            ⟨(Heap.in_union hd_wf_parts.2.2.1).mpr
              ⟨(Heap.in_union hd_wf_parts.2.1).mpr
                ⟨(Heap.in_union hd_wf_parts.1).mpr ⟨hin_fr2_p.1, hin_c0_1_2.1⟩, hin_c0_1_2.2⟩,
               hin_copy2⟩,
             hbase_in2⟩
        have hok_c01 := (Heap.addrOk_union.mp hok_de2.2).1
        have hok_c0_1 := Heap.addrOk_union.mp hok_c01
        have hok_copy2 : h_copy2.AddrOk w :=
          (Heap.addrOk_union.mp (Heap.addrOk_union.mp hok_ws2).1).2
        have hok_own3 : h_own3.AddrOk w :=
          Heap.addrOk_union.mpr
            ⟨Heap.addrOk_union.mpr
              ⟨Heap.addrOk_union.mpr ⟨hok_de1a.1, hok_c0_1.1⟩, hok_c0_1.2⟩,
             hok_copy2⟩
        let WFData : Lemma32WhileFinishData :=
          ⟨D.cfg.n, D.cfg.m, D.cfg.Δ, D.G, D.uList.length, D.mask, D.α, D.β, D.kBaseA,
           D.baseABL.length, D.tick, D.S.remCap, o2.value, phiL2', cL2', rem2', D.S.clock⟩
        have hpc_le_B : phiL2'.length + cL2'.length + rem2' ≤ parBudget D.cfg.m D.cfg.Δ := by
          rw [alg1CopyMem_unfold] at h_copy2'
          obtain ⟨r7, _, _, _, _, _, _, r7', _⟩ := h_copy2'
          obtain ⟨r6, _, _, _, _, _, _, r6', _⟩ := r7'
          obtain ⟨r5, _, _, _, _, _, _, r5', _⟩ := r6'
          obtain ⟨r4, _, _, _, _, _, _, r4', _⟩ := r5'
          obtain ⟨r3, _, _, _, _, _, _, r3', _⟩ := r4'
          obtain ⟨r2, _, _, _, _, _, _, r2', _⟩ := r3'
          obtain ⟨r1', _, _, _, _, _, _, r1'', _⟩ := r2'
          obtain ⟨r0', _, _, _, _, _, _, r0'', _⟩ := r1''
          exact r0''.1.2.2.2.2.2.1
        have hpre3 : ((lemma32WhileFinishSpec w).withCost fun _ _ => 110).pre WFData
            [hdr, ctrlBase + 8 * D.j, cb, D.tick, D.S.remCap, o2.value] h_own3
            ((0 + 0 + 0 + 0) + 110) := by
          have hB_le : parBudget D.cfg.m D.cfg.Δ ≤ 34 * D.cfg.m + 1 :=
            parBudget_le D.cfg.m D.cfg.Δ hCtx.Δ_ge
          have hwb := hCtx.wb; unfold lemma32ParWordBound at hwb
          have hsq1 := m_le_sq_pin D.cfg.n D.cfg.m
          have hsq2 := ten_m_mul_le_sq_pin D.cfg.n D.cfg.m
          have hprod_le : 10 * D.cfg.Δ * (phiL2'.length + cL2'.length) ≤ 10 * D.cfg.m * (34 * D.cfg.m + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 10 hCtx.Δ_le_m) (by omega)
          have htick_lt := hCtx.tick_lt; unfold parMaxTick at htick_lt
          refine ⟨h_own3, Heap.empty, 0 + 0 + 0 + 0, 110, Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl,
            ?_, ⟨rfl, rfl⟩⟩
          simp only [lemma32WhileFinishSpec, Assn.iSup_apply]
          refine ⟨hdr, ctrlBase + 8 * D.j, cb, (h_hdr1.union h_c0).union h_c1, h_copy2, 0 + 0 + 0, 0,
            hd_wf_parts.2.2.1, rfl, rfl, ?_, by
              rw [← zeroCredit_alg1CopyMem _ _ _ _ _ _ _ _ _ h_copy2']; exact h_copy2'⟩
          refine ⟨h_hdr1.union h_c0, h_c1, 0 + 0, 0, hd_wf_parts.2.1, rfl, rfl, ?_,
            by rw [← zeroCredit_pointsTo _ _ _ _ h_c1']; exact h_c1'⟩
          refine ⟨h_hdr1, h_c0, 0, 0, hd_wf_parts.1, rfl, rfl, ?_,
            by rw [← zeroCredit_pointsTo _ _ _ _ h_c0']; exact h_c0'⟩
          rw [Assn.pure_mul_apply]
          refine ⟨⟨rfl, hrem2_lt,
            by dsimp only [WFData]; omega,
            by dsimp only [WFData]; have := hCtx.Δ_le_m; omega,
            by dsimp only [WFData]; omega,
            by dsimp only [WFData]; omega,
            by omega⟩,
            by rw [← zeroCredit_list _ _ _ _ h_hdr1']; exact h_hdr1'⟩
        obtain ⟨body3', hp3', htri3⟩ := hWF
        rw [hp3_f] at hp3'; cases hp3'
        have hbase_in3 : h_base.In sc3.mem :=
          Tri.preserves_disjoint_heap
            (st := startState [hdr, ctrlBase + 8 * D.j, cb, D.tick, D.S.remCap, o2.value] sc2.mem sc2.pos)
            (htri3 WFData [hdr, ctrlBase + 8 * D.j, cb, D.tick, D.S.remCap, o2.value])
            (by rw [Assn.pure_mul_apply]; exact ⟨rfl, hpre3⟩)
            hd_wf_parts.2.2.2 hin_own3_b hok_own3 hwords3 hb3
        obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp r16
        exact hbase_in3
    · -- `exh == 1`: returns `0` immediately, `st'.mem = sc1.mem`!
      simp only [hvc, ↓reduceIte] at hbr
      obtain ⟨_, _, rfl, rfl, rfl⟩ := runs_ret_iff.mp hbr
      exact hin_fr1_p.1
  -- Unpack `hpost` and swap `h_base'` back to `h_base` via `pin_swap_heap`!
  obtain ⟨h_main, h_gc, c_main, c_gc, hd_gc, rfl, rfl, hmain', hgc'⟩ := hpost
  simp only [lemma32StepWhileSpec, Spec.withCost, Assn.iSup_apply] at hmain'
  obtain ⟨bh', hdr', uArr', S', χ', ns', hp6⟩ := hmain'
  obtain ⟨hp5, h_view_p, cp5, c_view_p, hdp5, rfl, rfl, hp5', h_view_p'⟩ := hp6
  obtain ⟨hp4, h_slot_p, cp4, c_slot_p, hdp4, rfl, rfl, hp4', h_slot_p'⟩ := hp5'
  obtain ⟨hp3, h_uArr_p, cp3, c_uArr_p, hdp3, rfl, rfl, hp3', h_uArr_p'⟩ := hp4'
  obtain ⟨hp2, h_xs_p, cp2, c_xs_p, hdp2, rfl, rfl, hp2', h_xs_p'⟩ := hp3'
  obtain ⟨hp1, h_hdr_p, cp1, c_hdr_p, hdp1, rfl, rfl, hp1', h_hdr_p'⟩ := hp2'
  obtain ⟨hp0, h_b_p, cp0, c_bp, hdp0, rfl, rfl, hp0', h_b_p'⟩ := hp1'
  obtain ⟨⟨hargs', ho0, hInv'⟩, hpot_p'⟩ := Assn.pure_mul_apply.mp hp0'
  rw [hargs] at hargs'
  injection hargs' with hbh_eq hargs1
  injection hargs1 with hhdr_eq hargs2
  injection hargs2 with huArr_eq _
  subst hbh_eq hhdr_eq huArr_eq
  have hp0_e : hp0 = Heap.empty := by rcases hpot_p' with ⟨rfl, _⟩; rfl
  subst hp0_e; rw [Heap.empty_union] at hdp1 hdp2 hdp3 hdp4 hdp5 hd_gc hd' hin' hok'
  have hcbp0 : c_bp = 0 := zeroCredit_bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 h_b_p c_bp h_b_p'
  set h_rest' := (((h_hdr_p.union h_xs_p).union h_uArr_p).union h_slot_p).union h_view_p
  have hd_b'_r' : h_b_p.Disjoint h_rest' := by
    simp only [h_rest', Heap.disjoint_union_left, Heap.disjoint_union_right] at hdp1 hdp2 hdp3 hdp4 hdp5 ⊢
    exact ⟨⟨⟨⟨hdp1, hdp2.1⟩, hdp3.1.1⟩, hdp4.1.1.1⟩, hdp5.1.1.1.1⟩
  have h_eq' : ((((h_b_p.union h_hdr_p).union h_xs_p).union h_uArr_p).union h_slot_p).union h_view_p =
      h_b_p.union h_rest' := by simp only [h_rest', Heap.union_assoc]
  have hdom : ∀ a, h_rest' a ≠ none → h_rest a ≠ none := fun a ha => by
    simp only [h_rest, h_rest', union_ne_none_iff, list_dom h_hdr_p', list_dom h_xs_p',
      list_dom h_uArr_p', copySlotMem_dom hInv' h_slot_p', bipView_dom h_view_p',
      list_dom h_hdr', list_dom h_xs', list_dom h_uArr', copySlotMem_dom hInv h_slot',
      bipView_dom h_view'] at ha ⊢
    exact ha
  rw [h_eq] at hd hin hok
  rw [h_eq'] at hd_gc hd' hin' hok'
  obtain ⟨hd_new, hd_new_hf, hin_new, hok_new⟩ :=
    pin_swap_heap hd_br hd hok hd_b'_r' hd_gc hd' hin' hok' hbase_in' hdom
  refine ⟨o, st', k, h_base.union h_rest',
    cp0 + c_bp + c_hdr_p + c_xs_p + c_uArr_p + c_slot_p + c_view_p + c_gc,
    hrun, ?_, hd_new_hf, hin_new, hok_new, hcost⟩
  have hd_1' : h_base.Disjoint h_hdr_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_right] at hd_new; exact hd_new.1.1.1.1
  have hd_2' : (h_base.union h_hdr_p).Disjoint h_xs_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_new hdp2 ⊢
    exact ⟨hd_new.1.1.1.2, hdp2.2⟩
  have hd_3' : ((h_base.union h_hdr_p).union h_xs_p).Disjoint h_uArr_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_new hdp3 ⊢
    exact ⟨⟨hd_new.1.1.2, hdp3.1.2⟩, hdp3.2⟩
  have hd_4' : (((h_base.union h_hdr_p).union h_xs_p).union h_uArr_p).Disjoint h_slot_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_new hdp4 ⊢
    exact ⟨⟨⟨hd_new.1.2, hdp4.1.1.2⟩, hdp4.1.2⟩, hdp4.2⟩
  have hd_5' : ((((h_base.union h_hdr_p).union h_xs_p).union h_uArr_p).union h_slot_p).Disjoint h_view_p := by
    dsimp only [h_rest'] at hd_new
    simp only [Heap.disjoint_union_left, Heap.disjoint_union_right] at hd_new hdp5 ⊢
    exact ⟨⟨⟨⟨hd_new.2, hdp5.1.1.1.2⟩, hdp5.1.1.2⟩, hdp5.1.2⟩, hdp5.2⟩
  refine ⟨h_base.union h_rest', Heap.empty,
    cp0 + c_bp + c_hdr_p + c_xs_p + c_uArr_p + c_slot_p + c_view_p, c_gc,
    Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, ?_, hgc'⟩
  simp only [lemma32StepWhilePinSpec, Spec.withCost, Assn.iSup_apply]
  refine ⟨bh, hdr, uArr, S', χ', ns', ?_⟩
  rw [show h_base.union h_rest' =
      ((((h_base.union h_hdr_p).union h_xs_p).union h_uArr_p).union h_slot_p).union h_view_p by
    simp only [h_rest', Heap.union_assoc]]
  refine ⟨_, h_view_p, _, c_view_p, hd_5', rfl, rfl, ?_, h_view_p'⟩
  refine ⟨_, h_slot_p, _, c_slot_p, hd_4', rfl, rfl, ?_, h_slot_p'⟩
  refine ⟨_, h_uArr_p, _, c_uArr_p, hd_3', rfl, rfl, ?_, h_uArr_p'⟩
  refine ⟨_, h_xs_p, _, c_xs_p, hd_2', rfl, rfl, ?_, h_xs_p'⟩
  refine ⟨h_base, h_hdr_p, cp0 + c_bp, c_hdr_p, hd_1', rfl, rfl, ?_, h_hdr_p'⟩
  refine ⟨Heap.empty, h_base, cp0, c_bp, Heap.disjoint_empty_left _, (Heap.empty_union _).symm, rfl,
    ?_, rfl, by rw [hcbp0, ← hcb0]; exact h_b_orig⟩
  rw [Assn.pure_mul_apply]; exact ⟨⟨hargs, ho0, hInv'⟩, hpot_p'⟩

/-- Pinned specification of `lemma32AdvanceCopy`: identical to `lemma32AdvanceCopySpec` except
`bipBaseFrozen` is pinned to the exact concrete heap `h_base`. -/
def lemma32AdvanceCopyPinSpec (w stepCred KSetup KStep : ℕ) (h_base : Heap) :
    Spec Lemma32CopyStepData where
  pre D args := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ),
    ⌜args = [bh, hdr, uArr, D.j, D.tick] ∧
      Lemma32BatchCtxValid w D hdr ∧
      CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick D.S D.χ D.ns⌝ *
    $ (copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j D.S) *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j D.S *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base D.χ D.missL0 D.ns
  post D args ret := ⨆ (bh : ℕ) (hdr : ℕ) (uArr : ℕ)
      (S' : CopySlotState D.G D.cfg.Δ D.α D.β) (χ' : Fin D.cfg.m → Option ℕ) (ns' : ℕ),
    ⌜args = [bh, hdr, uArr, D.j, D.tick] ∧ (ret = 0 ∨ ret = 1) ∧
      (ret = 0 → CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) S' χ' ns') ∧
      (ret = 1 → CopySlotInv D.G D.U D.χ_base D.baseABL D.j D.tick S' χ' ns' ∧
        S'.phase = .forPhase ∧ S'.clock = D.tick ∧
        ∃ L', S'.forLive = some L' ∧ L'.fSt.Φ' = ∅ ∧
          ForViewLiveInv D.G D.cfg.Δ D.α D.β S'.phiL.toFinset χ' L' ∧
          WhileInv D.G D.cfg.Δ D.U D.χ_base D.α D.β ⟨χ', S'.phiL.toFinset, S'.cL.toFinset, D.α, D.β⟩ ∧
          ¬ whileCond D.U D.cfg.Δ ⟨χ', S'.phiL.toFinset, S'.cL.toFinset, D.α, D.β⟩ ∧
          ns' + 4 * L'.M.K ≤ parViewCap D.cfg.m D.cfg.Δ)⌝ *
    $ (if ret = 1 then 0 else copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S') *
    pinAssn (bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0) h_base *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.list uArr (edgeNatList D.uList) *
    copySlotMem (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.j S' *
    bipView (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
      (BipViewCfg.sequential (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) D.j)
        D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ))
      D.G D.χ_base χ' D.missL0 ns'

theorem lemma32AdvanceCopy_pin_meets {w : ℕ} {p : Program} {h_base : Heap}
    {f fStepWhile fStepForSetup fStepFor stepCred KSetup KStep : ℕ}
    (hp : p.procs[f]? = some (lemma32AdvanceCopy fStepWhile fStepForSetup fStepFor))
    (hSW : Meets w p fStepWhile ((lemma32StepWhilePinSpec w stepCred KSetup KStep h_base).withCost fun _ _ => 0))
    (hFS : Meets w p fStepForSetup ((lemma32StepForSetupPinSpec w stepCred KSetup KStep h_base).withCost fun _ _ => 0))
    (hSF : Meets w p fStepFor ((lemma32StepForSpec w stepCred KSetup KStep).withCost fun _ _ => 0)) :
    Meets w p f ((lemma32AdvanceCopyPinSpec w stepCred KSetup KStep h_base).withCost fun _ _ => 140) := by
  sep_enter D with hCtx hInv
  sep_words
  set ctrlBase := parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyBase := parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set cb := copyBlockAddr copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j
  have hhdr_len : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.uList.length D.mask D.α D.β D.kBaseA D.baseABL.length).length = 20 := rfl
  have hctrl_len : (copySlotCtrlList D.S).length = 8 := length_copySlotCtrlList D.S
  have hctrl_w : ctrlBase + 8 * D.j + 8 ≤ 2 ^ w := by
    have hscr' := hCtx.scr_end
    have h1 : 8 * (D.j + 1) ≤ 8 * parCopies D.cfg.n := Nat.mul_le_mul_left 8 hCtx.j_lt
    unfold lemma32ParScratchSize at hscr'; dsimp only at hscr'
    unfold ctrlBase parCtrlBase parTapeBase; omega
  have hslot_unfold : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j D.S =
      Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList D.S) *
      alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G D.S.phiL D.S.cL D.S.remCap D.S.trunc *
      copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
        (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.S.forLive := rfl
  sep_apply hslot_unfold.le
  sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hctrlBase_1
  subst hctrlBase_1
  sep_step; subst hctrl
  sep_step
  rw [copySlotCtrlList_one] at hclk
  subst hclk
  sep_step
  · sep_step
    rw [copySlotCtrlList_zero] at hph
    subst hph
    sep_apply hslot_unfold.symm.le
    sep_step
    · have hph0 : D.S.phase = .whilePhase := by
        cases h : D.S.phase <;> simp [h, CopyPhase.code] at hcond_1; rfl
      sep_step from D with hInv'
      sep_run
    · sep_step
      · have hph1 : D.S.phase = .forSetupPhase := by
          cases h : D.S.phase <;> simp [h, CopyPhase.code] at hcond_2; rfl
        sep_step from D with hph' hInv'
        have hslot_u' : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.j S' =
            Assn.list (ctrlBase + 8 * D.j) (copySlotCtrlList S') *
            alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G S'.phiL S'.cL S'.remCap S'.trunc *
            copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
              (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m S'.forLive := rfl
        have hctrl_len' : (copySlotCtrlList S').length = 8 := length_copySlotCtrlList S'
        sep_apply hslot_u'.le
        sep_step
        rw [copySlotCtrlList_one] at hclk2
        subst hclk2
        sep_apply hslot_u'.symm.le
        sep_step
        · set D' : Lemma32CopyStepData := { D with S := S' }
          have hCtx' : Lemma32BatchCtxValid w D' hdr :=
            ⟨hCtx.bip, hCtx.Δ_ge, hCtx.Δ_le_m, hCtx.u_match, hCtx.u_nodup, hCtx.u_finset,
             hCtx.u_pos, hCtx.u_le_m, hCtx.α_in, hCtx.β_in, hCtx.αβ, hCtx.baseAB,
             hCtx.baseAB_le_B, hCtx.xs_len, hCtx.j_lt, hCtx.tick_ge, hCtx.tick_lt,
             hCtx.wb, hCtx.scr_end⟩
          sep_step from D' with hret01 hph'' hret0 hret1
          have hD'S : D'.S = S' := rfl
          have hD'p : copySlotPot stepCred KSetup KStep D'.cfg.n D'.cfg.m D'.cfg.Δ D'.j D'.S =
              copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S' := rfl
          have hD'p1 : copySlotPot stepCred KSetup KStep D'.cfg.n D'.cfg.m D'.cfg.Δ D'.j S'_1 =
              copySlotPot stepCred KSetup KStep D.cfg.n D.cfg.m D.cfg.Δ D.j S'_1 := rfl
          sep_run
          intro hr1
          obtain ⟨hInv1, hcl1, L', hfl', hPhi0, hFLI', hns'⟩ := hret1 hr1
          have hpi := hInv1.phase_inv
          rw [hph''] at hpi
          obtain ⟨L0, hfl0, _, _, _, _, _, _, _, hWInv0, hnot0, _, _⟩ := hpi
          exact ⟨hInv1, hph'', hcl1, L', hfl', hPhi0, hFLI', hWInv0, hnot0, hns'⟩
        · have hInv_next : CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) S' D.χ D.ns :=
            hInv'.step_tick hcond_3
          sep_run
      · sep_step
        · have hph2 : D.S.phase = .forPhase := by
            cases h : D.S.phase <;> simp [h, CopyPhase.code] at hcond_3; rfl
          sep_step from D with hret01 hph'' hret0 hret1
          sep_run
          intro hr1
          obtain ⟨hInv1, hcl1, L', hfl', hPhi0, hFLI', hns'⟩ := hret1 hr1
          have hpi := hInv1.phase_inv
          rw [hph''] at hpi
          obtain ⟨L0, hfl0, _, _, _, _, _, _, _, hWInv0, hnot0, _, _⟩ := hpi
          exact ⟨hInv1, hph'', hcl1, L', hfl', hPhi0, hFLI', hWInv0, hnot0, hns'⟩
        · have hph3 : D.S.phase = .failedPhase := by
            cases h : D.S.phase <;> simp [h, CopyPhase.code] at hcond_1 hcond_2 hcond_3; rfl
          have hpi := hInv.phase_inv
          rw [hph3] at hpi
          have h0 : D.S.clock = 0 := hpi.2
          have hge := hCtx.tick_ge
          omega
  · sep_apply hslot_unfold.symm.le
    have hInv_next : CopySlotInv D.G D.U D.χ_base D.baseABL D.j (D.tick + 1) D.S D.χ D.ns :=
      hInv.step_tick hcond
    sep_run

end Sec3

end Vizing
