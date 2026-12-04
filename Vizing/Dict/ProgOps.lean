module

public import Vizing.Dict.ProgCreate
public import Vizing.Dict.ProgBg2
import Mathlib.Tactic

/-!
# Dictionary memory layout, creation, lookup, and deletion (`ProgOps`)

Defines the complete WordRAM memory decomposition (`DictSmallState`, `DictBigState`,
`DictMemState`) of the `dictMemSize k = 700 * (k + 1)`-word dictionary buffer, together with:
1. `dictDrawA1A2`, `dictCreateBig`, `dictCreate`: `O(k)` deterministic-time initialization of the
   dictionary (flat-array mode for `k < K0`, two-level de-amortized hashing mode for `k ≥ K0`).
2. `dictFindFast`: `O(1)` lookup in `S_{h(x)} ∪ Q_tab[h_Q(x)]`.
3. `dictFindEntry`: unified entry lookup dispatching to `poolScan` (`mode = 0 ∨ fallback ≠ 0`) or
   `dictFindFast` (`mode = 1 ∧ fallback = 0`).
4. `dictLookup`, `dictDelete`: public dictionary lookup and deletion (`O(1)` worst-case when
   `mode = 1 ∧ fallback = 0`, `O(poolLen + 1)` otherwise).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### 1. Chunking helper for flat polynomial-coefficient buffers -/

/-- Split the prefix `xs.take (d * M)` into `d` contiguous `M`-limb blocks. -/
def listChunks (xs : List ℕ) (d M : ℕ) : List (List ℕ) :=
  List.ofFn fun j : Fin d => (xs.drop (j.1 * M)).take M

theorem listChunks_length (xs : List ℕ) (d M : ℕ) :
    (listChunks xs d M).length = d := by
  simp [listChunks]

theorem listChunks_mem_length {xs : List ℕ} {d M : ℕ} (h : d * M ≤ xs.length)
    {c : List ℕ} (hc : c ∈ listChunks xs d M) : c.length = M := by
  simp only [listChunks, List.mem_ofFn] at hc
  obtain ⟨j, rfl⟩ := hc
  simp only [List.length_take, List.length_drop]
  have h1 : (j.1 + 1) * M ≤ d * M := Nat.mul_le_mul_right M j.2
  rw [Nat.add_mul, one_mul] at h1
  omega

theorem coeffTable_listChunks {xs : List ℕ} {d M : ℕ} (h : d * M ≤ xs.length) :
    coeffTable (listChunks xs d M) = xs.take (d * M) := by
  induction d generalizing xs with
  | zero => simp [listChunks, coeffTable]
  | succ d ih =>
    unfold listChunks coeffTable
    rw [List.ofFn_succ, List.flatten_cons]
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ]
    have hdrop : (List.ofFn fun i : Fin d => (xs.drop ((i.1 + 1) * M)).take M) =
        listChunks (xs.drop M) d M := by
      unfold listChunks
      refine List.ofFn_inj.mpr (funext fun i => ?_)
      rw [List.drop_drop, Nat.add_mul, one_mul, Nat.add_comm]
    rw [hdrop]
    have hle : d * M ≤ (xs.drop M).length := by
      rw [List.length_drop]; rw [Nat.add_mul, one_mul] at h; omega
    have hih := ih hle
    unfold coeffTable at hih
    rw [hih, ← List.take_add, Nat.add_mul, one_mul, Nat.add_comm]

theorem listChunks_coeffTable_append {cs : List (List ℕ)} {pad : List ℕ} {M : ℕ}
    (h : ∀ c ∈ cs, c.length = M) :
    listChunks (coeffTable cs ++ pad) cs.length M = cs := by
  induction cs with
  | nil => simp [listChunks]
  | cons c rest ih =>
    have hc : c.length = M := h c (by simp)
    have hrest : ∀ x ∈ rest, x.length = M := fun x hx => h x (by simp [hx])
    unfold listChunks
    rw [List.length_cons, List.ofFn_succ]
    simp only [coeffTable, List.flatten_cons, List.append_assoc, Fin.val_zero, Nat.zero_mul,
      List.drop_zero, Fin.val_succ]
    have hhead : (c ++ (rest.flatten ++ pad)).take M = c := by
      rw [← hc, List.take_left]
    have htail : (List.ofFn fun i : Fin rest.length =>
        ((c ++ (rest.flatten ++ pad)).drop ((i.1 + 1) * M)).take M) =
        listChunks (coeffTable rest ++ pad) rest.length M := by
      unfold listChunks coeffTable
      refine List.ofFn_inj.mpr (funext fun i => ?_)
      rw [Nat.add_mul, one_mul, Nat.add_comm, ← List.drop_drop, ← hc, List.drop_left]
    rw [hhead, htail, ih hrest]

/-! ### 2. Small-`k` and large-`k` buffer decompositions -/

/-- Memory decomposition of the `dictMemSize k` buffer when `k < K0`. -/
structure DictSmallState where
  hdr : List ℕ
  pool : List ℕ
  pad : List ℕ

def DictSmallState.WF (k : ℕ) (st : DictSmallState) : Prop :=
  st.hdr.length = HDR_SIZE ∧ st.pool.length = 4 * k ∧
  st.pad.length = dictMemSize k - (HDR_SIZE + 4 * k)

def DictSmallState.toList (st : DictSmallState) : List ℕ :=
  st.hdr ++ st.pool ++ st.pad

def DictSmallState.toAssn (buf k : ℕ) (st : DictSmallState) : Assn :=
  Assn.list buf st.hdr * Assn.list (buf + HDR_SIZE) st.pool *
  Assn.list (buf + HDR_SIZE + 4 * k) st.pad

theorem DictSmallState.toList_length {k : ℕ} {st : DictSmallState} (_hk : k < K0) (hwf : st.WF k) :
    st.toList.length = dictMemSize k := by
  obtain ⟨h1, h2, h3⟩ := hwf
  have hle : HDR_SIZE + 4 * k ≤ dictMemSize k := by unfold HDR_SIZE dictMemSize; omega
  simp only [toList, List.length_append, h1, h2, h3]; omega

theorem DictSmallState.toAssn_eq_list {k : ℕ} {st : DictSmallState} (hwf : st.WF k) (buf : ℕ) :
    st.toAssn buf k = Assn.list buf st.toList := by
  obtain ⟨h1, h2, _⟩ := hwf
  simp only [toAssn, toList, Assn.list_append, List.length_append, h1, h2, add_assoc]

def DictSmallState.ofList (k : ℕ) (xs : List ℕ) : DictSmallState where
  hdr := xs.take HDR_SIZE
  pool := (xs.drop HDR_SIZE).take (4 * k)
  pad := xs.drop (HDR_SIZE + 4 * k)

theorem DictSmallState.ofList_wf {k : ℕ} {xs : List ℕ} (hxs : xs.length = dictMemSize k) :
    (DictSmallState.ofList k xs).WF k := by
  have hle : HDR_SIZE + 4 * k ≤ dictMemSize k := by unfold HDR_SIZE dictMemSize; omega
  refine ⟨by simp [ofList]; omega, by simp [ofList]; omega, by simp [ofList]; omega⟩

theorem DictSmallState.ofList_toList {k : ℕ} {xs : List ℕ} (_hxs : xs.length = dictMemSize k) :
    (DictSmallState.ofList k xs).toList = xs := by
  simp only [toList, ofList, List.append_assoc]
  rw [← List.drop_drop (i := 4 * k) (j := HDR_SIZE), List.take_append_drop, List.take_append_drop]

/-- Memory decomposition of the `dictMemSize k` buffer when `k ≥ K0` (21 contiguous regions). -/
structure DictBigState where
  hdr : List ℕ
  a1s : List ℕ
  a2s : List ℕ
  pBuf : List ℕ
  muBuf : List ℕ
  hBuf : List ℕ
  hqBuf : List ℕ
  wg1Buf : List ℕ
  wg2Buf : List ℕ
  woldg1Buf : List ℕ
  woldg2Buf : List ℕ
  scr : List ℕ
  pool : List ℕ
  poolNext : List ℕ
  marr : List ℕ
  queue : List ℕ
  qtab : List ℕ
  wBuf : List ℕ
  pow2 : List ℕ
  arena : List ℕ
  tailPad : List ℕ

def DictBigState.WF (k : ℕ) (st : DictBigState) : Prop :=
  st.hdr.length = 32 ∧ st.a1s.length = 48 ∧ st.a2s.length = 48 ∧
  st.pBuf.length = 24 ∧ st.muBuf.length = 25 ∧ st.hBuf.length = 1632 ∧
  st.hqBuf.length = 480 ∧ st.wg1Buf.length = 24 ∧ st.wg2Buf.length = 24 ∧
  st.woldg1Buf.length = 24 ∧ st.woldg2Buf.length = 24 ∧ st.scr.length = 815 ∧
  st.pool.length = 4 * k ∧ st.poolNext.length = k ∧
  st.marr.length = META_STRIDE * dictS k ∧ st.queue.length = 2 * k + 1 ∧
  st.qtab.length = dictBQ * dictS k ∧ st.wBuf.length = k ∧
  st.pow2.length = k + 1 ∧ st.arena.length = dictArenaMax k ∧
  st.tailPad.length = dictMemSize k - (offArena k + dictArenaMax k)

def DictBigState.fixedList (st : DictBigState) : List ℕ :=
  st.hdr ++ st.a1s ++ st.a2s ++ st.pBuf ++ st.muBuf ++ st.hBuf ++ st.hqBuf ++
  st.wg1Buf ++ st.wg2Buf ++ st.woldg1Buf ++ st.woldg2Buf ++ st.scr

def DictBigState.dynList (st : DictBigState) : List ℕ :=
  st.pool ++ st.poolNext ++ st.marr ++ st.queue ++ st.qtab ++ st.wBuf ++
  st.pow2 ++ st.arena ++ st.tailPad

def DictBigState.toList (st : DictBigState) : List ℕ :=
  st.fixedList ++ st.dynList

def DictBigState.fixedAssn (buf : ℕ) (st : DictBigState) : Assn :=
  Assn.list buf st.hdr * Assn.list (buf + OFF_A1) st.a1s * Assn.list (buf + OFF_A2) st.a2s *
  Assn.list (buf + OFF_P) st.pBuf * Assn.list (buf + OFF_MU) st.muBuf *
  Assn.list (buf + OFF_H) st.hBuf * Assn.list (buf + OFF_HQ) st.hqBuf *
  Assn.list (buf + OFF_WG1) st.wg1Buf * Assn.list (buf + OFF_WG2) st.wg2Buf *
  Assn.list (buf + OFF_WOLDG1) st.woldg1Buf * Assn.list (buf + OFF_WOLDG2) st.woldg2Buf *
  Assn.list (buf + OFF_SCRATCH) st.scr

def DictBigState.dynAssn (buf k : ℕ) (st : DictBigState) : Assn :=
  Assn.list (buf + OFF_FIXED) st.pool * Assn.list (buf + offPoolNext k) st.poolNext *
  Assn.list (buf + offMeta k) st.marr * Assn.list (buf + offQueue k) st.queue *
  Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offWBuf k) st.wBuf *
  Assn.list (buf + offPow2 k) st.pow2 * Assn.list (buf + offArena k) st.arena *
  Assn.list (buf + offArena k + dictArenaMax k) st.tailPad

def DictBigState.toAssn (buf k : ℕ) (st : DictBigState) : Assn :=
  st.fixedAssn buf * st.dynAssn buf k

theorem DictBigState.fixedAssn_eq_list {k : ℕ} {st : DictBigState} (hwf : st.WF k) (buf : ℕ) :
    st.fixedAssn buf = Assn.list buf st.fixedList := by
  rcases hwf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _⟩
  simp only [fixedAssn, fixedList, OFF_A1, OFF_A2, OFF_P, OFF_MU, OFF_H, OFF_HQ,
    OFF_WG1, OFF_WG2, OFF_WOLDG1, OFF_WOLDG2, OFF_SCRATCH, Assn.list_append, List.length_append,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem DictBigState.fixedList_length {k : ℕ} {st : DictBigState} (hwf : st.WF k) :
    st.fixedList.length = OFF_FIXED := by
  rcases hwf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩
  simp only [fixedList, List.length_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    OFF_FIXED]

theorem DictBigState.dynAssn_eq_list {k : ℕ} {st : DictBigState} (hwf : st.WF k) (buf : ℕ) :
    st.dynAssn buf k = Assn.list (buf + OFF_FIXED) st.dynList := by
  rcases hwf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h13, h14, h15, h16, h17, h18, h19, h20, _⟩
  simp only [dynAssn, dynList, Assn.list_append, List.length_append,
    h13, h14, h15, h16, h17, h18, h19, h20]
  have e1 : buf + OFF_FIXED + 4 * k = buf + offPoolNext k := by unfold offPoolNext; omega
  have e2 : buf + OFF_FIXED + (4 * k + k) = buf + offMeta k := by unfold offMeta; omega
  have e3 : buf + OFF_FIXED + (4 * k + k + META_STRIDE * dictS k) = buf + offQueue k := by
    unfold offQueue; omega
  have e4 : buf + OFF_FIXED + (4 * k + k + META_STRIDE * dictS k + (2 * k + 1)) = buf + offQTab k := by
    unfold offQTab; omega
  have e5 : buf + OFF_FIXED + (4 * k + k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k) =
      buf + offWBuf k := by unfold offWBuf; omega
  have e6 : buf + OFF_FIXED + (4 * k + k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k + k) =
      buf + offPow2 k := by unfold offPow2; omega
  have e7 : buf + OFF_FIXED + (4 * k + k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k + k +
      (k + 1)) = buf + offArena k := by unfold offArena; omega
  have e8 : buf + OFF_FIXED + (4 * k + k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k + k +
      (k + 1) + dictArenaMax k) = buf + offArena k + dictArenaMax k := by unfold offArena; omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

theorem DictBigState.toAssn_eq_list {k : ℕ} {st : DictBigState} (hwf : st.WF k) (buf : ℕ) :
    st.toAssn buf k = Assn.list buf st.toList := by
  rw [toAssn, toList, Assn.list_append, fixedList_length hwf, fixedAssn_eq_list hwf,
    dynAssn_eq_list hwf]

theorem DictBigState.toList_length {k : ℕ} {st : DictBigState} (hk : K0 ≤ k) (hwf : st.WF k) :
    st.toList.length = dictMemSize k := by
  have hfix := fixedList_length hwf
  rcases hwf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
  have hle := offArena_add_max_le hk
  simp only [toList, dynList, List.length_append, hfix, h13, h14, h15, h16, h17, h18, h19, h20, h21]
  unfold offArena at hle ⊢; omega

/-- Slice a flat `dictMemSize k`-word list into a `DictBigState`. -/
def DictBigState.ofList (k : ℕ) (xs : List ℕ) : DictBigState where
  hdr := xs.take 32
  a1s := (xs.drop 32).take 48
  a2s := (xs.drop 80).take 48
  pBuf := (xs.drop 128).take 24
  muBuf := (xs.drop 152).take 25
  hBuf := (xs.drop 177).take 1632
  hqBuf := (xs.drop 1809).take 480
  wg1Buf := (xs.drop 2289).take 24
  wg2Buf := (xs.drop 2313).take 24
  woldg1Buf := (xs.drop 2337).take 24
  woldg2Buf := (xs.drop 2361).take 24
  scr := (xs.drop 2385).take 815
  pool := (xs.drop OFF_FIXED).take (4 * k)
  poolNext := (xs.drop (offPoolNext k)).take k
  marr := (xs.drop (offMeta k)).take (META_STRIDE * dictS k)
  queue := (xs.drop (offQueue k)).take (2 * k + 1)
  qtab := (xs.drop (offQTab k)).take (dictBQ * dictS k)
  wBuf := (xs.drop (offWBuf k)).take k
  pow2 := (xs.drop (offPow2 k)).take (k + 1)
  arena := (xs.drop (offArena k)).take (dictArenaMax k)
  tailPad := xs.drop (offArena k + dictArenaMax k)

private lemma slice_append_len (xs : List ℕ) (a len1 len2 : ℕ) :
    (xs.drop a).take len1 ++ (xs.drop (a + len1)).take len2 = (xs.drop a).take (len1 + len2) := by
  rw [← List.drop_drop, ← List.take_add]

private lemma slice_append_end (xs : List ℕ) (a len : ℕ) :
    (xs.drop a).take len ++ xs.drop (a + len) = xs.drop a := by
  rw [← List.drop_drop, List.take_append_drop]

theorem DictBigState.ofList_wf {k : ℕ} {xs : List ℕ} (hk : K0 ≤ k)
    (hxs : xs.length = dictMemSize k) : (DictBigState.ofList k xs).WF k := by
  have hle := offArena_add_max_le hk
  have h3200 : 3200 ≤ dictMemSize k := by unfold dictMemSize K0 at *; omega
  unfold WF ofList offPoolNext offMeta offQueue offQTab offWBuf offPow2 offArena OFF_FIXED at *
  refine ⟨by simp [hxs]; omega, by simp [hxs]; omega, by simp [hxs]; omega, by simp [hxs]; omega,
    by simp [hxs]; omega, by simp [hxs]; omega, by simp [hxs]; omega, by simp [hxs]; omega,
    by simp [hxs]; omega, by simp [hxs]; omega, by simp [hxs]; omega, by simp [hxs]; omega,
    by simp [hxs]; omega, by simp [hxs]; omega, by simp [hxs]; omega, by simp [hxs]; omega,
    by simp [hxs]; omega, by simp [hxs]; omega, by simp [hxs]; omega, by simp [hxs]; omega,
    by simp [hxs]⟩

theorem DictBigState.ofList_toList {k : ℕ} {xs : List ℕ} :
    (DictBigState.ofList k xs).toList = xs := by
  have hfix : (DictBigState.ofList k xs).fixedList = xs.take OFF_FIXED := by
    simp only [fixedList, ofList, OFF_FIXED]
    have h0 : xs.take 32 = (xs.drop 0).take 32 := by simp
    rw [h0]
    repeat (rw [slice_append_len])
    simp
  have hdyn : (DictBigState.ofList k xs).dynList = xs.drop OFF_FIXED := by
    simp only [dynList, ofList]
    have s1 : offPoolNext k = OFF_FIXED + 4 * k := by unfold offPoolNext; omega
    have s2 : offMeta k = OFF_FIXED + (4 * k + k) := by unfold offMeta; omega
    have s3 : offQueue k = OFF_FIXED + (4 * k + k + META_STRIDE * dictS k) := by
      unfold offQueue; omega
    have s4 : offQTab k = OFF_FIXED + (4 * k + k + META_STRIDE * dictS k + (2 * k + 1)) := by
      unfold offQTab; omega
    have s5 : offWBuf k =
        OFF_FIXED + (4 * k + k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k) := by
      unfold offWBuf; omega
    have s6 : offPow2 k =
        OFF_FIXED + (4 * k + k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k + k) := by
      unfold offPow2; omega
    have s7 : offArena k =
        OFF_FIXED + (4 * k + k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k + k +
          (k + 1)) := by
      unfold offArena; omega
    have s8 : offArena k + dictArenaMax k =
        OFF_FIXED + (4 * k + k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k + k +
          (k + 1) + dictArenaMax k) := by
      unfold offArena; omega
    rw [s8, s7, s6, s5, s4, s3, s2, s1]
    repeat (rw [slice_append_len])
    rw [slice_append_end]
  rw [toList, hfix, hdyn, List.take_append_drop]

/-- Active polynomial coefficients for `h` (`68` blocks of length `M`). -/
def DictBigState.hCoeffs (st : DictBigState) : List (List ℕ) :=
  listChunks st.hBuf dictD (st.hdr.getD HDR_M 0)

/-- Active polynomial coefficients for `h_Q` (`20` blocks of length `M`). -/
def DictBigState.hqCoeffs (st : DictBigState) : List (List ℕ) :=
  listChunks st.hqBuf dictDQ (st.hdr.getD HDR_M 0)

/-- Active prime limbs (`M` words). -/
def DictBigState.ps (st : DictBigState) : List ℕ := st.pBuf.take (st.hdr.getD HDR_M 0)

/-- Active Barrett reciprocal limbs (`M + 1` words). -/
def DictBigState.mus (st : DictBigState) : List ℕ := st.muBuf.take (st.hdr.getD HDR_M 0 + 1)

/-- Unified memory state of a dictionary buffer (small mode for `k < K0`, big mode for `k ≥ K0`). -/
inductive DictMemState where
  | small (st : DictSmallState)
  | big (st : DictBigState)

def DictMemState.WF (k : ℕ) : DictMemState → Prop
  | .small st => k < K0 ∧ st.WF k
  | .big st => K0 ≤ k ∧ st.WF k

def DictMemState.toAssn (buf k : ℕ) : DictMemState → Assn
  | .small st => st.toAssn buf k
  | .big st => st.toAssn buf k

def DictMemState.toList : DictMemState → List ℕ
  | .small st => st.toList
  | .big st => st.toList

theorem DictMemState.toAssn_eq_list {k : ℕ} {ms : DictMemState} (hwf : ms.WF k) (buf : ℕ) :
    ms.toAssn buf k = Assn.list buf ms.toList := by
  cases ms with
  | small st => exact st.toAssn_eq_list hwf.2 buf
  | big st => exact st.toAssn_eq_list hwf.2 buf

theorem DictMemState.toList_length {k : ℕ} {ms : DictMemState} (hwf : ms.WF k) :
    ms.toList.length = dictMemSize k := by
  cases ms with
  | small st => exact st.toList_length hwf.1 hwf.2
  | big st => exact st.toList_length hwf.1 hwf.2

def DictMemState.hdr : DictMemState → List ℕ
  | .small st => st.hdr
  | .big st => st.hdr

def DictMemState.pool : DictMemState → List ℕ
  | .small st => st.pool
  | .big st => st.pool

/-! ### 3. Elementary `(log₂ k + 1)^4 = O(k)` bound for `dictCreate` -/

theorem pow4_le_two_pow {t : ℕ} (ht : 16 ≤ t) : t ^ 4 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
      have hn3 : 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 ≤ n ^ 4 := by
        have h16 : 16 * n ^ 3 ≤ n ^ 4 := by
          calc 16 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hn
            _ = n ^ 4 := by ring
        have hsq : 16 * n ^ 2 ≤ n ^ 3 := by
          calc 16 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
            _ = n ^ 3 := by ring
        have hlin : 16 * n ≤ n ^ 2 := by
          calc 16 * n ≤ n * n := Nat.mul_le_mul_right _ hn
            _ = n ^ 2 := by ring
        omega
      calc (n + 1) ^ 4 = n ^ 4 + (4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1) := by ring
        _ ≤ n ^ 4 + n ^ 4 := Nat.add_le_add_left hn3 _
        _ = 2 * n ^ 4 := by ring
    calc (n + 1) ^ 4 ≤ 2 * n ^ 4 := h1
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ']

theorem log_add_one_pow4_le (k : ℕ) : (Nat.log 2 k + 1) ^ 4 ≤ 65536 * (k + 1) := by
  by_cases hk : k = 0
  · subst hk; norm_num
  · set t := Nat.log 2 k
    have hpow : 2 ^ t ≤ k := Nat.pow_log_le_self 2 hk
    by_cases h16 : 16 ≤ t + 1
    · have hle := pow4_le_two_pow h16
      rw [pow_succ' 2 t] at hle
      have h2k : 2 * 2 ^ t ≤ 2 * k := Nat.mul_le_mul_left 2 hpow
      omega
    · have hle : (t + 1) ^ 4 ≤ 16 ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have : 16 ^ 4 = 65536 := by norm_num
      omega

/-! ### 4. `dictDrawA1A2`, `dictCreateBig`, and `dictCreate` (`O(k)` deterministic time) -/

/-- Set `HDR_CASE` (`1` iff `3 * bWord < q`) and sample `a1, a2` via `randBits` (`O(1)` time). -/
wram_def dictDrawA1A2 (rl : ℕ) (buf, bWord, bk, q) {
  if 3 * bWord < q {
    mem[buf + 10] := 1
    u := rl(buf + 32, 48, bk, 48 * bk)
    u := rl(buf + 80, 48, bk, 48 * bk)
  } else {
    mem[buf + 10] := 0
    u := rl(buf + 32, 6, bWord, 6 * bWord)
    u := rl(buf + 80, 6, bWord, 6 * bWord)
  }
  return 0
}

def dictDrawA1A2Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (bWord, bk, q, hdr, a1s, a2s) args =>
    ⨆ (buf : ℕ),
      ⌜args = [buf, bWord, bk, q] ∧ hdr.length = HDR_SIZE ∧ a1s.length = 48 ∧ a2s.length = 48 ∧
        1 ≤ bk ∧ bk < w ∧ 1 ≤ bWord ∧ bWord < w ∧
        48 * bk < 2 ^ w ∧ 6 * bWord < 2 ^ w ∧ 48 < 2 ^ w ∧ buf + OFF_FIXED ≤ 2 ^ w⌝ *
      Assn.list buf hdr * Assn.list (buf + OFF_A1) a1s * Assn.list (buf + OFF_A2) a2s
  post := fun (bWord, bk, q, hdr, _, _) args v =>
    ⨆ (buf : ℕ) (a1s' : List ℕ) (a2s' : List ℕ),
      let ic := if 3 * bWord < q then 1 else 0
      ⌜args = [buf, bWord, bk, q] ∧ v = 0 ∧ a1s'.length = 48 ∧ a2s'.length = 48 ∧
        (ic = 0 → q ≤ 3 * bWord ∧ Limbs bWord (a1s'.take 6) ∧ Limbs bWord (a2s'.take 6)) ∧
        (ic = 1 → 3 * bWord < q ∧ Limbs bk a1s' ∧ Limbs bk a2s')⌝ *
      Assn.list buf (hdr.set HDR_CASE ic) * Assn.list (buf + OFF_A1) a1s' *
      Assn.list (buf + OFF_A2) a2s'

private theorem dictDrawA1A2_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f rl Krl : ℕ}
    (hp : p.procs[f]? = some (dictDrawA1A2 rl))
    (hrl : OMeets (Oracle.priv isPriv) w p rl
      (((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((dictDrawA1A2Spec w).withCost fun _ _ => 100 * Krl + 100).toOSpec Unit) := by
  sep_enter ⟨bWord, bk, q, hdr, a1s, a2s⟩
  simp only [dictDrawA1A2Spec, OFF_A1, OFF_A2, OFF_FIXED] at *
  have hhdr_len : hdr.length = 32 := h
  have h3bw_lt : 3 * bWord < 2 ^ w := by omega
  sep_step -- if 3 * bWord < q
  · have ha1_mul : 48 * bk ≤ bk * a1s.length := by rw [h_1, mul_comm]
    have ha2_mul : 48 * bk ≤ bk * a2s.length := by rw [h_2, mul_comm]
    sep_step; sep_step -- mem[buf + 10] := 1
    sep_step; sep_step -- rl(buf + 32, 48, bk, 48 * bk)
    sep_step -- rl(buf + 80, 48, bk, 48 * bk)
    sep_run
    all_goals first
      | (rw [h_1, h_2]; clear * -; push_cast; nlinarith)
      | (simp only [eq_true hcond, ↓reduceIte]; rfl)
      | (intro h1; simp only [eq_true hcond, ↓reduceIte] at h1; omega)
  · have hnge : ¬ 3 * bWord < q := by omega
    sep_apply dict_list_split (buf + 32) (xs := a1s) (h := 6) (by omega)
    sep_apply dict_list_split (buf + 80) (xs := a2s) (h := 6) (by omega)
    sep_step; sep_step -- mem[buf + 10] := 0
    have h6_1 : (a1s.take 6).length = 6 := by simp [h_1]
    have h6_2 : (a2s.take 6).length = 6 := by simp [h_2]
    have h6m1 : 6 * bWord ≤ bWord * (a1s.take 6).length := by rw [h6_1, mul_comm]
    have h6m2 : 6 * bWord ≤ bWord * (a2s.take 6).length := by rw [h6_2, mul_comm]
    sep_step; sep_step -- rl(buf + 32, 6, bWord, 6 * bWord)
    sep_step -- rl(buf + 80, 6, bWord, 6 * bWord)
    have hxs_len : xs.length = 6 := by rw [‹xs.length = (a1s.take 6).length›, h6_1]
    have hxs1_len : xs_1.length = 6 := by rw [‹xs_1.length = (a2s.take 6).length›, h6_2]
    sep_apply dict_list_join (buf + 32) (xs := xs) (ys := a1s.drop 6) (h := 6) hxs_len
    sep_apply dict_list_join (buf + 80) (xs := xs_1) (ys := a2s.drop 6) (h := 6) hxs1_len
    sep_run
    all_goals first
      | (rw [h6_1, h6_2]; clear * -; push_cast; nlinarith)
      | (simp [hxs_len]; done)
      | (simp [hxs1_len]; done)
      | (simp only [eq_false hnge, ↓reduceIte]; rfl)
      | (intro h1; simp only [eq_false hnge, ↓reduceIte] at h1; omega)
      | (intro _; refine ⟨hcond, ?_, ?_⟩
         · rw [← hxs_len, List.take_left]; exact ‹Limbs bWord xs›
         · rw [← hxs1_len, List.take_left]; exact ‹Limbs bWord xs_1›)

theorem dictDrawA1A2_meetsPriv {w : ℕ} {p : Program} {f rl Krl : ℕ}
    (hp : p.procs[f]? = some (dictDrawA1A2 rl))
    (hrl : MeetsPriv w p rl ((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1))) :
    MeetsPriv w p f ((dictDrawA1A2Spec w).withCost fun _ _ => 100 * Krl + 100) :=
  fun isPriv => dictDrawA1A2_omeets isPriv hp (hrl isPriv)

theorem dictDrawA1A2_meetsPrivO {w : ℕ} {p : Program} {f rl : ℕ}
    (hp : p.procs[f]? = some (dictDrawA1A2 rl))
    (hrl : MeetsPrivO w p rl (randBitsSpec w) fun x _ => x.2.2.length + 1) :
    MeetsPrivO w p f (dictDrawA1A2Spec w) fun _ _ => 1 := by
  obtain ⟨Krl, hKrl⟩ := hrl
  exact MeetsPrivO.of_meetsPriv (dictDrawA1A2_meetsPriv hp hKrl)
    ⟨100 * Krl + 100, fun _ => by dsimp only; omega⟩

theorem dictDrawA1A2_meets {w : ℕ} {p : Program} {f rl Krl : ℕ}
    (hp : p.procs[f]? = some (dictDrawA1A2 rl))
    (hrl : Meets w p rl ((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1))) :
    Meets w p f ((dictDrawA1A2Spec w).withCost fun _ _ => 100 * Krl + 100) :=
  meets_iff_omeets_none.mpr <| dictDrawA1A2_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hrl)

theorem dictDrawA1A2_meetsO {w : ℕ} {p : Program} {f rl : ℕ}
    (hp : p.procs[f]? = some (dictDrawA1A2 rl))
    (hrl : MeetsO w p rl (randBitsSpec w) fun x _ => x.2.2.length + 1) :
    MeetsO w p f (dictDrawA1A2Spec w) fun _ _ => 1 := by
  obtain ⟨Krl, hKrl⟩ := hrl
  exact MeetsO.of_meets (dictDrawA1A2_meets hp hKrl) ⟨100 * Krl + 100, fun _ => by dsimp only; omega⟩

/-- Post-creation validity invariant of a freshly created `DictBigState` (`k ≥ K0`). -/
def DictBigPostCreate (w k bWord : ℕ) (st : DictBigState) : Prop :=
  st.WF k ∧
  st.hdr.getD HDR_K 0 = k ∧ st.hdr.getD HDR_BWORD 0 = bWord ∧
  st.hdr.getD HDR_MODE 0 = 1 ∧
  (st.hdr.getD HDR_FALLBACK 0 = 0 ∨ st.hdr.getD HDR_FALLBACK 0 = 1) ∧
  st.hdr.getD HDR_POOLLEN 0 = 0 ∧
  st.hdr.getD HDR_LOGK 0 = dictLogK k ∧ st.hdr.getD HDR_S 0 = dictS k ∧
  st.hdr.getD HDR_BK 0 = dictBk k ∧ st.hdr.getD HDR_Q 0 = dictQ k ∧
  st.hdr.getD HDR_ARENA 0 = 0 ∧ st.hdr.getD HDR_ARENAMAX 0 = dictArenaMax k ∧
  st.hdr.getD HDR_QHEAD 0 = 0 ∧ st.hdr.getD HDR_QTAIL 0 = 0 ∧
  st.hdr.getD HDR_WSTATE 0 = 0 ∧ st.hdr.getD HDR_MAXBKT 0 = dictMaxBucket k ∧
  (∀ j ≤ 2 * dictMaxBucket k, st.pow2.getD j 0 = nextPow2 j) ∧
  st.pool = List.replicate (4 * k) 0 ∧ st.poolNext = List.replicate k 0 ∧
  st.marr = List.replicate (META_STRIDE * dictS k) 0 ∧
  st.queue = List.replicate (2 * k + 1) 0 ∧
  st.qtab = List.replicate (dictBQ * dictS k) 0 ∧
  st.wBuf = List.replicate k 0 ∧
  st.arena = List.replicate (dictArenaMax k) 0 ∧
  (st.hdr.getD HDR_FALLBACK 0 = 0 →
    let M := st.hdr.getD HDR_M 0
    let bk := dictBk k
    let P := Nat.ofDigits (2 ^ bk) st.ps
    DictHashValid w st.hdr st.a1s st.a2s st.ps st.mus ∧
    dictQ k ≤ st.hdr.getD HDR_LOGP 0 ∧ st.hdr.getD HDR_LOGP 0 ≤ dictQ k + 2 ∧
    M = st.hdr.getD HDR_LOGP 0 / bk + 1 ∧
    2 ^ st.hdr.getD HDR_LOGP 0 ≤ P ∧ P < 2 ^ (st.hdr.getD HDR_LOGP 0 + 1) ∧ Odd P ∧
    (∀ c ∈ st.hCoeffs, c.length = M ∧ Limbs bk c ∧ Nat.ofDigits (2 ^ bk) c < P) ∧
    (∀ c ∈ st.hqCoeffs, c.length = M ∧ Limbs bk c ∧ Nat.ofDigits (2 ^ bk) c < P))

private theorem getD_set_self {xs : List ℕ} {i v : ℕ} (h : i < xs.length) :
    (xs.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self]

private theorem getD_set_ne {xs : List ℕ} {i j v : ℕ} (hne : i ≠ j) :
    (xs.set i v).getD j 0 = xs.getD j 0 := by
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_ne hne,
      ← List.getD_eq_getElem _ 0 hj]
  · rw [List.getD_eq_default _ 0 (by simp; omega), List.getD_eq_default _ 0 (by omega)]

private theorem getD_replicate_zero {n j : ℕ} : (List.replicate n 0).getD j 0 = 0 := by
  by_cases hj : j < n
  · rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_replicate]
  · rw [List.getD_eq_default _ 0 (by simp; omega)]

/-- Initialize a `k ≥ K0` dictionary inside an already-zeroed `dictMemSize k` buffer (`O(k)` time). -/
wram_def dictCreateBig (initm da12 fp spc : ℕ) (buf, k, bWord) {
  mem[buf] := k
  mem[buf + 1] := bWord
  mem[buf + 2] := 1
  s0 := 1
  t0 := k
  while 1 < t0 {
    t0 := t0 / 2
    s0 := s0 + s0
  }
  s0 := s0 + s0
  pPow2 := buf + 3200 + 5 * k + 64 * s0 + 2 * k + 1 + 20 * s0 + k
  u := initm(buf, k, pPow2)
  logk := mem[buf + 5]
  bk := mem[buf + 7]
  q := mem[buf + 8]
  u := da12(buf, bWord, bk, q)
  cands := 40 * q * (logk + 1)
  mrRounds := 320 * (logk + 1)
  logp := fp(buf + 128, buf + 152, buf + 2385, bk, q, cands, mrRounds)
  if logp == 0 {
    mem[buf + 3] := 1
    return 0
  }
  mem[buf + 30] := logp
  M := logp / bk + 1
  mem[buf + 9] := M
  trials := 80 * (logk + 1)
  okH := spc(buf + 128, buf + 177, buf + 2385, 68, M, bk, logp, trials)
  if okH == 0 {
    mem[buf + 3] := 1
    return 0
  }
  okHQ := spc(buf + 128, buf + 1809, buf + 2385, 20, M, bk, logp, trials)
  if okHQ == 0 {
    mem[buf + 3] := 1
  }
  return 0
}

def dictCreateBigSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (k, bWord) args =>
    ⨆ (buf : ℕ),
      ⌜args = [buf, k, bWord] ∧ K0 ≤ k ∧ dictMemSize k < 2 ^ w ∧
        1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧
        6 * bWord < 2 ^ w⌝ *
      Assn.list buf (List.replicate (dictMemSize k) 0)
  post := fun (k, bWord) args v =>
    ⨆ (buf : ℕ) (st : DictBigState),
      ⌜args = [buf, k, bWord] ∧ v = 0 ∧ DictBigPostCreate w k bWord st⌝ *
      st.toAssn buf k

private lemma log2_pow_loop_step {t : ℕ} (ht : 1 < t) :
    2 ^ Nat.log 2 t = 2 * 2 ^ Nat.log 2 (t / 2) := by
  have h := Nat.log_div_base 2 t
  have h1 : 1 ≤ Nat.log 2 t := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  rw [show Nat.log 2 t = Nat.log 2 (t / 2) + 1 by omega, pow_succ']

private lemma log_add_one_sq_le {k : ℕ} (hk : K0 ≤ k) : (dictLogK k + 1) ^ 2 ≤ k := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hlog12 : 12 ≤ dictLogK k := dictLogK_ge hk
  have hge12 : ∀ t ≥ 12, (t + 1) ^ 2 ≤ 2 ^ t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      calc (n + 1 + 1) ^ 2 = (n + 2) ^ 2 := rfl
        _ ≤ 2 * (n + 1) ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ']
  exact le_trans (hge12 _ hlog12) (Nat.pow_log_le_self 2 (by omega))

private def dictBigUFix (buf : ℕ) (st : DictBigState) : Assn :=
  Assn.list (buf + 2289) st.wg1Buf * Assn.list (buf + 2313) st.wg2Buf *
  Assn.list (buf + 2337) st.woldg1Buf * Assn.list (buf + 2361) st.woldg2Buf

private def dictBigUDyn1 (buf k : ℕ) (st : DictBigState) : Assn :=
  Assn.list (buf + 3200) st.pool * Assn.list (buf + offPoolNext k) st.poolNext *
  Assn.list (buf + offMeta k) st.marr * Assn.list (buf + offQueue k) st.queue *
  Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offWBuf k) st.wBuf

private def dictBigUDyn2 (buf k : ℕ) (st : DictBigState) : Assn :=
  Assn.list (buf + offArena k) st.arena *
  Assn.list (buf + offArena k + dictArenaMax k) st.tailPad

private lemma dictCreateBig_arith {w k bWord logp : ℕ}
    (hk : K0 ≤ k) (hmem : dictMemSize k < 2 ^ w)
    (_hbw1 : 1 ≤ bWord) (h2bww : 2 * bWord ≤ w) (_hw3bw : w ≤ 3 * bWord)
    (hbkbw : dictBk k ≤ bWord) (_h6bw : 6 * bWord < 2 ^ w)
    (hlp_lo : dictQ k ≤ logp) (hlp_hi : logp ≤ dictQ k + 2) :
    let bk := dictBk k
    let q := dictQ k
    let M := logp / bk + 1
    3 ≤ M ∧ M ≤ 24 ∧ 2 * bk ≤ w ∧ 2 * bk < dictLogK k + 1 ∧ dictLogK k + 1 < 3 * bk ∧
    2 ^ (dictLogK k + 1) < 2 ^ w ∧ q ≤ bk * M ∧ q + 6 ≤ bk * (2 * M) ∧ q < 24 * bk ∧
    48 * bk < 2 ^ w ∧ 3200 < 2 ^ w ∧ logp + 1 ≤ bk * M ∧ bk * M < 2 ^ w := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hlog12 : 12 ≤ dictLogK k := dictLogK_ge hk
  have hbk6 : 6 ≤ dictBk k := dictBk_ge hk
  have hq3 : dictQ k + 3 < 24 * dictBk k := dictQ_add_three_lt hk
  have hs_le : dictS k ≤ 2 * k := dictS_le hk1
  have hlog_le : dictLogK k ≤ k := Nat.log_le_self 2 k
  have h700 : 700 * (k + 1) < 2 ^ w := hmem
  have hbk_pos : 0 < dictBk k := by omega
  have hdiv_ge : 20 ≤ logp / dictBk k := by
    rw [Nat.le_div_iff_mul_le hbk_pos]
    unfold dictQ dictBk at *; omega
  have hdiv_lt : logp / dictBk k < 24 :=
    (Nat.div_lt_iff_lt_mul hbk_pos).mpr (by omega)
  have hbm_ge : logp + 1 ≤ dictBk k * (logp / dictBk k + 1) := by
    have := Nat.lt_mul_div_succ logp hbk_pos; omega
  have hbk_le_w : 2 * dictBk k ≤ w := by omega
  have h2bk_lt : 2 * dictBk k < dictLogK k + 1 := by unfold dictBk; omega
  have hlk_lt : dictLogK k + 1 < 3 * dictBk k := by unfold dictBk; omega
  have hbm_le : dictBk k * (logp / dictBk k + 1) ≤ 24 * dictBk k := by
    calc dictBk k * (logp / dictBk k + 1) ≤ dictBk k * 24 := Nat.mul_le_mul_left _ (by omega)
      _ = 24 * dictBk k := by ring
  have h48bk : 48 * dictBk k < 2 ^ w := by unfold dictBk; omega
  refine ⟨by omega, by omega, hbk_le_w, h2bk_lt, hlk_lt, ?_, by omega, ?_, by omega,
    h48bk, by unfold K0 at hk; omega, hbm_ge, by omega⟩
  · unfold dictS at hs_le; omega
  · have : 6 ≤ dictBk k * (logp / dictBk k + 1) := by
      calc 6 ≤ dictBk k * 1 := by omega
        _ ≤ dictBk k * (logp / dictBk k + 1) := Nat.mul_le_mul_left _ (by omega)
    have hmul2 : dictBk k * (2 * (logp / dictBk k + 1)) =
        dictBk k * (logp / dictBk k + 1) + dictBk k * (logp / dictBk k + 1) := by ring
    omega

private lemma dictCreateBig_hdr3_getD {k bWord : ℕ} {h0 : List ℕ} (hh0 : h0 = List.replicate 32 0) :
    let hdr1 := ((h0.set 0 k).set 1 bWord).set 2 1
    let hdr2 := ((((((hdr1.set HDR_LOGK (dictLogK k)).set HDR_S (dictS k)).set
      HDR_BK (dictBk k)).set HDR_Q (dictQ k)).set HDR_MAXBKT (dictMaxBucket k)).set
      HDR_ARENAMAX (dictArenaMax k))
    let hdr3 := hdr2.set HDR_CASE (if 3 * bWord < dictQ k then 1 else 0)
    hdr3.getD HDR_K 0 = k ∧ hdr3.getD HDR_BWORD 0 = bWord ∧ hdr3.getD HDR_MODE 0 = 1 ∧
    hdr3.getD HDR_FALLBACK 0 = 0 ∧ hdr3.getD HDR_POOLLEN 0 = 0 ∧
    hdr3.getD HDR_LOGK 0 = dictLogK k ∧ hdr3.getD HDR_S 0 = dictS k ∧
    hdr3.getD HDR_BK 0 = dictBk k ∧ hdr3.getD HDR_Q 0 = dictQ k ∧
    hdr3.getD HDR_CASE 0 = (if 3 * bWord < dictQ k then 1 else 0) ∧
    hdr3.getD HDR_ARENA 0 = 0 ∧ hdr3.getD HDR_ARENAMAX 0 = dictArenaMax k ∧
    hdr3.getD HDR_QHEAD 0 = 0 ∧ hdr3.getD HDR_QTAIL 0 = 0 ∧
    hdr3.getD HDR_WSTATE 0 = 0 ∧ hdr3.getD HDR_MAXBKT 0 = dictMaxBucket k := by
  subst hh0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [HDR_K, HDR_BWORD, HDR_MODE, HDR_FALLBACK, HDR_POOLLEN, HDR_LOGK, HDR_S,
      HDR_BK, HDR_Q, HDR_CASE, HDR_ARENA, HDR_ARENAMAX, HDR_QHEAD, HDR_QTAIL, HDR_WSTATE,
      HDR_MAXBKT]
    repeat (first | rw [getD_set_self (by simp)] | rw [getD_set_ne (by decide)])
    try rw [getD_replicate_zero]

private lemma dictCreateBig_hdr4_getD {hdr3 : List ℕ} {logp Mv : ℕ} (hlen : hdr3.length = 32) :
    let hdr4 := (hdr3.set 30 logp).set 9 Mv
    hdr4.getD HDR_M 0 = Mv ∧ hdr4.getD HDR_LOGP 0 = logp ∧
    (∀ i, i ≠ 9 → i ≠ 30 → hdr4.getD i 0 = hdr3.getD i 0) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [HDR_M]; rw [getD_set_self (by simp [hlen])]
  · dsimp only [HDR_LOGP]; rw [getD_set_ne (by decide), getD_set_self (by simp [hlen])]
  · intro i h9 h30
    rw [getD_set_ne h9.symm, getD_set_ne h30.symm]

private lemma dictCreateBig_rejoin_toAssn (buf k : ℕ) (st0 : DictBigState)
    (hdr' a1s' a2s' pBuf' muBuf' hBuf' hqBuf' scr' pow2' : List ℕ) :
    Assn.list buf hdr' * Assn.list (buf + 32) a1s' * Assn.list (buf + 80) a2s' *
      Assn.list (buf + 128) pBuf' * Assn.list (buf + 152) muBuf' *
      Assn.list (buf + 177) hBuf' * Assn.list (buf + 1809) hqBuf' *
      dictBigUFix buf st0 * Assn.list (buf + 2385) scr' *
      dictBigUDyn1 buf k st0 * Assn.list (buf + offPow2 k) pow2' *
      dictBigUDyn2 buf k st0 =
    ({ st0 with
        hdr := hdr', a1s := a1s', a2s := a2s', pBuf := pBuf', muBuf := muBuf',
        hBuf := hBuf', hqBuf := hqBuf', scr := scr', pow2 := pow2' } : DictBigState).toAssn buf k := by
  unfold DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn
    dictBigUFix dictBigUDyn1 dictBigUDyn2
    OFF_A1 OFF_A2 OFF_P OFF_MU OFF_H OFF_HQ OFF_WG1 OFF_WG2 OFF_WOLDG1 OFF_WOLDG2 OFF_SCRATCH
    OFF_FIXED
  dsimp only
  ac_rfl

private lemma dictCreateBig_rejoin_toAssn_pSplit (buf k Mv : ℕ) (st0 : DictBigState)
    (hdr' a1s' a2s' ps' muBuf' hBuf' hqBuf' scr' pow2' : List ℕ)
    (hps : (ps'.take Mv).length = Mv) :
    Assn.list buf hdr' * Assn.list (buf + 32) a1s' * Assn.list (buf + 80) a2s' *
      Assn.list (buf + 128) (ps'.take Mv) * Assn.list (buf + 128 + Mv) (ps'.drop Mv) *
      Assn.list (buf + 152) muBuf' *
      Assn.list (buf + 177) hBuf' * Assn.list (buf + 1809) hqBuf' *
      dictBigUFix buf st0 * Assn.list (buf + 2385) scr' *
      dictBigUDyn1 buf k st0 * Assn.list (buf + offPow2 k) pow2' *
      dictBigUDyn2 buf k st0 =
    ({ st0 with
        hdr := hdr', a1s := a1s', a2s := a2s', pBuf := ps', muBuf := muBuf',
        hBuf := hBuf', hqBuf := hqBuf', scr := scr', pow2 := pow2' } : DictBigState).toAssn buf k := by
  have jp : Assn.list (buf + 128) (ps'.take Mv) * Assn.list (buf + 128 + Mv) (ps'.drop Mv) =
      Assn.list (buf + 128) ps' := by
    rw [dict_list_join (buf + 128) hps, List.take_append_drop]
  have h1 : Assn.list buf hdr' * Assn.list (buf + 32) a1s' * Assn.list (buf + 80) a2s' *
      Assn.list (buf + 128) (ps'.take Mv) * Assn.list (buf + 128 + Mv) (ps'.drop Mv) *
      Assn.list (buf + 152) muBuf' *
      Assn.list (buf + 177) hBuf' * Assn.list (buf + 1809) hqBuf' *
      dictBigUFix buf st0 * Assn.list (buf + 2385) scr' *
      dictBigUDyn1 buf k st0 * Assn.list (buf + offPow2 k) pow2' *
      dictBigUDyn2 buf k st0 =
      Assn.list buf hdr' * Assn.list (buf + 32) a1s' * Assn.list (buf + 80) a2s' *
      (Assn.list (buf + 128) (ps'.take Mv) * Assn.list (buf + 128 + Mv) (ps'.drop Mv)) *
      Assn.list (buf + 152) muBuf' *
      Assn.list (buf + 177) hBuf' * Assn.list (buf + 1809) hqBuf' *
      dictBigUFix buf st0 * Assn.list (buf + 2385) scr' *
      dictBigUDyn1 buf k st0 * Assn.list (buf + offPow2 k) pow2' *
      dictBigUDyn2 buf k st0 := by ac_rfl
  rw [h1, jp]
  exact dictCreateBig_rejoin_toAssn buf k st0 hdr' a1s' a2s' ps' muBuf' hBuf' hqBuf' scr' pow2'

private def dictCreateBigPostFpFrame (buf k : ℕ) (st0 : DictBigState)
    (a1s' a2s' mus' pow2' : List ℕ) : Assn :=
  Assn.list (buf + 32) a1s' * Assn.list (buf + 80) a2s' * Assn.list (buf + 152) mus' *
  dictBigUFix buf st0 * dictBigUDyn1 buf k st0 * Assn.list (buf + offPow2 k) pow2' *
  dictBigUDyn2 buf k st0

private lemma dictCreateBig_pack_frame (buf k : ℕ) (st0 : DictBigState)
    (a1s' a2s' mus' pow2' : List ℕ) :
    Assn.list (buf + 32) a1s' * Assn.list (buf + 80) a2s' * Assn.list (buf + 152) mus' *
      dictBigUFix buf st0 * dictBigUDyn1 buf k st0 * Assn.list (buf + offPow2 k) pow2' *
      dictBigUDyn2 buf k st0 =
    dictCreateBigPostFpFrame buf k st0 a1s' a2s' mus' pow2' := rfl

private lemma dictCreateBig_rejoin_frame (buf k : ℕ) (st0 : DictBigState)
    (hdr' a1s' a2s' pBuf' muBuf' hBuf' hqBuf' scr' pow2' : List ℕ) :
    Assn.list buf hdr' * Assn.list (buf + 128) pBuf' *
      Assn.list (buf + 177) hBuf' * Assn.list (buf + 1809) hqBuf' *
      Assn.list (buf + 2385) scr' *
      dictCreateBigPostFpFrame buf k st0 a1s' a2s' muBuf' pow2' =
    ({ st0 with
        hdr := hdr', a1s := a1s', a2s := a2s', pBuf := pBuf', muBuf := muBuf',
        hBuf := hBuf', hqBuf := hqBuf', scr := scr', pow2 := pow2' } : DictBigState).toAssn buf k := by
  unfold dictCreateBigPostFpFrame
  rw [← dictCreateBig_rejoin_toAssn buf k st0 hdr' a1s' a2s' pBuf' muBuf' hBuf' hqBuf' scr' pow2']
  ac_rfl

private lemma dictCreateBig_rejoin_frame_pSplit (buf k Mv : ℕ) (st0 : DictBigState)
    (hdr' a1s' a2s' ps' muBuf' hBuf' hqBuf' scr' pow2' : List ℕ)
    (hps : (ps'.take Mv).length = Mv) :
    Assn.list buf hdr' *
      Assn.list (buf + 128) (ps'.take Mv) * Assn.list (buf + 128 + Mv) (ps'.drop Mv) *
      Assn.list (buf + 177) hBuf' * Assn.list (buf + 1809) hqBuf' *
      Assn.list (buf + 2385) scr' *
      dictCreateBigPostFpFrame buf k st0 a1s' a2s' muBuf' pow2' =
    ({ st0 with
        hdr := hdr', a1s := a1s', a2s := a2s', pBuf := ps', muBuf := muBuf',
        hBuf := hBuf', hqBuf := hqBuf', scr := scr', pow2 := pow2' } : DictBigState).toAssn buf k := by
  unfold dictCreateBigPostFpFrame
  rw [← dictCreateBig_rejoin_toAssn_pSplit buf k Mv st0 hdr' a1s' a2s' ps' muBuf' hBuf' hqBuf' scr' pow2' hps]
  ac_rfl

private lemma dictCreateBig_split_h (buf Mv : ℕ) (ps' hBuf scr1 : List ℕ)
    (hp : Mv ≤ ps'.length) (hh : 68 * Mv ≤ hBuf.length) (hs : Mv ≤ scr1.length) :
    Assn.list (buf + 128) ps' * Assn.list (buf + 177) hBuf * Assn.list (buf + 2385) scr1 =
      Assn.list (buf + 128) (ps'.take Mv) * Assn.list (buf + 128 + Mv) (ps'.drop Mv) *
      Assn.list (buf + 177) (hBuf.take (68 * Mv)) * Assn.list (buf + 177 + 68 * Mv) (hBuf.drop (68 * Mv)) *
      Assn.list (buf + 2385) (scr1.take Mv) * Assn.list (buf + 2385 + Mv) (scr1.drop Mv) := by
  rw [dict_list_split (buf + 128) (xs := ps') (h := Mv) hp,
    dict_list_split (buf + 177) (xs := hBuf) (h := 68 * Mv) hh,
    dict_list_split (buf + 2385) (xs := scr1) (h := Mv) hs]
  ac_rfl

private lemma dictCreateBig_join_h (buf Mv : ℕ) (cs_ct hDrop t1 sDrop : List ℕ)
    (hc : cs_ct.length = 68 * Mv) (ht : t1.length = Mv) :
    Assn.list (buf + 177) cs_ct * Assn.list (buf + 177 + 68 * Mv) hDrop *
      Assn.list (buf + 2385) t1 * Assn.list (buf + 2385 + Mv) sDrop =
      Assn.list (buf + 177) (cs_ct ++ hDrop) * Assn.list (buf + 2385) (t1 ++ sDrop) := by
  rw [← dict_list_join (buf + 177) hc, ← dict_list_join (buf + 2385) ht]; ac_rfl

private lemma dictCreateBig_split_hq (buf Mv : ℕ) (hqBuf scr2 : List ℕ)
    (hhq : 20 * Mv ≤ hqBuf.length) (hs : Mv ≤ scr2.length) :
    Assn.list (buf + 1809) hqBuf * Assn.list (buf + 2385) scr2 =
      Assn.list (buf + 1809) (hqBuf.take (20 * Mv)) * Assn.list (buf + 1809 + 20 * Mv) (hqBuf.drop (20 * Mv)) *
      Assn.list (buf + 2385) (scr2.take Mv) * Assn.list (buf + 2385 + Mv) (scr2.drop Mv) := by
  rw [dict_list_split (buf + 1809) (xs := hqBuf) (h := 20 * Mv) hhq,
    dict_list_split (buf + 2385) (xs := scr2) (h := Mv) hs]
  ac_rfl

private lemma dictCreateBig_join_hq (buf Mv : ℕ) (ps' cs1_ct hqDrop t2 sDrop : List ℕ)
    (hp : (ps'.take Mv).length = Mv) (hc : cs1_ct.length = 20 * Mv) (ht : t2.length = Mv) :
    Assn.list (buf + 128) (ps'.take Mv) * Assn.list (buf + 128 + Mv) (ps'.drop Mv) *
      Assn.list (buf + 1809) cs1_ct * Assn.list (buf + 1809 + 20 * Mv) hqDrop *
      Assn.list (buf + 2385) t2 * Assn.list (buf + 2385 + Mv) sDrop =
      Assn.list (buf + 128) ps' * Assn.list (buf + 1809) (cs1_ct ++ hqDrop) *
      Assn.list (buf + 2385) (t2 ++ sDrop) := by
  have jp : Assn.list (buf + 128) (ps'.take Mv) * Assn.list (buf + 128 + Mv) (ps'.drop Mv) =
      Assn.list (buf + 128) ps' := by
    rw [dict_list_join (buf + 128) hp, List.take_append_drop]
  rw [← jp, ← dict_list_join (buf + 1809) hc, ← dict_list_join (buf + 2385) ht]; ac_rfl

private lemma dictCreateBig_post_fallback {w k bWord : ℕ} {stF : DictBigState}
    {hdrBase hdr3 : List ℕ}
    (hstF_wf : stF.WF k)
    (hhdr_eq : stF.hdr = hdrBase.set 3 1)
    (hhdr_len : hdrBase.length = 32)
    (h_eq : ∀ i, i ≠ 9 → i ≠ 30 → hdrBase.getD i 0 = hdr3.getD i 0)
    (h3g : hdr3.getD HDR_K 0 = k ∧ hdr3.getD HDR_BWORD 0 = bWord ∧
      hdr3.getD HDR_MODE 0 = 1 ∧ hdr3.getD HDR_FALLBACK 0 = 0 ∧
      hdr3.getD HDR_POOLLEN 0 = 0 ∧ hdr3.getD HDR_LOGK 0 = dictLogK k ∧
      hdr3.getD HDR_S 0 = dictS k ∧ hdr3.getD HDR_BK 0 = dictBk k ∧
      hdr3.getD HDR_Q 0 = dictQ k ∧
      hdr3.getD HDR_CASE 0 = (if 3 * bWord < dictQ k then 1 else 0) ∧
      hdr3.getD HDR_ARENA 0 = 0 ∧ hdr3.getD HDR_ARENAMAX 0 = dictArenaMax k ∧
      hdr3.getD HDR_QHEAD 0 = 0 ∧ hdr3.getD HDR_QTAIL 0 = 0 ∧
      hdr3.getD HDR_WSTATE 0 = 0 ∧ hdr3.getD HDR_MAXBKT 0 = dictMaxBucket k)
    (hpow2 : ∀ j ≤ 2 * dictMaxBucket k, stF.pow2.getD j 0 = nextPow2 j)
    (hpool : stF.pool = List.replicate (4 * k) 0)
    (hpn : stF.poolNext = List.replicate k 0)
    (hmarr : stF.marr = List.replicate (META_STRIDE * dictS k) 0)
    (hqueue : stF.queue = List.replicate (2 * k + 1) 0)
    (hqtab : stF.qtab = List.replicate (dictBQ * dictS k) 0)
    (hwb : stF.wBuf = List.replicate k 0)
    (harena : stF.arena = List.replicate (dictArenaMax k) 0) :
    DictBigPostCreate w k bWord stF := by
  obtain ⟨h3_k, h3_bw, h3_mode, _, h3_pl, h3_lk, h3_s, h3_bk, h3_q, _,
    h3_ar, h3_am, h3_qh, h3_qt, h3_ws, h3_mb⟩ := h3g
  have hfb1 : stF.hdr.getD HDR_FALLBACK 0 = 1 := by
    rw [hhdr_eq, HDR_FALLBACK, getD_set_self (by omega)]
  refine ⟨hstF_wf,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_k,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_bw,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_mode,
    Or.inr hfb1,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_pl,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_lk,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_s,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_bk,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_q,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_ar,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_am,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_qh,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_qt,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_ws,
    by rw [hhdr_eq, getD_set_ne (by decide), h_eq _ (by decide) (by decide)]; exact h3_mb,
    hpow2, hpool, hpn, hmarr, hqueue, hqtab, hwb, harena,
    fun h0 => absurd h0 (by omega)⟩

private lemma dictCreateBig_post_ok {w k bWord logp Mv : ℕ} {stOk : DictBigState}
    {hdr3 ps' mus' hDrop hqDrop : List ℕ} {cs cs_1 : List (List ℕ)}
    (hstOk_wf : stOk.WF k)
    (hhdr_len : stOk.hdr.length = 32)
    (ha1_len : stOk.a1s.length = 48) (ha2_len : stOk.a2s.length = 48)
    (hp_eq : stOk.pBuf = ps') (hmu_eq : stOk.muBuf = mus')
    (hh_eq : stOk.hBuf = coeffTable cs ++ hDrop) (hhq_eq : stOk.hqBuf = coeffTable cs_1 ++ hqDrop)
    (hM_def : Mv = logp / dictBk k + 1)
    (h4_M : stOk.hdr.getD HDR_M 0 = Mv)
    (h4_lp : stOk.hdr.getD HDR_LOGP 0 = logp)
    (h4_eq3 : ∀ i, i ≠ 9 → i ≠ 30 → stOk.hdr.getD i 0 = hdr3.getD i 0)
    (h3g : hdr3.getD HDR_K 0 = k ∧ hdr3.getD HDR_BWORD 0 = bWord ∧
      hdr3.getD HDR_MODE 0 = 1 ∧ hdr3.getD HDR_FALLBACK 0 = 0 ∧
      hdr3.getD HDR_POOLLEN 0 = 0 ∧ hdr3.getD HDR_LOGK 0 = dictLogK k ∧
      hdr3.getD HDR_S 0 = dictS k ∧ hdr3.getD HDR_BK 0 = dictBk k ∧
      hdr3.getD HDR_Q 0 = dictQ k ∧
      hdr3.getD HDR_CASE 0 = (if 3 * bWord < dictQ k then 1 else 0) ∧
      hdr3.getD HDR_ARENA 0 = 0 ∧ hdr3.getD HDR_ARENAMAX 0 = dictArenaMax k ∧
      hdr3.getD HDR_QHEAD 0 = 0 ∧ hdr3.getD HDR_QTAIL 0 = 0 ∧
      hdr3.getD HDR_WSTATE 0 = 0 ∧ hdr3.getD HDR_MAXBKT 0 = dictMaxBucket k)
    (hpow2 : ∀ j ≤ 2 * dictMaxBucket k, stOk.pow2.getD j 0 = nextPow2 j)
    (hpool : stOk.pool = List.replicate (4 * k) 0)
    (hpn : stOk.poolNext = List.replicate k 0)
    (hmarr : stOk.marr = List.replicate (META_STRIDE * dictS k) 0)
    (hqueue : stOk.queue = List.replicate (2 * k + 1) 0)
    (hqtab : stOk.qtab = List.replicate (dictBQ * dictS k) 0)
    (hwb : stOk.wBuf = List.replicate k 0)
    (harena : stOk.arena = List.replicate (dictArenaMax k) 0)
    (hlp_lo : dictQ k ≤ logp) (hlp_hi : logp ≤ dictQ k + 2)
    (hM3 : 3 ≤ Mv) (hM24 : Mv ≤ 24)
    (hps_take_len : (ps'.take Mv).length = Mv) (hmus'_len : mus'.length = 25)
    (hps_lim : Limbs (dictBk k) (ps'.take Mv)) (hmus_lim : Limbs (dictBk k) (mus'.take (Mv + 1)))
    (hP_lo2 : 2 ^ logp ≤ Nat.ofDigits (2 ^ dictBk k) (ps'.take Mv))
    (hP_hi2 : Nat.ofDigits (2 ^ dictBk k) (ps'.take Mv) < 2 ^ (logp + 1))
    (hP_odd : Odd (Nat.ofDigits (2 ^ dictBk k) (ps'.take Mv)))
    (hP_pow : (2 ^ dictBk k) ^ (Mv - 1) < Nat.ofDigits (2 ^ dictBk k) (ps'.take Mv))
    (hmu_val : Nat.ofDigits (2 ^ dictBk k) (mus'.take (Mv + 1)) =
      (2 ^ dictBk k) ^ (2 * Mv) / Nat.ofDigits (2 ^ dictBk k) (ps'.take Mv))
    (hbk1 : 1 ≤ dictBk k) (h2bkw : 2 * dictBk k ≤ w)
    (hbw1 : 1 ≤ bWord) (h2bww : 2 * bWord ≤ w)
    (hbkbw : dictBk k ≤ bWord) (hw3bw : w ≤ 3 * bWord)
    (h2bk_lk : 2 * dictBk k < dictLogK k + 1) (hlk_3bk : dictLogK k + 1 < 3 * dictBk k)
    (h2lk_w : 2 ^ (dictLogK k + 1) < 2 ^ w) (hq_bM : dictQ k ≤ dictBk k * Mv)
    (hq6_2M : dictQ k + 6 ≤ dictBk k * (2 * Mv)) (hq24 : dictQ k < 24 * dictBk k)
    (h48bk : 48 * dictBk k < 2 ^ w) (h6bw : 6 * bWord < 2 ^ w) (h3200 : 3200 < 2 ^ w)
    (ha12_0 : (if 3 * bWord < dictQ k then 1 else 0) = 0 →
      dictQ k ≤ 3 * bWord ∧ Limbs bWord (stOk.a1s.take 6) ∧ Limbs bWord (stOk.a2s.take 6))
    (ha12_1 : (if 3 * bWord < dictQ k then 1 else 0) = 1 →
      3 * bWord < dictQ k ∧ Limbs (dictBk k) stOk.a1s ∧ Limbs (dictBk k) stOk.a2s)
    (hcs_len : cs.length = 68)
    (hcs_clen : ∀ c ∈ cs, c.length = (ps'.take Mv).length)
    (hcs_ok : ∀ c ∈ cs, Limbs (dictBk k) c ∧
      Nat.ofDigits (2 ^ dictBk k) c < Nat.ofDigits (2 ^ dictBk k) (ps'.take Mv))
    (hcs1_len : cs_1.length = 20)
    (hcs1_clen : ∀ c ∈ cs_1, c.length = (ps'.take Mv).length)
    (hcs1_ok : ∀ c ∈ cs_1, Limbs (dictBk k) c ∧
      Nat.ofDigits (2 ^ dictBk k) c < Nat.ofDigits (2 ^ dictBk k) (ps'.take Mv)) :
    DictBigPostCreate w k bWord stOk := by
  obtain ⟨h3_k, h3_bw, h3_mode, h3_fb, h3_pl, h3_lk, h3_s, h3_bk, h3_q, h3_ic,
    h3_ar, h3_am, h3_qh, h3_qt, h3_ws, h3_mb⟩ := h3g
  have hbw_get : stOk.hdr.getD HDR_BWORD 0 = bWord := by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_bw
  have hlk_get : stOk.hdr.getD HDR_LOGK 0 = dictLogK k := by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_lk
  have hbk_get : stOk.hdr.getD HDR_BK 0 = dictBk k := by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_bk
  have hq_get : stOk.hdr.getD HDR_Q 0 = dictQ k := by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_q
  have hic_get : stOk.hdr.getD HDR_CASE 0 = (if 3 * bWord < dictQ k then 1 else 0) := by
    rw [h4_eq3 _ (by decide) (by decide)]; exact h3_ic
  have hps_eq : stOk.ps = ps'.take Mv := by dsimp only [DictBigState.ps]; rw [hp_eq, h4_M]
  have hmus_eq : stOk.mus = mus'.take (Mv + 1) := by dsimp only [DictBigState.mus]; rw [hmu_eq, h4_M]
  have hhc_eq : stOk.hCoeffs = cs := by
    simp only [DictBigState.hCoeffs, h4_M, hh_eq, dictD]
    rw [← hcs_len]
    exact listChunks_coeffTable_append (fun c hc => by rw [hcs_clen c hc, hps_take_len])
  have hhqc_eq : stOk.hqCoeffs = cs_1 := by
    simp only [DictBigState.hqCoeffs, h4_M, hhq_eq, dictDQ]
    rw [← hcs1_len]
    exact listChunks_coeffTable_append (fun c hc => by rw [hcs1_clen c hc, hps_take_len])
  have h2q_P : 2 ^ dictQ k ≤ Nat.ofDigits (2 ^ dictBk k) (ps'.take Mv) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hlp_lo) hP_lo2
  refine ⟨hstOk_wf,
    by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_k,
    hbw_get,
    by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_mode,
    Or.inl (by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_fb),
    by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_pl,
    hlk_get,
    by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_s,
    hbk_get, hq_get,
    by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_ar,
    by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_am,
    by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_qh,
    by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_qt,
    by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_ws,
    by rw [h4_eq3 _ (by decide) (by decide)]; exact h3_mb,
    hpow2, hpool, hpn, hmarr, hqueue, hqtab, hwb, harena, ?_⟩
  intro _
  refine ⟨?_, by rw [h4_lp]; exact hlp_lo, by rw [h4_lp]; exact hlp_hi,
    by rw [h4_M, h4_lp, hM_def], by rw [hps_eq, h4_lp]; exact hP_lo2,
    by rw [hps_eq, h4_lp]; exact hP_hi2, by rw [hps_eq]; exact hP_odd, ?_, ?_⟩
  · unfold DictHashValid
    rw [hbw_get, hlk_get, hbk_get, hq_get, h4_M, hic_get, hps_eq, hmus_eq]
    refine ⟨hhdr_len, ha1_len, ha2_len, hps_take_len,
      by simp [hmus'_len]; omega, hM3, hM24, hps_lim, hmus_lim,
      hbk1, h2bkw, hbw1, h2bww, hbkbw, hw3bw, h2bk_lk, hlk_3bk, h2lk_w,
      hq_bM, hq6_2M, hq24, h48bk, h6bw, h3200, hP_pow, h2q_P, hmu_val,
      by split_ifs <;> simp, ha12_0, ha12_1⟩
  · intro c hc
    rw [hhc_eq] at hc
    obtain ⟨hl, hlt⟩ := hcs_ok c hc
    exact ⟨by rw [h4_M, ← hps_take_len]; exact hcs_clen c hc, hl, by rw [hps_eq]; exact hlt⟩
  · intro c hc
    rw [hhqc_eq] at hc
    obtain ⟨hl, hlt⟩ := hcs1_ok c hc
    exact ⟨by rw [h4_M, ← hps_take_len]; exact hcs1_clen c hc, hl, by rw [hps_eq]; exact hlt⟩

private lemma dictCreateBig_cost_bounds {k : ℕ} (hk : K0 ≤ k) :
    (dictPrimeCands k + 1) * ((dictMRRounds k + 1) * (dictBk k + 1)) ≤ 8500000000 * (k + 1) ∧
    ∀ M ≤ 24,
      (68 + 1) * ((dictCoeffTrials k + 1) * (M + 1)) +
      (20 + 1) * ((dictCoeffTrials k + 1) * (M + 1)) ≤ 200000 * (k + 1) := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hlog12 : 12 ≤ dictLogK k := dictLogK_ge hk
  have hlog_le : dictLogK k ≤ k := Nat.log_le_self 2 k
  have hlog_pow4 : (dictLogK k + 1) ^ 4 ≤ 65536 * (k + 1) := log_add_one_pow4_le k
  refine ⟨?_, ?_⟩
  · set L := dictLogK k + 1
    have hL1 : 1 ≤ L := by omega
    have hc : dictPrimeCands k + 1 ≤ 401 * L ^ 2 := by
      unfold dictPrimeCands dictQ; dsimp only [L]
      have : 1 ≤ (dictLogK k + 1) ^ 2 := one_le_pow₀ (by omega); nlinarith
    have hm : dictMRRounds k + 1 ≤ 321 * L := by unfold dictMRRounds; omega
    have hb : dictBk k + 1 ≤ L := by unfold dictBk; omega
    calc (dictPrimeCands k + 1) * ((dictMRRounds k + 1) * (dictBk k + 1))
        ≤ (401 * L ^ 2) * ((321 * L) * L) := Nat.mul_le_mul hc (Nat.mul_le_mul hm hb)
      _ = 128721 * L ^ 4 := by ring
      _ ≤ 128721 * (65536 * (k + 1)) := Nat.mul_le_mul_left _ hlog_pow4
      _ ≤ 8500000000 * (k + 1) := by omega
  · intro M hM
    have ht : dictCoeffTrials k + 1 ≤ 81 * (k + 1) := by unfold dictCoeffTrials; omega
    have hM1 : M + 1 ≤ 25 := by omega
    calc (68 + 1) * ((dictCoeffTrials k + 1) * (M + 1)) +
          (20 + 1) * ((dictCoeffTrials k + 1) * (M + 1))
        = 90 * ((dictCoeffTrials k + 1) * (M + 1)) := by ring
      _ ≤ 90 * ((81 * (k + 1)) * 25) := Nat.mul_le_mul_left 90 (Nat.mul_le_mul ht hM1)
      _ = 182250 * (k + 1) := by ring
      _ ≤ 200000 * (k + 1) := by omega

private lemma dictCreateBig_ofList_replicates {k : ℕ} (hk : K0 ≤ k) :
    let st0 := DictBigState.ofList k (List.replicate (dictMemSize k) 0)
    st0.WF k ∧
    st0.hdr = List.replicate 32 0 ∧
    st0.pool = List.replicate (4 * k) 0 ∧
    st0.poolNext = List.replicate k 0 ∧
    st0.marr = List.replicate (META_STRIDE * dictS k) 0 ∧
    st0.queue = List.replicate (2 * k + 1) 0 ∧
    st0.qtab = List.replicate (dictBQ * dictS k) 0 ∧
    st0.wBuf = List.replicate k 0 ∧
    st0.arena = List.replicate (dictArenaMax k) 0 := by
  intro st0
  have hle := offArena_add_max_le hk
  refine ⟨DictBigState.ofList_wf hk List.length_replicate, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [st0, DictBigState.ofList, List.take_replicate, Nat.min_eq_left
      (show 32 ≤ dictMemSize k by unfold dictMemSize K0 at *; omega)]
  · simp only [st0, DictBigState.ofList, List.drop_replicate, List.take_replicate, Nat.min_eq_left
      (show 4 * k ≤ dictMemSize k - OFF_FIXED by unfold dictMemSize OFF_FIXED K0 at *; omega)]
  · simp only [st0, DictBigState.ofList, List.drop_replicate, List.take_replicate, Nat.min_eq_left
      (show k ≤ dictMemSize k - offPoolNext k by unfold offArena offPoolNext at *; omega)]
  · simp only [st0, DictBigState.ofList, List.drop_replicate, List.take_replicate, Nat.min_eq_left
      (show META_STRIDE * dictS k ≤ dictMemSize k - offMeta k by unfold offArena offMeta at *; omega)]
  · simp only [st0, DictBigState.ofList, List.drop_replicate, List.take_replicate, Nat.min_eq_left
      (show 2 * k + 1 ≤ dictMemSize k - offQueue k by unfold offArena offQueue at *; omega)]
  · simp only [st0, DictBigState.ofList, List.drop_replicate, List.take_replicate, Nat.min_eq_left
      (show dictBQ * dictS k ≤ dictMemSize k - offQTab k by unfold offArena offQTab at *; omega)]
  · simp only [st0, DictBigState.ofList, List.drop_replicate, List.take_replicate, Nat.min_eq_left
      (show k ≤ dictMemSize k - offWBuf k by unfold offArena offWBuf at *; omega)]
  · simp only [st0, DictBigState.ofList, List.drop_replicate, List.take_replicate, Nat.min_eq_left
      (show dictArenaMax k ≤ dictMemSize k - offArena k by omega)]

private def dictCreateBigPreLoopFrame (buf k : ℕ) (st0 : DictBigState) : Assn :=
  Assn.list (buf + 32) st0.a1s * Assn.list (buf + 80) st0.a2s *
  Assn.list (buf + 128) st0.pBuf * Assn.list (buf + 152) st0.muBuf *
  Assn.list (buf + 177) st0.hBuf * Assn.list (buf + 1809) st0.hqBuf *
  dictBigUFix buf st0 * Assn.list (buf + 2385) st0.scr *
  dictBigUDyn1 buf k st0 * Assn.list (buf + offPow2 k) st0.pow2 *
  dictBigUDyn2 buf k st0

private lemma dictCreateBig_init_split (buf k : ℕ) (st0 : DictBigState)
    (hst0_def : st0 = DictBigState.ofList k (List.replicate (dictMemSize k) 0))
    (hwf0 : st0.WF k) :
    Assn.list buf (List.replicate (dictMemSize k) 0) =
    Assn.list buf st0.hdr * dictCreateBigPreLoopFrame buf k st0 := by
  have heq : Assn.list buf (List.replicate (dictMemSize k) 0) = st0.toAssn buf k := by
    rw [st0.toAssn_eq_list hwf0 buf, hst0_def, DictBigState.ofList_toList]
  rw [heq]
  unfold DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn
    dictCreateBigPreLoopFrame dictBigUFix dictBigUDyn1 dictBigUDyn2
    OFF_A1 OFF_A2 OFF_P OFF_MU OFF_H OFF_HQ OFF_WG1 OFF_WG2 OFF_WOLDG1 OFF_WOLDG2 OFF_SCRATCH
    OFF_FIXED
  ac_rfl

private lemma dictCreateBig_unpack_preLoop (buf k : ℕ) (st0 : DictBigState) :
    dictCreateBigPreLoopFrame buf k st0 =
    Assn.list (buf + 32) st0.a1s * Assn.list (buf + 80) st0.a2s *
    Assn.list (buf + 128) st0.pBuf * Assn.list (buf + 152) st0.muBuf *
    Assn.list (buf + 177) st0.hBuf * Assn.list (buf + 1809) st0.hqBuf *
    dictBigUFix buf st0 * Assn.list (buf + 2385) st0.scr *
    dictBigUDyn1 buf k st0 * Assn.list (buf + offPow2 k) st0.pow2 *
    dictBigUDyn2 buf k st0 := rfl

private def dictCreateBigAfterPrime (spc : ℕ) : Stmt :=
  .seq (.store (.bin .add (.reg 0) (.const 30)) (.reg 12))
    (.seq (.assign 13 (.bin .add (.bin .div (.reg 12) (.reg 8)) (.const 1)))
      (.seq (.store (.bin .add (.reg 0) (.const 9)) (.reg 13))
        (.seq (.assign 14 (.bin .mul (.const 80) (.bin .add (.reg 7) (.const 1))))
          (.seq (.call 15 spc [.bin .add (.reg 0) (.const 128), .bin .add (.reg 0) (.const 177),
              .bin .add (.reg 0) (.const 2385), .const 68, .reg 13, .reg 8, .reg 12, .reg 14])
            (.seq (.cond (.bin .eq (.reg 15) (.const 0))
                (.seq (.store (.bin .add (.reg 0) (.const 3)) (.const 1)) (.ret (.const 0)))
                .nop)
              (.seq (.call 16 spc [.bin .add (.reg 0) (.const 128), .bin .add (.reg 0) (.const 1809),
                  .bin .add (.reg 0) (.const 2385), .const 20, .reg 13, .reg 8, .reg 12, .reg 14])
                (.seq (.cond (.bin .eq (.reg 16) (.const 0))
                    (.store (.bin .add (.reg 0) (.const 3)) (.const 1))
                    .nop)
                  (.ret (.const 0)))))))))

private def dictCreateBigAfterPrimeHeap (buf k : ℕ) (st0 : DictBigState)
    (hdr3_op a1s' a2s' ps' mus' scr1 pow2' : List ℕ) : Assn :=
  Assn.list buf hdr3_op * Assn.list (buf + 128) ps' *
  Assn.list (buf + 177) st0.hBuf * Assn.list (buf + 1809) st0.hqBuf *
  Assn.list (buf + 2385) scr1 *
  dictCreateBigPostFpFrame buf k st0 a1s' a2s' mus' pow2'

private lemma dictCreateBig_pack_afterPrime (buf k : ℕ) (st0 : DictBigState)
    (hdr3_op a1s' a2s' ps' mus' scr1 pow2' : List ℕ) :
    Assn.list buf hdr3_op * Assn.list (buf + 128) ps' *
      Assn.list (buf + 177) st0.hBuf * Assn.list (buf + 1809) st0.hqBuf *
      Assn.list (buf + 2385) scr1 *
      dictCreateBigPostFpFrame buf k st0 a1s' a2s' mus' pow2' =
    dictCreateBigAfterPrimeHeap buf k st0 hdr3_op a1s' a2s' ps' mus' scr1 pow2' := rfl

private theorem dictCreateBig_afterPrime_ose (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {names : List String}
    {spc Kspc buf k bWord logp : ℕ}
    {st0 : DictBigState}
    {hdr3 hdr3_op a1s' a2s' ps' mus' scr1 pow2' : List ℕ} {c_in : ℤ}
    {Q : Outcome → Regs → Unit → Assn}
    (hspc : OMeets (Oracle.priv isPriv) w p spc (((samplePolyCoeffsSpec w).withCost fun x _ =>
      Kspc * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1)))).toOSpec Unit))
    (hk : K0 ≤ k) (hmem_w : dictMemSize k < 2 ^ w)
    (hbw1 : 1 ≤ bWord) (h2bww : 2 * bWord ≤ w) (hw3bw : w ≤ 3 * bWord)
    (hbkbw : dictBk k ≤ bWord) (h6bw : 6 * bWord < 2 ^ w)
    (hbuf_max : buf + dictMemSize k ≤ 2 ^ w)
    (hwf0 : st0.WF k)
    (ha1'_len : a1s'.length = 48) (ha2'_len : a2s'.length = 48)
    (hps'_len : ps'.length = 24) (hmus'_len : mus'.length = 25)
    (hscr1_len : scr1.length = 815) (hpow2'_len : pow2'.length = k + 1)
    (hpow2'_ok : ∀ j ≤ 2 * dictMaxBucket k, pow2'.getD j 0 = nextPow2 j)
    (hst0_pool : st0.pool = List.replicate (4 * k) 0)
    (hst0_pn : st0.poolNext = List.replicate k 0)
    (hst0_marr : st0.marr = List.replicate (META_STRIDE * dictS k) 0)
    (hst0_q : st0.queue = List.replicate (2 * k + 1) 0)
    (hst0_qt : st0.qtab = List.replicate (dictBQ * dictS k) 0)
    (hst0_wb : st0.wBuf = List.replicate k 0)
    (hst0_ar : st0.arena = List.replicate (dictArenaMax k) 0)
    (ha12_0 : (if 3 * bWord < dictQ k then 1 else 0) = 0 →
      dictQ k ≤ 3 * bWord ∧ Limbs bWord (a1s'.take 6) ∧ Limbs bWord (a2s'.take 6))
    (ha12_1 : (if 3 * bWord < dictQ k then 1 else 0) = 1 →
      3 * bWord < dictQ k ∧ Limbs (dictBk k) a1s' ∧ Limbs (dictBk k) a2s')
    (hhdr3_op : hdr3_op = hdr3) (hhdr3_op_len : hdr3_op.length = 32)
    (h3g : hdr3.getD HDR_K 0 = k ∧ hdr3.getD HDR_BWORD 0 = bWord ∧
      hdr3.getD HDR_MODE 0 = 1 ∧ hdr3.getD HDR_FALLBACK 0 = 0 ∧
      hdr3.getD HDR_POOLLEN 0 = 0 ∧ hdr3.getD HDR_LOGK 0 = dictLogK k ∧
      hdr3.getD HDR_S 0 = dictS k ∧ hdr3.getD HDR_BK 0 = dictBk k ∧
      hdr3.getD HDR_Q 0 = dictQ k ∧
      hdr3.getD HDR_CASE 0 = (if 3 * bWord < dictQ k then 1 else 0) ∧
      hdr3.getD HDR_ARENA 0 = 0 ∧ hdr3.getD HDR_ARENAMAX 0 = dictArenaMax k ∧
      hdr3.getD HDR_QHEAD 0 = 0 ∧ hdr3.getD HDR_QTAIL 0 = 0 ∧
      hdr3.getD HDR_WSTATE 0 = 0 ∧ hdr3.getD HDR_MAXBKT 0 = dictMaxBucket k)
    (hlp_lo : dictQ k ≤ logp) (hlp_hi : logp ≤ dictQ k + 2)
    (hM1 : 1 ≤ logp / dictBk k + 1) (hM24 : logp / dictBk k + 1 ≤ 24)
    (hps_lim : Limbs (dictBk k) (ps'.take (logp / dictBk k + 1)))
    (hmus_lim : Limbs (dictBk k) (mus'.take (logp / dictBk k + 1 + 1)))
    (hP_lo2 : 2 ^ logp ≤ Nat.ofDigits (2 ^ dictBk k) (ps'.take (logp / dictBk k + 1)))
    (hP_hi2 : Nat.ofDigits (2 ^ dictBk k) (ps'.take (logp / dictBk k + 1)) < 2 ^ (logp + 1))
    (hP_odd : Odd (Nat.ofDigits (2 ^ dictBk k) (ps'.take (logp / dictBk k + 1))))
    (hP_pow : (2 ^ dictBk k) ^ (logp / dictBk k + 1 - 1) <
      Nat.ofDigits (2 ^ dictBk k) (ps'.take (logp / dictBk k + 1)))
    (hmu_val : Nat.ofDigits (2 ^ dictBk k) (mus'.take (logp / dictBk k + 1 + 1)) =
      (2 ^ dictBk k) ^ (2 * (logp / dictBk k + 1)) /
        Nat.ofDigits (2 ^ dictBk k) (ps'.take (logp / dictBk k + 1)))
    (hcin : (200000 * Kspc * (k + 1) + 100 : ℤ) ≤ c_in)
    (hpost : ∀ (stOut : DictBigState) (ρ : Regs) (c_out : ℤ),
      DictBigPostCreate w k bWord stOut → 0 ≤ c_out →
      Assn.credits c_out * stOut.toAssn buf k ≤ Q (Outcome.returned 0) ρ () * Assn.gc) :
    OSE (Oracle.priv isPriv) w p names
      [buf, k, bWord, dictS k, 1, buf + offPow2 k, 0, dictLogK k, dictBk k, dictQ k,
        dictPrimeCands k, dictMRRounds k, logp, 0, 0, 0, 0] () c_in
      [dictCreateBigAfterPrimeHeap buf k st0 hdr3_op a1s' a2s' ps' mus' scr1 pow2']
      (dictCreateBigAfterPrime spc) Q := by
  unfold dictCreateBigAfterPrime
  have h1w : 1 < 2 ^ w := by unfold dictMemSize K0 at *; omega
  have hbk6 : 6 ≤ dictBk k := dictBk_ge hk
  have hlog_le : dictLogK k ≤ k := Nat.log_le_self 2 k
  have hspc_sum_le := (dictCreateBig_cost_bounds hk).2
  rcases hwf0 with ⟨_, _, _, _, _, hw6, hw7, hw8, hw9, hw10, hw11, _,
    hw13, hw14, hw15, hw16, hw17, hw18, _, hw20, hw21⟩
  set Mv := logp / dictBk k + 1
  have har := dictCreateBig_arith hk hmem_w hbw1 h2bww hw3bw hbkbw h6bw hlp_lo hlp_hi
  obtain ⟨hM3, _, h2bkw, h2bk_lk, hlk_3bk, h2lk_w, hq_bM, hq6_2M, hq24, h48bk, h3200,
    hlp1_bm, hbm_w⟩ := har
  sep_apply (dictCreateBig_pack_afterPrime buf k st0 hdr3_op a1s' a2s' ps' mus' scr1 pow2').symm
  have hbuf3200 : buf + 3200 ≤ 2 ^ w := by
    have : 3200 ≤ dictMemSize k := by unfold dictMemSize; omega
    omega
  have hbuf32 : buf + 32 ≤ 2 ^ w := by omega
  have hlogp_w : logp < 2 ^ w := by omega
  have htr_w : 80 * (dictLogK k + 1) < 2 ^ w := by
    clear * - hmem_w hk hlog_le; unfold dictMemSize K0 at *; omega
  sep_step -- mem[buf + 30] := logp
  sep_step -- M := logp / bk + 1
  subst hx
  sep_step -- mem[buf + 9] := M
  sep_step -- trials := 80 * (logk + 1)
  have ht_def : x = dictCoeffTrials k := ‹_›
  obtain ⟨hdr4, hhdr4_def⟩ : ∃ y : List ℕ, y = (hdr3_op.set 30 logp).set 9 Mv := ⟨_, rfl⟩
  have hhdr4_len : hdr4.length = 32 := by rw [hhdr4_def]; simp [hhdr3_op_len]
  have h4g := dictCreateBig_hdr4_getD (logp := logp) (Mv := Mv) hhdr3_op_len
  obtain ⟨h4_M, h4_lp, h4_other⟩ := h4g
  rw [← hhdr4_def] at h4_M h4_lp h4_other ⊢
  have h4_eq3 : ∀ i, i ≠ 9 → i ≠ 30 → hdr4.getD i 0 = hdr3.getD i 0 := fun i h9 h30 => by
    rw [h4_other i h9 h30, hhdr3_op]
  sep_apply dictCreateBig_split_h buf Mv ps' st0.hBuf scr1
    (by rw [hps'_len]; omega) (by rw [hw6]; omega) (by omega)
  have hps_take_len : (ps'.take Mv).length = Mv := by simp [hps'_len]; omega
  have hhtake_len : (st0.hBuf.take (68 * Mv)).length = 68 * (ps'.take Mv).length := by
    rw [hps_take_len, List.length_take, hw6]; omega
  have hscr_take_len : (scr1.take Mv).length = (ps'.take Mv).length := by
    rw [hps_take_len, List.length_take, hscr1_len]; omega
  have hbm_take_w : dictBk k * (ps'.take Mv).length < 2 ^ w := by rw [hps_take_len]; exact hbm_w
  have hlp_take : logp + 1 ≤ dictBk k * (ps'.take Mv).length := by rw [hps_take_len]; exact hlp1_bm
  sep_step -- okH := spc(...)
  have hcs_len : cs.length = 68 := ‹cs.length = 68›
  have hcs_clen : ∀ c ∈ cs, c.length = (ps'.take Mv).length := ‹∀ c ∈ cs, c.length = (ps'.take Mv).length›
  have htmps1_len : tmps'.length = (ps'.take Mv).length := ‹tmps'.length = (ps'.take Mv).length›
  have hcs_ct_len : (coeffTable cs).length = 68 * Mv := by
    rw [coeffTable_length hcs_clen, hcs_len, hps_take_len]
  sep_apply dictCreateBig_join_h buf Mv (coeffTable cs) (st0.hBuf.drop (68 * Mv))
    tmps' (scr1.drop Mv) hcs_ct_len (by rw [htmps1_len, hps_take_len])
  set hBuf1 := coeffTable cs ++ st0.hBuf.drop (68 * Mv)
  have hhBuf1_len : hBuf1.length = 1632 := by simp [hBuf1, hcs_ct_len, hw6]; omega
  set scr2 := tmps' ++ scr1.drop Mv
  have hscr2_len : scr2.length = 815 := by simp [scr2, htmps1_len, hps_take_len, hscr1_len]; omega
  sep_step -- if okH == 0
  · set stF2 : DictBigState := ({ st0 with
      hdr := hdr4.set 3 1, a1s := a1s', a2s := a2s',
      pBuf := ps', muBuf := mus', hBuf := hBuf1, scr := scr2, pow2 := pow2' })
    have hstF2_wf : stF2.WF k :=
      ⟨by simp [stF2, hhdr4_len], ha1'_len, ha2'_len, hps'_len, hmus'_len, hhBuf1_len, hw7,
        hw8, hw9, hw10, hw11, hscr2_len, hw13, hw14, hw15, hw16, hw17, hw18, hpow2'_len,
        hw20, hw21⟩
    sep_step; sep_step -- mem[buf + 3] := 1; return 0
    sep_apply dictCreateBig_rejoin_frame_pSplit buf k Mv st0 (hdr4.set 3 1) a1s' a2s' ps' mus'
      hBuf1 st0.hqBuf scr2 pow2' hps_take_len
    sep_step -- close return 0
    have hsp1 := hspc_sum_le Mv hM24
    refine hpost stF2 _ _ (dictCreateBig_post_fallback hstF2_wf rfl hhdr4_len h4_eq3 h3g
      hpow2'_ok hst0_pool hst0_pn hst0_marr hst0_q hst0_qt hst0_wb hst0_ar) ?_
    rw [ht_def, hps_take_len]; clear * - hcin hsp1; push_cast at hcin hsp1 ⊢; nlinarith
  · have hokH1 : x_1 = 1 := (‹x_1 = 0 ∨ x_1 = 1›).resolve_left ‹x_1 ≠ 0›
    have hcs_ok := ‹x_1 = 1 → _› hokH1
    sep_step -- skip nop
    sep_apply dictCreateBig_split_hq buf Mv st0.hqBuf scr2 (by rw [hw7]; omega) (by omega)
    have hqtake_len : (st0.hqBuf.take (20 * Mv)).length = 20 * (ps'.take Mv).length := by
      rw [hps_take_len, List.length_take, hw7]; omega
    have hscr2_take_len : (scr2.take Mv).length = (ps'.take Mv).length := by
      rw [hps_take_len, List.length_take, hscr2_len]; omega
    sep_step -- okHQ := spc(...)
    have hcs1_len : cs_1.length = 20 := ‹cs_1.length = 20›
    have hcs1_clen : ∀ c ∈ cs_1, c.length = (ps'.take Mv).length := ‹∀ c ∈ cs_1, c.length = (ps'.take Mv).length›
    have htmps2_len : tmps'_1.length = (ps'.take Mv).length := ‹tmps'_1.length = (ps'.take Mv).length›
    have hcs1_ct_len : (coeffTable cs_1).length = 20 * Mv := by
      rw [coeffTable_length hcs1_clen, hcs1_len, hps_take_len]
    sep_apply dictCreateBig_join_hq buf Mv ps' (coeffTable cs_1) (st0.hqBuf.drop (20 * Mv))
      tmps'_1 (scr2.drop Mv) hps_take_len hcs1_ct_len (by rw [htmps2_len, hps_take_len])
    set hqBuf1 := coeffTable cs_1 ++ st0.hqBuf.drop (20 * Mv)
    have hhqBuf1_len : hqBuf1.length = 480 := by simp [hqBuf1, hcs1_ct_len, hw7]; omega
    set scr3 := tmps'_1 ++ scr2.drop Mv
    have hscr3_len : scr3.length = 815 := by simp [scr3, htmps2_len, hps_take_len, hscr2_len]; omega
    sep_step -- if okHQ == 0
    · set stF3 : DictBigState := ({ st0 with
        hdr := hdr4.set 3 1, a1s := a1s', a2s := a2s',
        pBuf := ps', muBuf := mus', hBuf := hBuf1, hqBuf := hqBuf1,
        scr := scr3, pow2 := pow2' })
      have hstF3_wf : stF3.WF k :=
        ⟨by simp [stF3, hhdr4_len], ha1'_len, ha2'_len, hps'_len, hmus'_len, hhBuf1_len,
          hhqBuf1_len, hw8, hw9, hw10, hw11, hscr3_len, hw13, hw14, hw15, hw16, hw17, hw18,
          hpow2'_len, hw20, hw21⟩
      sep_step -- mem[buf + 3] := 1
      sep_apply dictCreateBig_rejoin_frame buf k st0 (hdr4.set 3 1) a1s' a2s' ps' mus'
        hBuf1 hqBuf1 scr3 pow2'
      sep_step -- return 0
      have hsp1 := hspc_sum_le Mv hM24
      refine hpost stF3 _ _ (dictCreateBig_post_fallback hstF3_wf rfl hhdr4_len h4_eq3 h3g
        hpow2'_ok hst0_pool hst0_pn hst0_marr hst0_q hst0_qt hst0_wb hst0_ar) ?_
      rw [ht_def, hps_take_len]; clear * - hcin hsp1; push_cast at hcin hsp1 ⊢; nlinarith
    · have hokHQ1 : x_2 = 1 := (‹x_2 = 0 ∨ x_2 = 1›).resolve_left ‹x_2 ≠ 0›
      have hcs1_ok := ‹x_2 = 1 → _› hokHQ1
      set stOk : DictBigState := ({ st0 with
        hdr := hdr4, a1s := a1s', a2s := a2s',
        pBuf := ps', muBuf := mus', hBuf := hBuf1, hqBuf := hqBuf1,
        scr := scr3, pow2 := pow2' })
      have hstOk_wf : stOk.WF k :=
        ⟨hhdr4_len, ha1'_len, ha2'_len, hps'_len, hmus'_len, hhBuf1_len, hhqBuf1_len,
          hw8, hw9, hw10, hw11, hscr3_len, hw13, hw14, hw15, hw16, hw17, hw18, hpow2'_len,
          hw20, hw21⟩
      sep_step -- skip nop
      sep_apply dictCreateBig_rejoin_frame buf k st0 hdr4 a1s' a2s' ps' mus'
        hBuf1 hqBuf1 scr3 pow2'
      sep_step -- return 0
      have hsp1 := hspc_sum_le Mv hM24
      refine hpost stOk _ _ (dictCreateBig_post_ok hstOk_wf hhdr4_len ha1'_len ha2'_len
        rfl rfl rfl rfl rfl h4_M h4_lp h4_eq3 h3g
        hpow2'_ok hst0_pool hst0_pn hst0_marr hst0_q hst0_qt hst0_wb hst0_ar
        hlp_lo hlp_hi hM3 hM24 hps_take_len hmus'_len hps_lim hmus_lim
        hP_lo2 hP_hi2 hP_odd hP_pow hmu_val
        (by omega) h2bkw hbw1 h2bww hbkbw hw3bw h2bk_lk hlk_3bk h2lk_w
        hq_bM hq6_2M hq24 h48bk h6bw h3200 ha12_0 ha12_1
        hcs_len hcs_clen hcs_ok hcs1_len hcs1_clen hcs1_ok) ?_
      rw [ht_def, hps_take_len]; clear * - hcin hsp1; push_cast at hcin hsp1 ⊢; nlinarith

set_option maxHeartbeats 400000 in
private theorem dictCreateBig_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f initm da12 fp spc Kim Kda Kfp Kspc : ℕ}
    (hp : p.procs[f]? = some (dictCreateBig initm da12 fp spc))
    (him : OMeets (Oracle.priv isPriv) w p initm
      (((initMathParamsSpec w).withCost fun x _ => Kim * (x.1 + 1)).toOSpec Unit))
    (hda : OMeets (Oracle.priv isPriv) w p da12
      (((dictDrawA1A2Spec w).withCost fun _ _ => Kda).toOSpec Unit))
    (hfp : OMeets (Oracle.priv isPriv) w p fp (((findPrimeSpec w).withCost fun x _ =>
      Kfp * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)))).toOSpec Unit))
    (hspc : OMeets (Oracle.priv isPriv) w p spc (((samplePolyCoeffsSpec w).withCost fun x _ =>
      Kspc * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1)))).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((dictCreateBigSpec w).withCost fun x _ =>
      (Kim + Kda + 8500000000 * Kfp + 200000 * Kspc + 500) * (x.1 + 1)).toOSpec Unit) := by
  sep_enter ⟨k, bWord⟩
  have hk1 : 1 ≤ k := by unfold K0 at h; omega
  have hlog12 : 12 ≤ dictLogK k := dictLogK_ge h
  have hbk6 : 6 ≤ dictBk k := dictBk_ge h
  have hq130 : 130 ≤ dictQ k := dictQ_ge h
  have hq3 : dictQ k + 3 < 24 * dictBk k := dictQ_add_three_lt h
  have hs_le : dictS k ≤ 2 * k := dictS_le hk1
  have hlog_le : dictLogK k ≤ k := Nat.log_le_self 2 k
  have h700 : 700 * (k + 1) < 2 ^ w := h_1
  obtain ⟨hfp_cost_le, _⟩ := dictCreateBig_cost_bounds h
  sep_words
  have hbuf_max : buf + dictMemSize k ≤ 2 ^ w := by
    have h0 := hwords (List.ne_nil_of_length_pos (by simp [dictMemSize]))
    simpa [List.length_replicate] using h0
  obtain ⟨st0, hst0_def⟩ :
      ∃ st0 : DictBigState, st0 = DictBigState.ofList k (List.replicate (dictMemSize k) 0) :=
    ⟨_, rfl⟩
  have hrep := dictCreateBig_ofList_replicates h
  rw [← hst0_def] at hrep
  obtain ⟨hwf0, hst0_hdr, hst0_pool, hst0_pn, hst0_marr, hst0_q, hst0_qt, hst0_wb, hst0_ar⟩ := hrep
  sep_apply dictCreateBig_init_split buf k st0 hst0_def hwf0
  rcases hwf0 with ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12,
    hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21⟩
  have hhdr_len : st0.hdr.length = 32 := hw1
  sep_step -- mem[buf] := k
  sep_step -- mem[buf + 1] := bWord
  sep_step -- mem[buf + 2] := 1
  set hdr1 := ((st0.hdr.set 0 k).set 1 bWord).set 2 1
  sep_step -- s0 := 1
  sep_step -- t0 := k
  have hlog_init : 1 * 2 ^ Nat.log 2 k = 2 ^ dictLogK k := by unfold dictLogK; ring
  sep_while (fun q : ℕ × ℕ =>
    (⟨[buf, k, bWord, q.2, q.1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (),
      1 ≤ q.1 ∧ q.1 ≤ k ∧ q.2 * 2 ^ Nat.log 2 q.1 = 2 ^ dictLogK k ∧ q.2 ≤ k,
      30 * q.1 + (Kim + Kda + 8500000000 * Kfp + 200000 * Kspc + 420) * (k + 1),
      [Assn.list buf hdr1, dictCreateBigPreLoopFrame buf k st0]⟩ : OSInv Unit))
    (fun q => q.1) from (k, 1) with ⟨tv, sv⟩
  · have hstep := log2_pow_loop_step hcond
    have hpow_le : 2 ^ dictLogK k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have h2sv_le : sv + sv ≤ k := by
      have : 1 ≤ 2 ^ Nat.log 2 (tv / 2) := Nat.one_le_two_pow
      have hmul : (sv + sv) * 2 ^ Nat.log 2 (tv / 2) = 2 ^ dictLogK k := by
        rw [← hinv_2, hstep]; ring
      have : (sv + sv) * 1 ≤ (sv + sv) * 2 ^ Nat.log 2 (tv / 2) := Nat.mul_le_mul_left _ this
      omega
    sep_run
    rw [← hinv_2, hstep]; ring
  · have htv1 : tv = 1 := by omega
    subst htv1
    have hsv_eq : sv = 2 ^ dictLogK k := by simpa using hinv_2
    subst hsv_eq
    have hs0_eq : 2 ^ dictLogK k + 2 ^ dictLogK k = dictS k := by
      unfold dictS; rw [pow_succ']; ring
    sep_apply dictCreateBig_unpack_preLoop buf k st0
    sep_step -- s0 := s0 + s0
    rw [hs0_eq] at hs0; subst hs0
    have hpPow2_eq : buf + 3200 + 5 * k + 64 * dictS k + 2 * k + 1 + 20 * dictS k + k =
        buf + offPow2 k := by
      unfold offPow2 OFF_FIXED META_STRIDE dictBQ; omega
    have hoff_p2_lt : buf + offPow2 k < 2 ^ w := by
      have := offArena_add_max_le h; unfold offArena offPow2 dictArenaMax at *; omega
    sep_step -- pPow2 := ...
    rw [hpPow2_eq] at hpPow2; subst hpPow2
    have hhdr1_len : hdr1.length = HDR_SIZE := by simp [hdr1, hhdr_len, HDR_SIZE]
    have hpow2_len : st0.pow2.length = k + 1 := hw19
    sep_step -- u := initm(buf, k, pPow2)
    have hpow2'_len : pow2'.length = k + 1 := ‹pow2'.length = k + 1›
    have hpow2'_ok : ∀ j ≤ 2 * dictMaxBucket k, pow2'.getD j 0 = nextPow2 j :=
      ‹∀ j ≤ 2 * dictMaxBucket k, pow2'.getD j 0 = nextPow2 j›
    set hdr2 := ((((((hdr1.set HDR_LOGK (dictLogK k)).set HDR_S (dictS k)).set
      HDR_BK (dictBk k)).set HDR_Q (dictQ k)).set HDR_MAXBKT (dictMaxBucket k)).set
      HDR_ARENAMAX (dictArenaMax k))
    have hhdr2_len : hdr2.length = 32 := by simp [hdr2, hdr1, hhdr_len]
    have hhdr2_5 : hdr2[5]'(by omega) = dictLogK k := by
      simp [hdr2, HDR_LOGK, HDR_S, HDR_BK, HDR_Q, HDR_MAXBKT, HDR_ARENAMAX, hdr1]
    have hhdr2_7 : hdr2[7]'(by omega) = dictBk k := by
      simp [hdr2, HDR_BK, HDR_Q, HDR_MAXBKT, HDR_ARENAMAX, hdr1]
    have hhdr2_8 : hdr2[8]'(by omega) = dictQ k := by
      simp [hdr2, HDR_Q, HDR_MAXBKT, HDR_ARENAMAX, hdr1]
    sep_step -- logk := mem[buf + 5]
    sep_step -- bk := mem[buf + 7]
    sep_step -- q := mem[buf + 8]
    rw [hhdr2_5, hhdr2_7, hhdr2_8]
    have hbk_lt_w : dictBk k < w := by omega
    have hbw_lt_w : bWord < w := by omega
    have h48bk_lt : 48 * dictBk k < 2 ^ w := by unfold dictBk; omega
    have hbuf3200 : buf + OFF_FIXED ≤ 2 ^ w := by
      have : OFF_FIXED = 3200 := rfl
      have : 3200 ≤ dictMemSize k := by unfold dictMemSize; omega
      omega
    have hda1 : buf + 32 = buf + OFF_A1 := rfl
    have hda2 : buf + 80 = buf + OFF_A2 := rfl
    obtain ⟨hdr2_op, hhdr2_op⟩ : ∃ x : List ℕ, x = hdr2 := ⟨_, rfl⟩
    have hhdr2_op_len : hdr2_op.length = 32 := by rw [hhdr2_op]; exact hhdr2_len
    rw [hda1, hda2, ← hhdr2_op]
    sep_step -- u := da12(buf, bWord, bk, q)
    have ha1'_len : a1s'.length = 48 := ‹a1s'.length = 48›
    have ha2'_len : a2s'.length = 48 := ‹a2s'.length = 48›
    have ha12_0 : (if 3 * bWord < dictQ k then 1 else 0) = 0 →
        dictQ k ≤ 3 * bWord ∧ Limbs bWord (a1s'.take 6) ∧ Limbs bWord (a2s'.take 6) := ‹_›
    have ha12_1 : (if 3 * bWord < dictQ k then 1 else 0) = 1 →
        3 * bWord < dictQ k ∧ Limbs (dictBk k) a1s' ∧ Limbs (dictBk k) a2s' := ‹_›
    rw [← hda1, ← hda2]
    set hdr3 := hdr2.set HDR_CASE (if 3 * bWord < dictQ k then 1 else 0)
    have hhdr3_len : hdr3.length = 32 := by simp [hdr3, hhdr2_len]
    obtain ⟨hdr3_op, hhdr3_op⟩ : ∃ x : List ℕ, x = hdr3 := ⟨_, rfl⟩
    have hhdr3_op_len : hdr3_op.length = 32 := by rw [hhdr3_op]; exact hhdr3_len
    have hhdr3_op_eq : hdr2_op.set HDR_CASE (if 3 * bWord < dictQ k then 1 else 0) = hdr3_op := by
      rw [hhdr3_op, hhdr2_op]
    rw [hhdr3_op_eq]
    have hcands_lt : 40 * dictQ k * (dictLogK k + 1) < 2 ^ w := by
      have hlog_sq : (dictLogK k + 1) ^ 2 ≤ k := log_add_one_sq_le h
      have hq40 : 40 * dictQ k * (dictLogK k + 1) = 400 * (dictLogK k + 1) ^ 2 := by
        unfold dictQ; ring
      have h400k : 400 * (dictLogK k + 1) ^ 2 ≤ 400 * k := Nat.mul_le_mul_left 400 hlog_sq
      omega
    have h40q_lt : 40 * dictQ k < 2 ^ w := by
      have : 40 * dictQ k ≤ 40 * dictQ k * (dictLogK k + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hmr_lt : 320 * (dictLogK k + 1) < 2 ^ w := by omega
    sep_step -- cands := 40 * q * (logk + 1)
    sep_step -- mrRounds := 320 * (logk + 1)
    have hc_def : cands = dictPrimeCands k := ‹_›
    have hm_def : mrRounds = dictMRRounds k := ‹_›
    sep_apply dict_list_split (buf + 2385) (xs := st0.scr) (h := 421) (by rw [hw12]; omega)
    have h49bk : 49 * dictBk k < 2 ^ w := by unfold dictBk; omega
    sep_step -- logp := fp(...)
    have hps'_len : ps'.length = 24 := ‹ps'.length = 24›
    have hmus'_len : mus'.length = 25 := ‹mus'.length = 25›
    have htmps'_len : tmps'.length = 421 := ‹tmps'.length = 421›
    sep_apply dict_list_join (buf + 2385) (xs := tmps') (ys := st0.scr.drop 421) (h := 421)
      htmps'_len
    set scr1 := tmps' ++ st0.scr.drop 421
    have hscr1_len : scr1.length = 815 := by simp [scr1, htmps'_len, hw12]
    sep_apply dictCreateBig_pack_frame buf k st0 a1s' a2s' mus' pow2'
    have h3g := dictCreateBig_hdr3_getD (k := k) (bWord := bWord) hst0_hdr
    sep_step -- if logp == 0
    · -- findPrime failed -> fallback := 1
      set stF : DictBigState := ({ st0 with
        hdr := hdr3_op.set 3 1, a1s := a1s', a2s := a2s',
        pBuf := ps', muBuf := mus', scr := scr1, pow2 := pow2' })
      have hstF_wf : stF.WF k :=
        ⟨by simp [stF, hhdr3_op_len], ha1'_len, ha2'_len, hps'_len, hmus'_len, hw6, hw7,
          hw8, hw9, hw10, hw11, hscr1_len, hw13, hw14, hw15, hw16, hw17, hw18, hpow2'_len,
          hw20, hw21⟩
      sep_step; sep_step -- mem[buf + 3] := 1; return 0
      sep_apply dictCreateBig_rejoin_frame buf k st0 (hdr3_op.set 3 1) a1s' a2s' ps' mus'
        st0.hBuf st0.hqBuf scr1 pow2'
      sep_run
      all_goals first
        | (rw [hc_def, hm_def]; clear * - hfp_cost_le h; push_cast at hfp_cost_le ⊢; nlinarith)
        | (exact dictCreateBig_post_fallback hstF_wf rfl hhdr3_op_len
            (fun _ _ _ => by rw [hhdr3_op]) h3g
            hpow2'_ok hst0_pool hst0_pn hst0_marr hst0_q hst0_qt hst0_wb hst0_ar)
    · -- findPrime succeeded (`logp ≠ 0`)
      have hfp_ok := (‹logp = 0 ∨ _›).resolve_left ‹logp ≠ 0›
      obtain ⟨hlp_lo, hlp_hi, hM1, hM24, _, hps_lim, hmus_lim, hP_lo2, hP_hi2, hP_odd,
        hP_pow, hmu_val⟩ := hfp_ok
      sep_step -- skip nop
      cases ds
      sep_apply dictCreateBig_pack_afterPrime buf k st0 hdr3_op a1s' a2s' ps' mus' scr1 pow2'
      rw [hc_def, hm_def]
      refine dictCreateBig_afterPrime_ose isPriv hspc h h_1 h_2 h_3 h_4 h_5 h_6 hbuf_max
        ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12,
          hw13, hw14, hw15, hw16, hw17, hw18, hw19, hw20, hw21⟩
        ha1'_len ha2'_len hps'_len hmus'_len hscr1_len hpow2'_len
        hpow2'_ok hst0_pool hst0_pn hst0_marr hst0_q hst0_qt hst0_wb hst0_ar
        ha12_0 ha12_1 hhdr3_op hhdr3_op_len h3g
        hlp_lo hlp_hi hM1 hM24 hps_lim hmus_lim hP_lo2 hP_hi2 hP_odd hP_pow hmu_val ?_ ?_
      · clear * - hfp_cost_le h
        push_cast at hfp_cost_le ⊢; nlinarith
      · intro stOut ρ c_out hpost_st hc_nn
        refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc hc_nn) le_rfl) ?_
        rw [mul_comm]
        refine Assn.mul_le_mul_of_le ?_ le_rfl
        refine Assn.le_pure_mul rfl ?_
        refine Assn.le_iSup_of buf <| Assn.le_iSup_of stOut ?_
        refine Assn.le_pure_mul ⟨rfl, rfl, hpost_st⟩ le_rfl

theorem dictCreateBig_meetsPriv {w : ℕ} {p : Program}
    {f initm da12 fp spc Kim Kda Kfp Kspc : ℕ}
    (hp : p.procs[f]? = some (dictCreateBig initm da12 fp spc))
    (him : MeetsPriv w p initm ((initMathParamsSpec w).withCost fun x _ => Kim * (x.1 + 1)))
    (hda : MeetsPriv w p da12 ((dictDrawA1A2Spec w).withCost fun _ _ => Kda))
    (hfp : MeetsPriv w p fp ((findPrimeSpec w).withCost fun x _ =>
      Kfp * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)))))
    (hspc : MeetsPriv w p spc ((samplePolyCoeffsSpec w).withCost fun x _ =>
      Kspc * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1))))) :
    MeetsPriv w p f ((dictCreateBigSpec w).withCost fun x _ =>
      (Kim + Kda + 8500000000 * Kfp + 200000 * Kspc + 500) * (x.1 + 1)) :=
  fun isPriv => dictCreateBig_omeets isPriv hp (him isPriv) (hda isPriv)
    (hfp isPriv) (hspc isPriv)

theorem dictCreateBig_meetsPrivO {w : ℕ} {p : Program} {f initm da12 fp spc : ℕ}
    (hp : p.procs[f]? = some (dictCreateBig initm da12 fp spc))
    (him : MeetsPrivO w p initm (initMathParamsSpec w) fun x _ => x.1 + 1)
    (hda : MeetsPrivO w p da12 (dictDrawA1A2Spec w) fun _ _ => 1)
    (hfp : MeetsPrivO w p fp (findPrimeSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)))
    (hspc : MeetsPrivO w p spc (samplePolyCoeffsSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1))) :
    MeetsPrivO w p f (dictCreateBigSpec w) fun x _ => x.1 + 1 := by
  obtain ⟨Kim, hKim⟩ := him
  obtain ⟨Kda, hKda⟩ := hda
  obtain ⟨Kfp, hKfp⟩ := hfp
  obtain ⟨Kspc, hKspc⟩ := hspc
  exact MeetsPrivO.of_meetsPriv (dictCreateBig_meetsPriv hp hKim hKda hKfp hKspc)
    ⟨Kim + Kda + 8500000000 * Kfp + 200000 * Kspc + 500, fun _ => by dsimp only; rw [mul_one]⟩

theorem dictCreateBig_meets {w : ℕ} {p : Program} {f initm da12 fp spc Kim Kda Kfp Kspc : ℕ}
    (hp : p.procs[f]? = some (dictCreateBig initm da12 fp spc))
    (him : Meets w p initm ((initMathParamsSpec w).withCost fun x _ => Kim * (x.1 + 1)))
    (hda : Meets w p da12 ((dictDrawA1A2Spec w).withCost fun _ _ => Kda))
    (hfp : Meets w p fp ((findPrimeSpec w).withCost fun x _ =>
      Kfp * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)))))
    (hspc : Meets w p spc ((samplePolyCoeffsSpec w).withCost fun x _ =>
      Kspc * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1))))) :
    Meets w p f ((dictCreateBigSpec w).withCost fun x _ =>
      (Kim + Kda + 8500000000 * Kfp + 200000 * Kspc + 500) * (x.1 + 1)) :=
  meets_iff_omeets_none.mpr <| dictCreateBig_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp him) (meets_iff_omeets_none.mp hda)
    (meets_iff_omeets_none.mp hfp) (meets_iff_omeets_none.mp hspc)

theorem dictCreateBig_meetsO {w : ℕ} {p : Program} {f initm da12 fp spc : ℕ}
    (hp : p.procs[f]? = some (dictCreateBig initm da12 fp spc))
    (him : MeetsO w p initm (initMathParamsSpec w) fun x _ => x.1 + 1)
    (hda : MeetsO w p da12 (dictDrawA1A2Spec w) fun _ _ => 1)
    (hfp : MeetsO w p fp (findPrimeSpec w) fun x _ => (x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)))
    (hspc : MeetsO w p spc (samplePolyCoeffsSpec w) fun x _ =>
      (x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1))) :
    MeetsO w p f (dictCreateBigSpec w) fun x _ => x.1 + 1 := by
  obtain ⟨Kim, hKim⟩ := him
  obtain ⟨Kda, hKda⟩ := hda
  obtain ⟨Kfp, hKfp⟩ := hfp
  obtain ⟨Kspc, hKspc⟩ := hspc
  exact MeetsO.of_meets (dictCreateBig_meets hp hKim hKda hKfp hKspc)
    ⟨Kim + Kda + 8500000000 * Kfp + 200000 * Kspc + 500, fun _ => by dsimp only; rw [mul_one]⟩

/-- Post-creation invariant of a freshly created `DictMemState` (both `k < K0` and `k ≥ K0`). -/
def DictPostCreate (w k bWord : ℕ) : DictMemState → Prop
  | .small st =>
      k < K0 ∧ st.WF k ∧
      st.hdr.getD HDR_K 0 = k ∧ st.hdr.getD HDR_BWORD 0 = bWord ∧
      st.hdr.getD HDR_MODE 0 = 0 ∧ st.hdr.getD HDR_FALLBACK 0 = 0 ∧
      st.hdr.getD HDR_POOLLEN 0 = 0 ∧ st.pool = List.replicate (4 * k) 0
  | .big st => K0 ≤ k ∧ DictBigPostCreate w k bWord st

/-- Public dictionary creation (`O(k)` deterministic time for all `k ≥ 1`). -/
wram_def dictCreate (cbig : ℕ) (buf, k, bWord) {
  if k < 4096 {
    mem[buf] := k
    mem[buf + 1] := bWord
    mem[buf + 2] := 0
  } else {
    u := cbig(buf, k, bWord)
  }
  return 0
}

def dictCreateSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (k, bWord) args =>
    ⨆ (buf : ℕ),
      ⌜args = [buf, k, bWord] ∧ 1 ≤ k ∧ 4096 < 2 ^ w ∧ dictMemSize k < 2 ^ w ∧
        (K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧
          6 * bWord < 2 ^ w)⌝ *
      Assn.list buf (List.replicate (dictMemSize k) 0)
  post := fun (k, bWord) args v =>
    ⨆ (buf : ℕ) (ms : DictMemState),
      ⌜args = [buf, k, bWord] ∧ v = 0 ∧ DictPostCreate w k bWord ms⌝ *
      ms.toAssn buf k

private theorem dictCreate_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f cbig Kcb : ℕ}
    (hp : p.procs[f]? = some (dictCreate cbig))
    (hcb : OMeets (Oracle.priv isPriv) w p cbig
      (((dictCreateBigSpec w).withCost fun x _ => Kcb * (x.1 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((dictCreateSpec w).withCost fun x _ => (Kcb + 80) * (x.1 + 1)).toOSpec Unit) := by
  sep_enter ⟨k, bWord⟩
  sep_step -- if k < 4096
  · set stS := DictSmallState.ofList k (List.replicate (dictMemSize k) 0)
    have hwfS : stS.WF k := DictSmallState.ofList_wf List.length_replicate
    have hstS_eq : Assn.list buf (List.replicate (dictMemSize k) 0) = stS.toAssn buf k := by
      rw [stS.toAssn_eq_list hwfS buf, DictSmallState.ofList_toList List.length_replicate]
    sep_apply hstS_eq
    dsimp only [DictSmallState.toAssn]
    have hhdr_len : stS.hdr.length = 32 := hwfS.1
    have hstS_hdr : stS.hdr = List.replicate 32 0 := by
      simp [stS, DictSmallState.ofList, HDR_SIZE, List.take_replicate,
        show min 32 (dictMemSize k) = 32 by unfold dictMemSize; omega]
    have hstS_pool : stS.pool = List.replicate (4 * k) 0 := by
      have h4k : 4 * k ≤ dictMemSize k - 32 := by unfold dictMemSize; omega
      simp only [stS, DictSmallState.ofList, HDR_SIZE, List.drop_replicate, List.take_replicate,
        Nat.min_eq_left h4k]
    sep_step; sep_step -- mem[buf] := k
    sep_step; sep_step -- mem[buf + 1] := bWord
    sep_step -- mem[buf + 2] := 0
    set stS' : DictSmallState := ({ stS with hdr := ((stS.hdr.set 0 k).set 1 bWord).set 2 0 })
    have hstS'_wf : stS'.WF k := ⟨by simp [stS', hhdr_len, HDR_SIZE], hwfS.2.1, hwfS.2.2⟩
    have hback : Assn.list buf stS'.hdr * Assn.list (buf + HDR_SIZE) stS.pool *
        Assn.list (buf + HDR_SIZE + 4 * k) stS.pad = (DictMemState.small stS').toAssn buf k := rfl
    sep_apply hback
    sep_run
    refine ⟨hcond, hstS'_wf, ?_, ?_, ?_, ?_, ?_, hstS_pool⟩
    all_goals simp [stS', hstS_hdr, HDR_K, HDR_BWORD, HDR_MODE, HDR_FALLBACK, HDR_POOLLEN]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h_3 (by unfold K0; omega)
    sep_step -- u := cbig(buf, k, bWord)
    have hback : st.toAssn buf k = (DictMemState.big st).toAssn buf k := rfl
    sep_apply hback
    sep_run
    exact ⟨by unfold K0; omega, ‹DictBigPostCreate w k bWord st›⟩

theorem dictCreate_meetsPriv {w : ℕ} {p : Program} {f cbig Kcb : ℕ}
    (hp : p.procs[f]? = some (dictCreate cbig))
    (hcb : MeetsPriv w p cbig ((dictCreateBigSpec w).withCost fun x _ => Kcb * (x.1 + 1))) :
    MeetsPriv w p f ((dictCreateSpec w).withCost fun x _ => (Kcb + 80) * (x.1 + 1)) :=
  fun isPriv => dictCreate_omeets isPriv hp (hcb isPriv)

theorem dictCreate_meetsPrivO {w : ℕ} {p : Program} {f cbig : ℕ}
    (hp : p.procs[f]? = some (dictCreate cbig))
    (hcb : MeetsPrivO w p cbig (dictCreateBigSpec w) fun x _ => x.1 + 1) :
    MeetsPrivO w p f (dictCreateSpec w) fun x _ => x.1 + 1 := by
  obtain ⟨Kcb, hKcb⟩ := hcb
  exact MeetsPrivO.of_meetsPriv (dictCreate_meetsPriv hp hKcb) ⟨Kcb + 80, fun _ => le_rfl⟩

theorem dictCreate_meets {w : ℕ} {p : Program} {f cbig Kcb : ℕ}
    (hp : p.procs[f]? = some (dictCreate cbig))
    (hcb : Meets w p cbig ((dictCreateBigSpec w).withCost fun x _ => Kcb * (x.1 + 1))) :
    Meets w p f ((dictCreateSpec w).withCost fun x _ => (Kcb + 80) * (x.1 + 1)) :=
  meets_iff_omeets_none.mpr <| dictCreate_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hcb)

theorem dictCreate_meetsO {w : ℕ} {p : Program} {f cbig : ℕ}
    (hp : p.procs[f]? = some (dictCreate cbig))
    (hcb : MeetsO w p cbig (dictCreateBigSpec w) fun x _ => x.1 + 1) :
    MeetsO w p f (dictCreateSpec w) fun x _ => x.1 + 1 := by
  obtain ⟨Kcb, hKcb⟩ := hcb
  exact MeetsO.of_meets (dictCreate_meets hp hKcb) ⟨Kcb + 80, fun _ => le_rfl⟩

/-! ### 5. `dictFindFast`, `dictFindEntry`, `dictLookup`, and `dictDelete` -/

/-- Pure fast-path lookup in `S_{h(x)} ∪ Q_tab[h_Q(x)]`. -/
def dictFindFastVal (hdr a1s a2s ps : List ℕ) (hCs hqCs : List (List ℕ))
    (pool marr qtab arena : List ℕ) (k1 k2 : ℕ) : ℕ :=
  let bw := hdr.getD HDR_BWORD 0
  let logk := hdr.getD HDR_LOGK 0
  let bk := hdr.getD HDR_BK 0
  let q := hdr.getD HDR_Q 0
  let M := hdr.getD HDR_M 0
  let ic := hdr.getD HDR_CASE 0
  let z := evalKeyZVal bw bk q ic a1s a2s k1 k2
  let P := Nat.ofDigits (2 ^ bk) ps
  let b := hornerVal P z (hCs.map (Nat.ofDigits (2 ^ bk))) % 2 ^ (logk + 1)
  let bQ := hornerVal P z (hqCs.map (Nat.ofDigits (2 ^ bk))) % 2 ^ (logk + 1)
  let r1 := secLookupVal marr pool arena (toLimbs bk M z) ps b bk k1 k2
  if r1 ≠ 0 then r1 else qTabFind qtab pool bQ dictBQ k1 k2

/-- Fast-path lookup of `(k1, k2)` in `S_{h(x)}` then `Q_tab[h_Q(x)]`. Runs in `O(1)` time. -/
wram_def dictFindFast (ekz epb slook qlook : ℕ) (buf, pPool, pMeta, pQTab, pArena, k1, k2) {
  bw := mem[buf + 1]
  logk := mem[buf + 5]
  bk := mem[buf + 7]
  q := mem[buf + 8]
  M := mem[buf + 9]
  ic := mem[buf + 10]
  u := ekz(buf + 32, buf + 80, buf + 2385, buf + 2433, k1, k2, bw, bk, q, M, ic)
  b := epb(buf + 177, buf + 2385, buf + 128, buf + 152, buf + 2409, buf + 2433, 68, M, bk, logk)
  res := slook(pMeta, b, buf + 2385, buf + 128, buf + 152, pPool, pArena, buf + 2409, buf + 2433, M, bk, k1, k2)
  if res == 0 {
    bQ := epb(buf + 1809, buf + 2385, buf + 128, buf + 152, buf + 2409, buf + 2433, 20, M, bk, logk)
    res := qlook(pQTab, bQ, pPool, k1, k2)
  }
  return res
}

/-- Minimal structural preconditions on `DictBigState` for `dictFindFast` to be memory-safe. -/
def DictBigFindSafe (w k : ℕ) (st : DictBigState) : Prop :=
  st.WF k ∧ K0 ≤ k ∧
  DictHashValid w st.hdr st.a1s st.a2s st.ps st.mus ∧
  st.hdr.getD HDR_LOGK 0 = dictLogK k ∧
  (∀ c ∈ st.hCoeffs, c.length = st.hdr.getD HDR_M 0 ∧
    Limbs (st.hdr.getD HDR_BK 0) c ∧
    Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) c < Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.ps) ∧
  (∀ c ∈ st.hqCoeffs, c.length = st.hdr.getD HDR_M 0 ∧
    Limbs (st.hdr.getD HDR_BK 0) c ∧
    Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) c < Nat.ofDigits (2 ^ st.hdr.getD HDR_BK 0) st.ps) ∧
  (∀ b < dictS k,
    let cap := st.marr.getD (META_STRIDE * b + 1) 0
    let curPtr := st.marr.getD (META_STRIDE * b + 2) 0
    let M := st.hdr.getD HDR_M 0
    let bk := st.hdr.getD HDR_BK 0
    cap ≠ 0 →
      Limbs bk (metaG1 st.marr b M) ∧ Limbs bk (metaG2 st.marr b M) ∧
      Nat.ofDigits (2 ^ bk) (metaG1 st.marr b M) < Nat.ofDigits (2 ^ bk) st.ps ∧
      Nat.ofDigits (2 ^ bk) (metaG2 st.marr b M) < Nat.ofDigits (2 ^ bk) st.ps ∧
      (4 * cap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
      curPtr + 4 * cap ^ 2 ≤ st.arena.length ∧
      (∀ j < 4 * cap ^ 2, st.arena.getD (curPtr + j) 0 ≠ 0 →
        4 * st.arena.getD (curPtr + j) 0 ≤ st.pool.length)) ∧
  (∀ bQ < dictS k, ∀ j < dictBQ,
    st.qtab.getD (dictBQ * bQ + j) 0 ≠ 0 →
      4 * st.qtab.getD (dictBQ * bQ + j) 0 ≤ st.pool.length)

def dictFindFastSpec (w : ℕ) : Spec (ℕ × DictBigState × ℕ × ℕ) where
  pre := fun (k, st, k1, k2) args =>
    ⨆ (buf : ℕ),
      ⌜args = [buf, buf + OFF_FIXED, buf + offMeta k, buf + offQTab k, buf + offArena k, k1, k2] ∧
        DictBigFindSafe w k st ∧ buf + OFF_FIXED ≤ 2 ^ w⌝ *
      st.toAssn buf k
  post := fun (k, st, k1, k2) args v =>
    ⨆ (buf : ℕ) (scr' : List ℕ),
      ⌜args = [buf, buf + OFF_FIXED, buf + offMeta k, buf + offQTab k, buf + offArena k, k1, k2] ∧
        scr'.length = 815 ∧
        v = dictFindFastVal st.hdr st.a1s st.a2s st.ps st.hCoeffs st.hqCoeffs
              st.pool st.marr st.qtab st.arena k1 k2⌝ *
      ({ st with scr := scr' } : DictBigState).toAssn buf k

private lemma dict_findFast_rejoin (buf M : ℕ) (zs outs tmps tmps0 scr : List ℕ)
    (hM : M ≤ 24) (hscr : scr.length = 815) (hzs : zs.length = M) (houts : outs.length = M)
    (htmps : tmps.length = 8 * M + 4) (htmps0 : tmps0.length = 288) :
    ∃ scrOut : List ℕ, scrOut.length = 815 ∧
      Assn.list (buf + 2385) zs * Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M)) *
      Assn.list (buf + 2409) outs *
      Assn.list (buf + 2409 + M) ((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) *
      Assn.list (buf + 2433) tmps *
      Assn.list (buf + 2433 + (8 * M + 4)) (tmps0.drop (8 * M + 4)) *
      Assn.list (buf + 2433 + 288)
        (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).drop 288) =
      Assn.list (buf + 2385) scrOut := by
  set t1 := tmps ++ tmps0.drop (8 * M + 4)
  have ht1_len : t1.length = 288 := by simp [t1, htmps, htmps0]; omega
  set sTail := t1 ++ (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).drop 288)
  have hsTail_len : sTail.length = 815 - 48 := by simp [sTail, ht1_len, hscr]; omega
  set sMid := outs ++ (((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) ++ sTail)
  have hsMid_len : sMid.length = 815 - 24 := by simp [sMid, houts, hsTail_len, hscr]; omega
  refine ⟨zs ++ ((scr.drop M).take (24 - M) ++ sMid),
    by simp [hzs, hsMid_len, hscr]; omega, ?_⟩
  have h1 : Assn.list (buf + 2433) tmps * Assn.list (buf + 2433 + (8 * M + 4)) (tmps0.drop (8 * M + 4)) =
      Assn.list (buf + 2433) t1 := dict_list_join (buf + 2433) htmps
  have h2 : Assn.list (buf + 2433) t1 *
      Assn.list (buf + 2433 + 288) (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).drop 288) =
      Assn.list (buf + 2433) sTail := dict_list_join (buf + 2433) ht1_len
  have h3 : Assn.list (buf + 2409 + M) ((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) *
      Assn.list (buf + 2433) sTail =
      Assn.list (buf + 2409 + M) (((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) ++ sTail) := by
    have ha : buf + 2409 + M + (24 - M) = buf + 2433 := by omega
    rw [← ha]; exact dict_list_join (buf + 2409 + M) (by simp [hscr]; omega)
  have h4 : Assn.list (buf + 2409) outs *
      Assn.list (buf + 2409 + M) (((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) ++ sTail) =
      Assn.list (buf + 2409) sMid := dict_list_join (buf + 2409) houts
  have h5 : Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M)) * Assn.list (buf + 2409) sMid =
      Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M) ++ sMid) := by
    have ha : buf + 2385 + M + (24 - M) = buf + 2409 := by omega
    rw [← ha]; exact dict_list_join (buf + 2385 + M) (by simp [hscr]; omega)
  have h6 : Assn.list (buf + 2385) zs *
      Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M) ++ sMid) =
      Assn.list (buf + 2385) (zs ++ ((scr.drop M).take (24 - M) ++ sMid)) :=
    dict_list_join (buf + 2385) hzs
  calc _ = Assn.list (buf + 2385) zs * (Assn.list (buf + 2385 + M) ((scr.drop M).take (24 - M)) *
        (Assn.list (buf + 2409) outs *
         (Assn.list (buf + 2409 + M) ((((scr.drop M).drop (24 - M)).drop M).take (24 - M)) *
          ((Assn.list (buf + 2433) tmps * Assn.list (buf + 2433 + (8 * M + 4)) (tmps0.drop (8 * M + 4))) *
           Assn.list (buf + 2433 + 288)
             (((((scr.drop M).drop (24 - M)).drop M).drop (24 - M)).drop 288))))) := by
        simp only [mul_assoc]
    _ = _ := by rw [h1, h2, h3, h4, h5, h6]

private def dictFindFastFrame (buf k M0 : ℕ) (st : DictBigState) : Assn :=
  Assn.list (buf + 128 + M0) (st.pBuf.drop M0) *
  Assn.list (buf + 152 + (M0 + 1)) (st.muBuf.drop (M0 + 1)) *
  Assn.list (buf + 177 + 68 * M0) (st.hBuf.drop (68 * M0)) *
  Assn.list (buf + 1809 + 20 * M0) (st.hqBuf.drop (20 * M0)) *
  Assn.list (buf + 2289) st.wg1Buf * Assn.list (buf + 2313) st.wg2Buf *
  Assn.list (buf + 2337) st.woldg1Buf * Assn.list (buf + 2361) st.woldg2Buf *
  Assn.list (buf + 2385 + M0) ((st.scr.drop M0).take (24 - M0)) *
  Assn.list (buf + 2409 + M0) ((((st.scr.drop M0).drop (24 - M0)).drop M0).take (24 - M0)) *
  Assn.list (buf + 2433 + 288)
    (((((st.scr.drop M0).drop (24 - M0)).drop M0).drop (24 - M0)).drop 288) *
  Assn.list (buf + offPoolNext k) st.poolNext *
  Assn.list (buf + offQueue k) st.queue *
  Assn.list (buf + offWBuf k) st.wBuf *
  Assn.list (buf + offPow2 k) st.pow2 *
  Assn.list (buf + offArena k + dictArenaMax k) st.tailPad

private lemma dictFindFast_split (buf k M0 : ℕ) (st : DictBigState)
    (hM0 : M0 = st.hdr.getD HDR_M 0) (hM24 : M0 ≤ 24) (hwf : st.WF k) :
    st.toAssn buf k =
      Assn.list buf st.hdr * Assn.list (buf + 32) st.a1s * Assn.list (buf + 80) st.a2s *
      Assn.list (buf + 128) st.ps * Assn.list (buf + 152) st.mus *
      Assn.list (buf + 177) (coeffTable st.hCoeffs) *
      Assn.list (buf + 1809) (coeffTable st.hqCoeffs) *
      Assn.list (buf + 2385) (st.scr.take M0) *
      Assn.list (buf + 2409) (((st.scr.drop M0).drop (24 - M0)).take M0) *
      Assn.list (buf + 2433) (((((st.scr.drop M0).drop (24 - M0)).drop M0).drop (24 - M0)).take 288) *
      Assn.list (buf + 3200) st.pool * Assn.list (buf + offMeta k) st.marr *
      Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offArena k) st.arena *
      dictFindFastFrame buf k M0 st := by
  rcases hwf with ⟨_, _, _, hpBuf, hmuBuf, hhBuf, hhqBuf, _, _, _, _, hscr, _⟩
  have h2409 : buf + 2385 + M0 + (24 - M0) = buf + 2409 := by omega
  have h2433 : buf + 2409 + M0 + (24 - M0) = buf + 2433 := by omega
  have hps : st.pBuf.take M0 = st.ps := by simp [DictBigState.ps, hM0]
  have hmus : st.muBuf.take (M0 + 1) = st.mus := by simp [DictBigState.mus, hM0]
  have hM0' : st.hdr[HDR_M]?.getD 0 = M0 := by
    simpa [List.getD_eq_getElem?_getD] using hM0.symm
  have hct_h : st.hBuf.take (68 * M0) = coeffTable st.hCoeffs := by
    have := coeffTable_listChunks (xs := st.hBuf) (d := dictD) (M := M0) (by unfold dictD; omega)
    simpa [DictBigState.hCoeffs, dictD, hM0'] using this.symm
  have hct_hq : st.hqBuf.take (20 * M0) = coeffTable st.hqCoeffs := by
    have := coeffTable_listChunks (xs := st.hqBuf) (d := dictDQ) (M := M0) (by unfold dictDQ; omega)
    simpa [DictBigState.hqCoeffs, dictDQ, hM0'] using this.symm
  unfold DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn dictFindFastFrame
    OFF_A1 OFF_A2 OFF_P OFF_MU OFF_H OFF_HQ OFF_WG1 OFF_WG2 OFF_WOLDG1 OFF_WOLDG2 OFF_SCRATCH OFF_FIXED
  rw [dict_list_split (buf + 128) (xs := st.pBuf) (h := M0) (by omega), hps,
    dict_list_split (buf + 152) (xs := st.muBuf) (h := M0 + 1) (by omega), hmus,
    dict_list_split (buf + 177) (xs := st.hBuf) (h := 68 * M0) (by omega), hct_h,
    dict_list_split (buf + 1809) (xs := st.hqBuf) (h := 20 * M0) (by omega), hct_hq,
    dict_list_split (buf + 2385) (xs := st.scr) (h := M0) (by omega),
    dict_list_split (buf + 2385 + M0) (xs := st.scr.drop M0) (h := 24 - M0) (by simp [hscr]; omega),
    h2409,
    dict_list_split (buf + 2409) (xs := (st.scr.drop M0).drop (24 - M0)) (h := M0) (by simp [hscr]; omega),
    dict_list_split (buf + 2409 + M0) (xs := ((st.scr.drop M0).drop (24 - M0)).drop M0) (h := 24 - M0) (by simp [hscr]; omega),
    h2433,
    dict_list_split (buf + 2433) (xs := (((st.scr.drop M0).drop (24 - M0)).drop M0).drop (24 - M0)) (h := 288) (by simp [hscr]; omega)]
  ac_rfl

private lemma dictFindFast_rejoin_toAssn (buf k M0 : ℕ) (st : DictBigState)
    (zs outs tmps tmps0 : List ℕ)
    (hM0 : M0 = st.hdr.getD HDR_M 0) (hM24 : M0 ≤ 24) (hwf : st.WF k)
    (hzs : zs.length = M0) (houts : outs.length = M0)
    (htmps : tmps.length = 8 * M0 + 4) (htmps0 : tmps0.length = 288) :
    ∃ scrOut : List ℕ, scrOut.length = 815 ∧
      Assn.list buf st.hdr * Assn.list (buf + 32) st.a1s * Assn.list (buf + 80) st.a2s *
      Assn.list (buf + 128) st.ps * Assn.list (buf + 152) st.mus *
      Assn.list (buf + 177) (coeffTable st.hCoeffs) *
      Assn.list (buf + 1809) (coeffTable st.hqCoeffs) *
      Assn.list (buf + 2385) zs * Assn.list (buf + 2409) outs *
      Assn.list (buf + 2433) tmps * Assn.list (buf + 2433 + (8 * M0 + 4)) (tmps0.drop (8 * M0 + 4)) *
      Assn.list (buf + 3200) st.pool * Assn.list (buf + offMeta k) st.marr *
      Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offArena k) st.arena *
      dictFindFastFrame buf k M0 st =
      ({ st with scr := scrOut } : DictBigState).toAssn buf k := by
  rcases hwf with ⟨_, _, _, hpBuf, hmuBuf, hhBuf, hhqBuf, _, _, _, _, hscr, _⟩
  obtain ⟨scrOut, hscrOut, hscr_eq⟩ :=
    dict_findFast_rejoin buf M0 zs outs tmps tmps0 st.scr hM24 hscr hzs houts htmps htmps0
  refine ⟨scrOut, hscrOut, ?_⟩
  have hps : st.pBuf.take M0 = st.ps := by simp [DictBigState.ps, hM0]
  have hmus : st.muBuf.take (M0 + 1) = st.mus := by simp [DictBigState.mus, hM0]
  have hM0' : st.hdr[HDR_M]?.getD 0 = M0 := by
    simpa [List.getD_eq_getElem?_getD] using hM0.symm
  have hct_h : st.hBuf.take (68 * M0) = coeffTable st.hCoeffs := by
    have := coeffTable_listChunks (xs := st.hBuf) (d := dictD) (M := M0) (by unfold dictD; omega)
    simpa [DictBigState.hCoeffs, dictD, hM0'] using this.symm
  have hct_hq : st.hqBuf.take (20 * M0) = coeffTable st.hqCoeffs := by
    have := coeffTable_listChunks (xs := st.hqBuf) (d := dictDQ) (M := M0) (by unfold dictDQ; omega)
    simpa [DictBigState.hqCoeffs, dictDQ, hM0'] using this.symm
  have jp : Assn.list (buf + 128) st.ps * Assn.list (buf + 128 + M0) (st.pBuf.drop M0) =
      Assn.list (buf + 128) st.pBuf := by
    rw [← hps, dict_list_join (buf + 128) (by simp [hpBuf]; omega), List.take_append_drop]
  have jmu : Assn.list (buf + 152) st.mus * Assn.list (buf + 152 + (M0 + 1)) (st.muBuf.drop (M0 + 1)) =
      Assn.list (buf + 152) st.muBuf := by
    rw [← hmus, dict_list_join (buf + 152) (by simp [hmuBuf]; omega), List.take_append_drop]
  have jh : Assn.list (buf + 177) (coeffTable st.hCoeffs) * Assn.list (buf + 177 + 68 * M0) (st.hBuf.drop (68 * M0)) =
      Assn.list (buf + 177) st.hBuf := by
    rw [← hct_h, dict_list_join (buf + 177) (by simp [hhBuf]; omega), List.take_append_drop]
  have jhq : Assn.list (buf + 1809) (coeffTable st.hqCoeffs) * Assn.list (buf + 1809 + 20 * M0) (st.hqBuf.drop (20 * M0)) =
      Assn.list (buf + 1809) st.hqBuf := by
    rw [← hct_hq, dict_list_join (buf + 1809) (by simp [hhqBuf]; omega), List.take_append_drop]
  unfold DictBigState.toAssn DictBigState.fixedAssn DictBigState.dynAssn dictFindFastFrame
    OFF_A1 OFF_A2 OFF_P OFF_MU OFF_H OFF_HQ OFF_WG1 OFF_WG2 OFF_WOLDG1 OFF_WOLDG2 OFF_SCRATCH OFF_FIXED
  dsimp only
  rw [← jp, ← jmu, ← jh, ← jhq, ← hscr_eq]
  ac_rfl

set_option maxHeartbeats 400000 in
private theorem dictFindFast_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f ekz epb slook qlook Kekz Kepb Ksl Kql : ℕ}
    (hp : p.procs[f]? = some (dictFindFast ekz epb slook qlook))
    (hekz : OMeets (Oracle.priv isPriv) w p ekz
      (((evalKeyZSpec w).withCost fun _ _ => Kekz).toOSpec Unit))
    (hepb : OMeets (Oracle.priv isPriv) w p epb (((evalPolyBucketSpec w).withCost fun x _ =>
      Kepb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1))).toOSpec Unit))
    (hsl : OMeets (Oracle.priv isPriv) w p slook (((secLookupSpec w).withCost fun x _ =>
      Ksl * (x.2.2.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit))
    (hql : OMeets (Oracle.priv isPriv) w p qlook
      (((qTabLookupSpec w).withCost fun _ _ => Kql).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((dictFindFastSpec w).withCost fun _ _ =>
      Kekz + 52000 * Kepb + 577 * Ksl + Kql + 220).toOSpec Unit) := by
  sep_enter ⟨k, st, k1, k2⟩
  obtain ⟨hwf, hk, hhv, hlk_eq, hh_ok, hhq_ok, hmeta_ok, hqt_ok⟩ := h
  obtain ⟨hhdr_len, ha1_len, ha2_len, hps_len, hmus_len, hM3, hM24,
    hps_lim, hmus_lim, hbk1, h2bkw, hbw1, h2bww, hbkbw, hw3bw,
    h2bk_lk, hlk_3bk, h2lk_w, hq_bM, _, hq24, h48bk, h6bw, h3200, hP_lo, h2q_P, hmu_val,
    hic_01, hic0, hic1⟩ := hhv
  dsimp only [HDR_SIZE] at hhdr_len
  simp only [dictFindFastSpec, OFF_FIXED] at *
  set bw0 := st.hdr.getD HDR_BWORD 0
  set logk0 := st.hdr.getD HDR_LOGK 0
  set bk0 := st.hdr.getD HDR_BK 0
  set q0 := st.hdr.getD HDR_Q 0
  set M0 := st.hdr.getD HDR_M 0
  set ic0 := st.hdr.getD HDR_CASE 0
  have hscr_len : st.scr.length = 815 := hwf.2.2.2.2.2.2.2.2.2.2.2.1
  have hmarr_len : st.marr.length = META_STRIDE * dictS k := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqtab_len : st.qtab.length = dictBQ * dictS k := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbw_get : st.hdr[1]'(by omega) = bw0 := by
    unfold bw0 HDR_BWORD; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have hlk_get : st.hdr[5]'(by omega) = logk0 := by
    unfold logk0 HDR_LOGK; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have hbk_get : st.hdr[7]'(by omega) = bk0 := by
    unfold bk0 HDR_BK; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have hq_get : st.hdr[8]'(by omega) = q0 := by
    unfold q0 HDR_Q; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have hM_get : st.hdr[9]'(by omega) = M0 := by
    unfold M0 HDR_M; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  have hic_get : st.hdr[10]'(by omega) = ic0 := by
    unfold ic0 HDR_CASE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
  -- Split active prefixes of `pBuf, muBuf, hBuf, hqBuf` and scratch `scr` in one step
  sep_apply dictFindFast_split buf k M0 st rfl hM24 hwf
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- bw, logk, bk, q, M, ic
  subst bw logk bk q M ic
  rw [hbw_get, hlk_get, hbk_get, hq_get, hM_get, hic_get]
  have hq_take : q0 ≤ bk0 * (st.scr.take M0).length := by
    rw [List.length_take, hscr_len, Nat.min_eq_left (by omega)]; exact hq_bM
  have hps_lo : (2 ^ bk0) ^ (st.ps.length - 1) < Nat.ofDigits (2 ^ bk0) st.ps := by
    rw [hps_len]; exact hP_lo
  have hmu_eq : Nat.ofDigits (2 ^ bk0) st.mus = (2 ^ bk0) ^ (2 * st.ps.length) / Nat.ofDigits (2 ^ bk0) st.ps := by
    rw [hps_len]; exact hmu_val
  sep_step -- ekz
  have hzs'_len : zs'.length = M0 := by
    rw [‹zs'.length = (st.scr.take M0).length›]; simp [hscr_len]; omega
  have htmps'_len : tmps'.length = 288 := ‹tmps'.length = 288›
  have hzs'_val : Nat.ofDigits (2 ^ bk0) zs' = evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2 :=
    ‹Nat.ofDigits (2 ^ bk0) zs' = _›
  have hz_lt_P : Nat.ofDigits (2 ^ bk0) zs' < Nat.ofDigits (2 ^ bk0) st.ps :=
    lt_of_lt_of_le ‹Nat.ofDigits (2 ^ bk0) zs' < 2 ^ q0› h2q_P
  sep_apply dict_list_split (buf + 2433) (xs := tmps') (h := 8 * M0 + 4) (by omega)
  have hh_len : st.hCoeffs.length = 68 := listChunks_length _ _ _
  have hhq_len : st.hqCoeffs.length = 20 := listChunks_length _ _ _
  have hh_ok' : ∀ c ∈ st.hCoeffs, c.length = st.ps.length ∧ Limbs bk0 c ∧
      Nat.ofDigits (2 ^ bk0) c < Nat.ofDigits (2 ^ bk0) st.ps := by
    rw [hps_len]; exact hh_ok
  have hhq_ok' : ∀ c ∈ st.hqCoeffs, c.length = st.ps.length ∧ Limbs bk0 c ∧
      Nat.ofDigits (2 ^ bk0) c < Nat.ofDigits (2 ^ bk0) st.ps := by
    rw [hps_len]; exact hhq_ok
  sep_step -- b := epb(h, ...)
  have hb_lt : b < dictS k := by
    rw [hb, show dictS k = 2 ^ (logk0 + 1) by unfold dictS; rw [hlk_eq]]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hmb_le : META_STRIDE * (b + 1) ≤ st.marr.length := by
    rw [hmarr_len]; exact Nat.mul_le_mul_left _ (by omega)
  have hmeta_b := hmeta_ok b hb_lt
  rw [← hps_len] at hmeta_b
  sep_step -- res := slook(...)
  have hres_eq : res = secLookupVal st.marr st.pool st.arena (toLimbs bk0 M0
      (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)) st.ps b bk0 k1 k2 := by
    rw [hres]
    have hzs_eq : Nat.ofDigits (2 ^ bk0) (toLimbs bk0 M0 (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)) =
        Nat.ofDigits (2 ^ bk0) zs' := by
      rw [ofDigits_toLimbs, hzs'_val, Nat.mod_eq_of_lt]
      have hlt := ‹Nat.ofDigits (2 ^ bk0) zs' < 2 ^ q0›
      rw [hzs'_val] at hlt
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hq_bM)
    unfold secLookupVal
    rw [hzs_eq]
  have hM2 : M0 ^ 2 ≤ 576 := by
    calc M0 ^ 2 = M0 * M0 := sq M0
      _ ≤ 24 * 24 := Nat.mul_le_mul hM24 hM24
      _ = 576 := rfl
  have hb_val : hornerVal (Nat.ofDigits (2 ^ bk0) st.ps)
      (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)
      (st.hCoeffs.map (Nat.ofDigits (2 ^ bk0))) % 2 ^ (logk0 + 1) = b := by
    rw [← hzs'_val, ← hb]
  sep_step -- if res == 0
  · sep_step; sep_step -- bQ := epb(h_Q, ...)
    have hbQ_lt : bQ < dictS k := by
      rw [hbQ, show dictS k = 2 ^ (logk0 + 1) by unfold dictS; rw [hlk_eq]]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hqtab_bQ : dictBQ * (bQ + 1) ≤ st.qtab.length := by
      rw [hqtab_len]; exact Nat.mul_le_mul_left _ (by omega)
    have hqt_bQ := hqt_ok bQ hbQ_lt
    sep_step -- res := qlook(...)
    have houts2_len : outs'_2.length = M0 := by rw [‹outs'_2.length = st.ps.length›, hps_len]
    have htmps3_len : tmps'_3.length = 8 * M0 + 4 := by
      rw [‹tmps'_3.length = 8 * st.ps.length + 4›, hps_len]
    obtain ⟨scrOut, hscr'_len, hrejoin⟩ := dictFindFast_rejoin_toAssn buf k M0 st
      zs' outs'_2 tmps'_3 tmps' rfl hM24 hwf hzs'_len houts2_len htmps3_len htmps'_len
    sep_apply hrejoin
    have hbQ_val : hornerVal (Nat.ofDigits (2 ^ bk0) st.ps)
        (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)
        (st.hqCoeffs.map (Nat.ofDigits (2 ^ bk0))) % 2 ^ (logk0 + 1) = bQ := by
      rw [← hzs'_val, ← hbQ]
    have hval_eq : res_1 = dictFindFastVal st.hdr st.a1s st.a2s st.ps st.hCoeffs st.hqCoeffs
        st.pool st.marr st.qtab st.arena k1 k2 := by
      unfold dictFindFastVal; dsimp only
      change res_1 = if secLookupVal st.marr st.pool st.arena
          (toLimbs bk0 M0 (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)) st.ps
          (hornerVal (Nat.ofDigits (2 ^ bk0) st.ps)
            (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)
            (st.hCoeffs.map (Nat.ofDigits (2 ^ bk0))) % 2 ^ (logk0 + 1)) bk0 k1 k2 ≠ 0
        then secLookupVal st.marr st.pool st.arena
          (toLimbs bk0 M0 (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)) st.ps
          (hornerVal (Nat.ofDigits (2 ^ bk0) st.ps)
            (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)
            (st.hCoeffs.map (Nat.ofDigits (2 ^ bk0))) % 2 ^ (logk0 + 1)) bk0 k1 k2
        else qTabFind st.qtab st.pool
          (hornerVal (Nat.ofDigits (2 ^ bk0) st.ps)
            (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)
            (st.hqCoeffs.map (Nat.ofDigits (2 ^ bk0))) % 2 ^ (logk0 + 1)) dictBQ k1 k2
      rw [hb_val, ← hres_eq, hcond]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hbQ_val, hres_1]
    rw [hval_eq]
    sep_run
    rw [hh_len, hhq_len, hps_len]
    clear * - hM2
    push_cast at hM2 ⊢; nlinarith
  · -- res ≠ 0
    have houts1_len : outs'_1.length = M0 := by rw [‹outs'_1.length = st.ps.length›, hps_len]
    have htmps2_len : tmps'_2.length = 8 * M0 + 4 := by
      rw [‹tmps'_2.length = 8 * st.ps.length + 4›, hps_len]
    obtain ⟨scrOut, hscr'_len, hrejoin⟩ := dictFindFast_rejoin_toAssn buf k M0 st
      zs' outs'_1 tmps'_2 tmps' rfl hM24 hwf hzs'_len houts1_len htmps2_len htmps'_len
    sep_apply hrejoin
    have hval_eq : res = dictFindFastVal st.hdr st.a1s st.a2s st.ps st.hCoeffs st.hqCoeffs
        st.pool st.marr st.qtab st.arena k1 k2 := by
      unfold dictFindFastVal; dsimp only
      change res = if secLookupVal st.marr st.pool st.arena
          (toLimbs bk0 M0 (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)) st.ps
          (hornerVal (Nat.ofDigits (2 ^ bk0) st.ps)
            (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)
            (st.hCoeffs.map (Nat.ofDigits (2 ^ bk0))) % 2 ^ (logk0 + 1)) bk0 k1 k2 ≠ 0
        then secLookupVal st.marr st.pool st.arena
          (toLimbs bk0 M0 (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)) st.ps
          (hornerVal (Nat.ofDigits (2 ^ bk0) st.ps)
            (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)
            (st.hCoeffs.map (Nat.ofDigits (2 ^ bk0))) % 2 ^ (logk0 + 1)) bk0 k1 k2
        else qTabFind st.qtab st.pool
          (hornerVal (Nat.ofDigits (2 ^ bk0) st.ps)
            (evalKeyZVal bw0 bk0 q0 ic0 st.a1s st.a2s k1 k2)
            (st.hqCoeffs.map (Nat.ofDigits (2 ^ bk0))) % 2 ^ (logk0 + 1)) dictBQ k1 k2
      rw [hb_val, ← hres_eq]
      simp only [hcond, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [hval_eq]
    sep_run
    rw [hh_len, hps_len]
    clear * - hM2
    push_cast at hM2 ⊢; nlinarith

theorem dictFindFast_meetsPriv {w : ℕ} {p : Program} {f ekz epb slook qlook Kekz Kepb Ksl Kql : ℕ}
    (hp : p.procs[f]? = some (dictFindFast ekz epb slook qlook))
    (hekz : MeetsPriv w p ekz ((evalKeyZSpec w).withCost fun _ _ => Kekz))
    (hepb : MeetsPriv w p epb ((evalPolyBucketSpec w).withCost fun x _ =>
      Kepb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1))))
    (hsl : MeetsPriv w p slook ((secLookupSpec w).withCost fun x _ =>
      Ksl * (x.2.2.2.2.2.2.1.length ^ 2 + 1)))
    (hql : MeetsPriv w p qlook ((qTabLookupSpec w).withCost fun _ _ => Kql)) :
    MeetsPriv w p f ((dictFindFastSpec w).withCost fun _ _ =>
      Kekz + 52000 * Kepb + 577 * Ksl + Kql + 220) :=
  fun isPriv => dictFindFast_omeets isPriv hp (hekz isPriv) (hepb isPriv)
    (hsl isPriv) (hql isPriv)

theorem dictFindFast_meetsPrivO {w : ℕ} {p : Program} {f ekz epb slook qlook : ℕ}
    (hp : p.procs[f]? = some (dictFindFast ekz epb slook qlook))
    (hekz : MeetsPrivO w p ekz (evalKeyZSpec w) fun _ _ => 1)
    (hepb : MeetsPrivO w p epb (evalPolyBucketSpec w) fun x _ =>
      (x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1))
    (hsl : MeetsPrivO w p slook (secLookupSpec w) fun x _ => x.2.2.2.2.2.2.1.length ^ 2 + 1)
    (hql : MeetsPrivO w p qlook (qTabLookupSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (dictFindFastSpec w) fun _ _ => 1 := by
  obtain ⟨Kekz, hKekz⟩ := hekz
  obtain ⟨Kepb, hKepb⟩ := hepb
  obtain ⟨Ksl, hKsl⟩ := hsl
  obtain ⟨Kql, hKql⟩ := hql
  exact MeetsPrivO.of_meetsPriv (dictFindFast_meetsPriv hp hKekz hKepb hKsl hKql)
    ⟨Kekz + 52000 * Kepb + 577 * Ksl + Kql + 220, fun _ => by dsimp only; omega⟩

theorem dictFindFast_meets {w : ℕ} {p : Program} {f ekz epb slook qlook Kekz Kepb Ksl Kql : ℕ}
    (hp : p.procs[f]? = some (dictFindFast ekz epb slook qlook))
    (hekz : Meets w p ekz ((evalKeyZSpec w).withCost fun _ _ => Kekz))
    (hepb : Meets w p epb ((evalPolyBucketSpec w).withCost fun x _ =>
      Kepb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1))))
    (hsl : Meets w p slook ((secLookupSpec w).withCost fun x _ =>
      Ksl * (x.2.2.2.2.2.2.1.length ^ 2 + 1)))
    (hql : Meets w p qlook ((qTabLookupSpec w).withCost fun _ _ => Kql)) :
    Meets w p f ((dictFindFastSpec w).withCost fun _ _ =>
      Kekz + 52000 * Kepb + 577 * Ksl + Kql + 220) :=
  meets_iff_omeets_none.mpr <| dictFindFast_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hekz) (meets_iff_omeets_none.mp hepb)
    (meets_iff_omeets_none.mp hsl) (meets_iff_omeets_none.mp hql)

theorem dictFindFast_meetsO {w : ℕ} {p : Program} {f ekz epb slook qlook : ℕ}
    (hp : p.procs[f]? = some (dictFindFast ekz epb slook qlook))
    (hekz : MeetsO w p ekz (evalKeyZSpec w) fun _ _ => 1)
    (hepb : MeetsO w p epb (evalPolyBucketSpec w) fun x _ =>
      (x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1))
    (hsl : MeetsO w p slook (secLookupSpec w) fun x _ => x.2.2.2.2.2.2.1.length ^ 2 + 1)
    (hql : MeetsO w p qlook (qTabLookupSpec w) fun _ _ => 1) :
    MeetsO w p f (dictFindFastSpec w) fun _ _ => 1 := by
  obtain ⟨Kekz, hKekz⟩ := hekz
  obtain ⟨Kepb, hKepb⟩ := hepb
  obtain ⟨Ksl, hKsl⟩ := hsl
  obtain ⟨Kql, hKql⟩ := hql
  exact MeetsO.of_meets (dictFindFast_meets hp hKekz hKepb hKsl hKql)
    ⟨Kekz + 52000 * Kepb + 577 * Ksl + Kql + 220, fun _ => by dsimp only; omega⟩

/-- Unified entry-finder precondition on `DictMemState`. -/
def DictFindReady (w k : ℕ) : DictMemState → Prop
  | .small st =>
      1 ≤ k ∧ k < K0 ∧ st.WF k ∧ st.hdr.getD HDR_K 0 = k ∧ st.hdr.getD HDR_MODE 0 = 0 ∧
      st.hdr.getD HDR_POOLLEN 0 ≤ k ∧ 4 < 2 ^ w
  | .big st =>
      K0 ≤ k ∧ st.WF k ∧ st.hdr.getD HDR_K 0 = k ∧ st.hdr.getD HDR_MODE 0 = 1 ∧
      st.hdr.getD HDR_S 0 = dictS k ∧ st.hdr.getD HDR_POOLLEN 0 ≤ k ∧
      dictMemSize k < 2 ^ w ∧
      (st.hdr.getD HDR_FALLBACK 0 = 0 → DictBigFindSafe w k st)

/-- Pure entry index returned by `dictFindEntry` (`1`-based, or `0` if absent). -/
def dictFindEntryVal : DictMemState → ℕ → ℕ → ℕ
  | .small st, k1, k2 => poolFindIdx st.pool (st.hdr.getD HDR_POOLLEN 0) k1 k2
  | .big st, k1, k2 =>
      if st.hdr.getD HDR_FALLBACK 0 ≠ 0 then
        poolFindIdx st.pool (st.hdr.getD HDR_POOLLEN 0) k1 k2
      else
        dictFindFastVal st.hdr st.a1s st.a2s st.ps st.hCoeffs st.hqCoeffs
          st.pool st.marr st.qtab st.arena k1 k2

/-- Whether a `DictMemState` is currently in `O(1)` fast mode (`mode = 1 ∧ fallback = 0`). -/
def DictMemState.isFast : DictMemState → Bool
  | .small _ => false
  | .big st => decide (st.hdr.getD HDR_FALLBACK 0 = 0)

/-- Unified entry lookup (`O(1)` when `isFast`, `O(poolLen + 1)` otherwise). -/
wram_def dictFindEntry (pscan ffast : ℕ) (buf, k1, k2) {
  mode := mem[buf + 2]
  plen := mem[buf + 4]
  if mode == 0 {
    res := pscan(buf + 32, plen, k1, k2)
    return res
  }
  fb := mem[buf + 3]
  if fb {
    res := pscan(buf + 3200, plen, k1, k2)
    return res
  }
  k := mem[buf]
  s := mem[buf + 6]
  pPool := buf + 3200
  pMeta := pPool + 5 * k
  pQTab := pMeta + 64 * s + 2 * k + 1
  pArena := pQTab + 20 * s + 2 * k + 1
  res := ffast(buf, pPool, pMeta, pQTab, pArena, k1, k2)
  return res
}

def dictFindEntrySpec (w : ℕ) : Spec (ℕ × DictMemState × ℕ × ℕ) where
  pre := fun (k, ms, k1, k2) args =>
    ⨆ (buf : ℕ),
      ⌜args = [buf, k1, k2] ∧ DictFindReady w k ms⌝ *
      ms.toAssn buf k
  post := fun (k, ms, k1, k2) args v =>
    ⨆ (buf : ℕ) (ms' : DictMemState),
      ⌜args = [buf, k1, k2] ∧ v = dictFindEntryVal ms k1 k2 ∧
        ms'.WF k ∧
        match ms, ms' with
        | .small st, .small st' => st' = st
        | .big st, .big st' =>
            ∃ scr', scr'.length = 815 ∧ st' = { st with scr := scr' }
        | _, _ => False⌝ *
      ms'.toAssn buf k

private theorem dictFindEntry_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f pscan ffast Kps Kff : ℕ}
    (hp : p.procs[f]? = some (dictFindEntry pscan ffast))
    (hps : OMeets (Oracle.priv isPriv) w p pscan
      (((poolScanSpec w).withCost fun x _ => Kps * (x.2.1 + 1)).toOSpec Unit))
    (hff : OMeets (Oracle.priv isPriv) w p ffast
      (((dictFindFastSpec w).withCost fun _ _ => Kff).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff + 100 else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1) + 100).toOSpec Unit) := by
  sep_enter ⟨k, ms, k1, k2⟩
  cases ms with
  | small st =>
    obtain ⟨hk1, hk, hwf, hk_get, hmode, hplen, h4w⟩ := h
    have hhdr_len : st.hdr.length = 32 := hwf.1
    have hpool_len : st.pool.length = 4 * k := hwf.2.1
    dsimp only [DictMemState.toAssn, DictSmallState.toAssn, HDR_SIZE]
    sep_words
    have hbuf32 : buf + 32 < 2 ^ w := by
      have := ‹st.pool ≠ [] → buf + 32 + st.pool.length ≤ 2 ^ w›
        (List.ne_nil_of_length_pos (by omega))
      omega
    have hmode_get : st.hdr[2]'(by omega) = 0 := by
      rw [← hmode]; unfold HDR_MODE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    have hplen_get : st.hdr[4]'(by omega) = st.hdr.getD HDR_POOLLEN 0 := by
      unfold HDR_POOLLEN; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    sep_step -- mode
    sep_step -- plen
    subst mode plen; rw [hmode_get, hplen_get]
    sep_step -- if mode == 0 (auto-selects then)
    sep_step; sep_step -- res := pscan(...)
    have hback : Assn.list buf st.hdr * Assn.list (buf + 32) st.pool *
        Assn.list (buf + 32 + 4 * k) st.pad = (DictMemState.small st).toAssn buf k := rfl
    sep_apply hback
    sep_run
    dsimp only [DictMemState.isFast, DictMemState.hdr]; simp; omega
  | big st =>
    obtain ⟨hk, hwf, hk_get, hmode, hs_get, hplen, hmem, hfast⟩ := h
    have hhdr_len : st.hdr.length = 32 := hwf.1
    have hpool_len : st.pool.length = 4 * k := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hscr_len : st.scr.length = 815 := hwf.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [DictMemState.toAssn]
    have hst_as := st.toAssn_eq_list hwf buf
    have hst_len := st.toList_length hk hwf
    -- Extract `buf + dictMemSize k ≤ 2 ^ w` via `toList`
    sep_apply hst_as
    sep_words
    have hbuf_max : buf + dictMemSize k ≤ 2 ^ w := by
      have := ‹st.toList ≠ [] → buf + st.toList.length ≤ 2 ^ w›
        (List.ne_nil_of_length_pos (by rw [hst_len]; unfold dictMemSize; omega))
      omega
    sep_apply hst_as.symm
    dsimp only [DictBigState.toAssn, DictBigState.fixedAssn, DictBigState.dynAssn]
    have hmode_get : st.hdr[2]'(by omega) = 1 := by
      rw [← hmode]; unfold HDR_MODE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    have hfb_get : st.hdr[3]'(by omega) = st.hdr.getD HDR_FALLBACK 0 := by
      unfold HDR_FALLBACK; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    have hplen_get : st.hdr[4]'(by omega) = st.hdr.getD HDR_POOLLEN 0 := by
      unfold HDR_POOLLEN; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    have hk_elem : st.hdr[0]'(by omega) = k := by
      rw [← hk_get]; unfold HDR_K; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    have hs_elem : st.hdr[6]'(by omega) = dictS k := by
      rw [← hs_get]; unfold HDR_S; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
    sep_step -- mode
    sep_step -- plen
    subst mode plen; rw [hmode_get, hplen_get]
    sep_step -- if mode == 0 (auto-selects else)
    sep_step -- skip nop
    sep_step -- fb := mem[buf + 3]
    subst fb; rw [hfb_get]
    sep_step -- if fb
    · have hfast_f : (DictMemState.big st).isFast = false := by
        dsimp only [DictMemState.isFast]; exact decide_eq_false hcond_1
      have hbuf3200 : buf + 3200 < 2 ^ w := by
        have : 3200 < dictMemSize k := by unfold dictMemSize K0 at *; omega
        omega
      have hbuf_pool : buf + OFF_FIXED = buf + 3200 := rfl
      rw [hbuf_pool]
      sep_step; sep_step -- res := pscan(buf + 3200, plen, k1, k2)
      rw [← hbuf_pool]
      have hback_fix : Assn.list buf st.hdr * Assn.list (buf + OFF_A1) st.a1s *
          Assn.list (buf + OFF_A2) st.a2s * Assn.list (buf + OFF_P) st.pBuf *
          Assn.list (buf + OFF_MU) st.muBuf * Assn.list (buf + OFF_H) st.hBuf *
          Assn.list (buf + OFF_HQ) st.hqBuf * Assn.list (buf + OFF_WG1) st.wg1Buf *
          Assn.list (buf + OFF_WG2) st.wg2Buf * Assn.list (buf + OFF_WOLDG1) st.woldg1Buf *
          Assn.list (buf + OFF_WOLDG2) st.woldg2Buf * Assn.list (buf + OFF_SCRATCH) st.scr =
          st.fixedAssn buf := rfl
      have hback_dyn : Assn.list (buf + OFF_FIXED) st.pool * Assn.list (buf + offPoolNext k) st.poolNext *
          Assn.list (buf + offMeta k) st.marr * Assn.list (buf + offQueue k) st.queue *
          Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offWBuf k) st.wBuf *
          Assn.list (buf + offPow2 k) st.pow2 * Assn.list (buf + offArena k) st.arena *
          Assn.list (buf + offArena k + dictArenaMax k) st.tailPad = st.dynAssn buf k := rfl
      have hback : st.fixedAssn buf * st.dynAssn buf k = (DictMemState.big st).toAssn buf k := rfl
      sep_apply hback_fix; sep_apply hback_dyn; sep_apply hback
      sep_run
      all_goals first
        | (rw [hfast_f]; simp [DictMemState.hdr]; omega)
        | (unfold dictFindEntryVal; simp only [hcond_1, ne_eq, not_false_eq_true, ↓reduceIte]; exact hres)
        | exact ⟨st.scr, hscr_len, rfl⟩
    · have hfast_t : (DictMemState.big st).isFast = true := by
        dsimp only [DictMemState.isFast]; exact decide_eq_true hcond_1
      have hsafe := hfast hcond_1
      sep_step -- skip nop
      sep_step -- k := mem[buf]
      sep_step -- s := mem[buf + 6]
      subst k_1 s; rw [hk_elem, hs_elem]
      have hs_le : dictS k ≤ 2 * k := dictS_le (by unfold K0 at hk; omega)
      have hle_ar := offArena_add_max_le hk
      have h3200_lt : 3200 < 2 ^ w := by
        have : 3200 < dictMemSize k := by unfold dictMemSize K0 at *; omega
        omega
      have h5k_lt : 5 * k < 2 ^ w := by
        have : 5 * k < dictMemSize k := by unfold dictMemSize; omega
        omega
      have h2k1_lt : 2 * k + 1 < 2 ^ w := by
        have : 2 * k + 1 < dictMemSize k := by unfold dictMemSize; omega
        omega
      have h64s : 64 * dictS k < 2 ^ w := by
        have : 64 * dictS k < dictMemSize k := by unfold dictMemSize; omega
        omega
      have h20s : 20 * dictS k < 2 ^ w := by
        have : 20 * dictS k < dictMemSize k := by unfold dictMemSize; omega
        omega
      have hbuf_off : buf + OFF_FIXED ≤ 2 ^ w := by
        have : OFF_FIXED ≤ dictMemSize k := by
          have : OFF_FIXED = 3200 := rfl
          unfold dictMemSize K0 at *; omega
        omega
      have hbuf3200 : buf + 3200 < 2 ^ w := by
        have : 3200 < dictMemSize k := by unfold dictMemSize K0 at *; omega
        omega
      have hbuf_meta : buf + offMeta k < 2 ^ w := by
        have : offMeta k < dictMemSize k := by unfold offArena offMeta dictArenaMax K0 at *; omega
        omega
      have hbuf_qtab : buf + offQTab k < 2 ^ w := by
        have : offQTab k < dictMemSize k := by unfold offArena offQTab dictArenaMax K0 at *; omega
        omega
      have hbuf_arena : buf + offArena k < 2 ^ w := by
        have : offArena k < dictMemSize k := by unfold dictArenaMax K0 at *; omega
        omega
      have he_meta : buf + 3200 + 5 * k = buf + offMeta k := by
        have : OFF_FIXED = 3200 := rfl
        unfold offMeta; omega
      have he_qtab : buf + offMeta k + 64 * dictS k + 2 * k + 1 = buf + offQTab k := by
        unfold offQTab offMeta META_STRIDE; omega
      have he_arena : buf + offQTab k + 20 * dictS k + 2 * k + 1 = buf + offArena k := by
        unfold offArena offQTab dictBQ; omega
      have hbm_64s : buf + offMeta k + 64 * dictS k < 2 ^ w := by omega
      have hbm_64s2k : buf + offMeta k + 64 * dictS k + 2 * k < 2 ^ w := by omega
      have hbq_20s : buf + offQTab k + 20 * dictS k < 2 ^ w := by omega
      have hbq_20s2k : buf + offQTab k + 20 * dictS k + 2 * k < 2 ^ w := by omega
      have hback_fix : Assn.list buf st.hdr * Assn.list (buf + OFF_A1) st.a1s *
          Assn.list (buf + OFF_A2) st.a2s * Assn.list (buf + OFF_P) st.pBuf *
          Assn.list (buf + OFF_MU) st.muBuf * Assn.list (buf + OFF_H) st.hBuf *
          Assn.list (buf + OFF_HQ) st.hqBuf * Assn.list (buf + OFF_WG1) st.wg1Buf *
          Assn.list (buf + OFF_WG2) st.wg2Buf * Assn.list (buf + OFF_WOLDG1) st.woldg1Buf *
          Assn.list (buf + OFF_WOLDG2) st.woldg2Buf * Assn.list (buf + OFF_SCRATCH) st.scr =
          st.fixedAssn buf := rfl
      have hback_dyn : Assn.list (buf + OFF_FIXED) st.pool * Assn.list (buf + offPoolNext k) st.poolNext *
          Assn.list (buf + offMeta k) st.marr * Assn.list (buf + offQueue k) st.queue *
          Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offWBuf k) st.wBuf *
          Assn.list (buf + offPow2 k) st.pow2 * Assn.list (buf + offArena k) st.arena *
          Assn.list (buf + offArena k + dictArenaMax k) st.tailPad = st.dynAssn buf k := rfl
      have hback : st.fixedAssn buf * st.dynAssn buf k = st.toAssn buf k := rfl
      sep_apply hback_fix; sep_apply hback_dyn; sep_apply hback
      sep_step -- pPool
      sep_step -- pMeta
      rw [he_meta] at hpMeta; subst hpMeta
      sep_step -- pQTab
      rw [he_qtab] at hpQTab; subst hpQTab
      sep_step -- pArena
      rw [he_arena] at hpArena; subst hpArena
      sep_step -- res := ffast(...)
      set st' : DictBigState := ({ st with scr := scr' })
      have hst'_wf : st'.WF k := by
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.1, ‹scr'.length = 815›,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      have hback' : st'.toAssn buf k = (DictMemState.big st').toAssn buf k := rfl
      sep_apply hback'
      sep_run
      all_goals first
        | (rw [hfast_t]; simp; omega)
        | (unfold dictFindEntryVal; simp only [hcond_1, ne_eq, not_true_eq_false, ↓reduceIte]; exact hres)
        | exact ⟨scr', ‹scr'.length = 815›, rfl⟩

theorem dictFindEntry_meetsPriv {w : ℕ} {p : Program} {f pscan ffast Kps Kff : ℕ}
    (hp : p.procs[f]? = some (dictFindEntry pscan ffast))
    (hps : MeetsPriv w p pscan ((poolScanSpec w).withCost fun x _ => Kps * (x.2.1 + 1)))
    (hff : MeetsPriv w p ffast ((dictFindFastSpec w).withCost fun _ _ => Kff)) :
    MeetsPriv w p f ((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff + 100 else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1) + 100) :=
  fun isPriv => dictFindEntry_omeets isPriv hp (hps isPriv) (hff isPriv)

theorem dictFindEntry_meets {w : ℕ} {p : Program} {f pscan ffast Kps Kff : ℕ}
    (hp : p.procs[f]? = some (dictFindEntry pscan ffast))
    (hps : Meets w p pscan ((poolScanSpec w).withCost fun x _ => Kps * (x.2.1 + 1)))
    (hff : Meets w p ffast ((dictFindFastSpec w).withCost fun _ _ => Kff)) :
    Meets w p f ((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff + 100 else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1) + 100) :=
  meets_iff_omeets_none.mpr <| dictFindEntry_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hps) (meets_iff_omeets_none.mp hff)

/-- Pure lookup result `(found, val)` on `DictMemState` (given `outVal0` initial output word). -/
def dictLookupRes (ms : DictMemState) (k1 k2 outVal0 : ℕ) : ℕ × ℕ :=
  let e := dictFindEntryVal ms k1 k2
  if e = 0 then (0, outVal0)
  else if ms.pool.getD (4 * (e - 1) + 3) 0 = 0 then (0, outVal0)
  else (1, ms.pool.getD (4 * (e - 1) + 2) 0)

/-- Public dictionary lookup (`O(1)` when `isFast`, `O(poolLen + 1)` otherwise). -/
wram_def dictLookup (fent : ℕ) (buf, k1, k2, outPtr) {
  e := fent(buf, k1, k2)
  if e == 0 {
    return 0
  }
  mode := mem[buf + 2]
  pPool := buf + 32
  if mode {
    pPool := buf + 3200
  }
  e1 := 4 * (e - 1)
  pres := mem[pPool + e1 + 3]
  if pres == 0 {
    return 0
  }
  mem[outPtr] := mem[pPool + e1 + 2]
  return 1
}

def dictLookupSpec (w : ℕ) : Spec (ℕ × DictMemState × ℕ × ℕ × ℕ) where
  pre := fun (k, ms, k1, k2, out0) args =>
    ⨆ (buf : ℕ) (outPtr : ℕ),
      ⌜args = [buf, k1, k2, outPtr] ∧ DictFindReady w k ms ∧
        (dictFindEntryVal ms k1 k2 ≠ 0 → 4 * dictFindEntryVal ms k1 k2 ≤ ms.pool.length)⌝ *
      ms.toAssn buf k * (outPtr ↦ out0)
  post := fun (k, ms, k1, k2, out0) args v =>
    ⨆ (buf : ℕ) (outPtr : ℕ) (ms' : DictMemState) (outVal' : ℕ),
      let r := dictLookupRes ms k1 k2 out0
      ⌜args = [buf, k1, k2, outPtr] ∧ v = r.1 ∧ outVal' = r.2 ∧ ms'.WF k ∧
        match ms, ms' with
        | .small st, .small st' => st' = st
        | .big st, .big st' => ∃ scr', scr'.length = 815 ∧ st' = { st with scr := scr' }
        | _, _ => False⌝ *
      ms'.toAssn buf k * (outPtr ↦ outVal')

private theorem dictLookup_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f fent Kps Kff : ℕ}
    (hp : p.procs[f]? = some (dictLookup fent))
    (hfe : OMeets (Oracle.priv isPriv) w p fent (((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((dictLookupSpec w).withCost fun x _ =>
      (if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100).toOSpec Unit) := by
  sep_enter ⟨k, ms, k1, k2, out0⟩
  have h4w : 4 < 2 ^ w := by
    cases ms with
    | small st => exact h.2.2.2.2.2.2
    | big st => have := h.2.2.2.2.2.2.1; unfold dictMemSize at this; omega
  set c0 := if ms.isFast = true then Kff else Kps * (ms.hdr.getD HDR_POOLLEN 0 + 1)
  sep_step -- e := fent(buf, k1, k2)
  set e0 := dictFindEntryVal ms k1 k2
  sep_step -- if e == 0
  · sep_run
    all_goals first
      | omega
      | (unfold dictLookupRes; rw [show dictFindEntryVal ms k1 k2 = e0 from rfl]; simp only [hcond, ↓reduceIte])
  · have h4e : 4 * e0 ≤ ms.pool.length := h_1 hcond
    sep_step -- skip nop
    cases ms with
    | small st =>
      cases ms' with
      | big _ => exact False.elim ‹False›
      | small st' =>
        subst st'
        dsimp only [DictMemState.pool] at h4e
        obtain ⟨hk1, hk, hwf, _, hmode, _, _⟩ := h
        have hhdr_len : st.hdr.length = 32 := hwf.1
        dsimp only [DictMemState.toAssn, DictSmallState.toAssn, HDR_SIZE]
        sep_words
        have hpool_w : buf + 32 + st.pool.length ≤ 2 ^ w :=
          ‹st.pool ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
        have hmode_get : st.hdr[2]'(by omega) = 0 := by
          rw [← hmode]; unfold HDR_MODE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
        sep_step -- mode
        subst mode; rw [hmode_get]
        sep_step -- pPool := buf + 32
        sep_step -- if mode (auto-selects else)
        sep_step -- skip nop
        sep_step -- e1 := 4 * (e - 1)
        subst e1
        sep_step -- pres := mem[pPool + e1 + 3]
        have hpres_get : st.pool[4 * (e0 - 1) + 3]'(by omega) = st.pool.getD (4 * (e0 - 1) + 3) 0 :=
          (List.getD_eq_getElem st.pool 0 (by omega)).symm
        have hval_get : st.pool[4 * (e0 - 1) + 2]'(by omega) = st.pool.getD (4 * (e0 - 1) + 2) 0 :=
          (List.getD_eq_getElem st.pool 0 (by omega)).symm
        subst pres; rw [hpres_get]
        have hback : Assn.list buf st.hdr * Assn.list (buf + 32) st.pool *
            Assn.list (buf + 32 + 4 * k) st.pad = (DictMemState.small st).toAssn buf k := rfl
        sep_step -- if pres == 0
        · sep_apply hback
          sep_run
          all_goals first
            | omega
            | (unfold dictLookupRes; dsimp only [DictMemState.pool]
               rw [show dictFindEntryVal (.small st) k1 k2 = e0 from rfl]
               simp only [hcond, ‹st.pool.getD (4 * (e0 - 1) + 3) 0 = 0›, ↓reduceIte])
        · sep_step -- skip nop
          sep_step -- mem[outPtr] := mem[pPool + e1 + 2]
          rw [hval_get]
          sep_apply hback
          sep_run
          all_goals first
            | omega
            | (unfold dictLookupRes; dsimp only [DictMemState.pool]
               rw [show dictFindEntryVal (.small st) k1 k2 = e0 from rfl]
               simp only [hcond, ‹st.pool.getD (4 * (e0 - 1) + 3) 0 ≠ 0›, ↓reduceIte])
    | big st =>
      cases ms' with
      | small _ => exact False.elim ‹False›
      | big st' =>
        obtain ⟨scr', hscr'_len, rfl⟩ := ‹∃ scr', _›
        dsimp only [DictMemState.pool] at h4e
        obtain ⟨hk, hwf, _, hmode, _, _, hmem, _⟩ := h
        have hhdr_len : st.hdr.length = 32 := hwf.1
        dsimp only [DictMemState.toAssn, DictBigState.toAssn, DictBigState.fixedAssn,
          DictBigState.dynAssn, OFF_FIXED]
        sep_words
        have hpool_w : buf + 3200 + st.pool.length ≤ 2 ^ w :=
          ‹st.pool ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
        have hmode_get : st.hdr[2]'(by omega) = 1 := by
          rw [← hmode]; unfold HDR_MODE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
        sep_step -- mode
        subst mode; rw [hmode_get]
        sep_step -- pPool := buf + 32
        sep_step -- if mode (auto-selects then)
        sep_step -- pPool := buf + 3200
        sep_step -- e1 := 4 * (e - 1)
        subst e1
        sep_step -- pres := mem[pPool + e1 + 3]
        have hpres_get : st.pool[4 * (e0 - 1) + 3]'(by omega) = st.pool.getD (4 * (e0 - 1) + 3) 0 :=
          (List.getD_eq_getElem st.pool 0 (by omega)).symm
        have hval_get : st.pool[4 * (e0 - 1) + 2]'(by omega) = st.pool.getD (4 * (e0 - 1) + 2) 0 :=
          (List.getD_eq_getElem st.pool 0 (by omega)).symm
        subst pres; rw [hpres_get]
        set st1 : DictBigState := ({ st with scr := scr' })
        have hback_fix : Assn.list buf st.hdr * Assn.list (buf + OFF_A1) st.a1s *
            Assn.list (buf + OFF_A2) st.a2s * Assn.list (buf + OFF_P) st.pBuf *
            Assn.list (buf + OFF_MU) st.muBuf * Assn.list (buf + OFF_H) st.hBuf *
            Assn.list (buf + OFF_HQ) st.hqBuf * Assn.list (buf + OFF_WG1) st.wg1Buf *
            Assn.list (buf + OFF_WG2) st.wg2Buf * Assn.list (buf + OFF_WOLDG1) st.woldg1Buf *
            Assn.list (buf + OFF_WOLDG2) st.woldg2Buf * Assn.list (buf + OFF_SCRATCH) scr' =
            st1.fixedAssn buf := rfl
        have hback_dyn : Assn.list (buf + 3200) st.pool * Assn.list (buf + offPoolNext k) st.poolNext *
            Assn.list (buf + offMeta k) st.marr * Assn.list (buf + offQueue k) st.queue *
            Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offWBuf k) st.wBuf *
            Assn.list (buf + offPow2 k) st.pow2 * Assn.list (buf + offArena k) st.arena *
            Assn.list (buf + offArena k + dictArenaMax k) st.tailPad = st1.dynAssn buf k := rfl
        have hback : st1.fixedAssn buf * st1.dynAssn buf k = (DictMemState.big st1).toAssn buf k := rfl
        sep_step -- if pres == 0
        · sep_apply hback_fix; sep_apply hback_dyn; sep_apply hback
          sep_run
          all_goals first
            | omega
            | (unfold dictLookupRes; dsimp only [DictMemState.pool]
               rw [show dictFindEntryVal (.big st) k1 k2 = e0 from rfl]
               simp only [hcond, ‹st.pool.getD (4 * (e0 - 1) + 3) 0 = 0›, ↓reduceIte])
        · sep_step -- skip nop
          sep_step -- mem[outPtr] := mem[pPool + e1 + 2]
          rw [hval_get]
          sep_apply hback_fix; sep_apply hback_dyn; sep_apply hback
          sep_run
          all_goals first
            | omega
            | (unfold dictLookupRes; dsimp only [DictMemState.pool]
               rw [show dictFindEntryVal (.big st) k1 k2 = e0 from rfl]
               simp only [hcond, ‹st.pool.getD (4 * (e0 - 1) + 3) 0 ≠ 0›, ↓reduceIte])

theorem dictLookup_meetsPriv {w : ℕ} {p : Program} {f fent Kps Kff : ℕ}
    (hp : p.procs[f]? = some (dictLookup fent))
    (hfe : MeetsPriv w p fent ((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1))) :
    MeetsPriv w p f ((dictLookupSpec w).withCost fun x _ =>
      (if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100) :=
  fun isPriv => dictLookup_omeets isPriv hp (hfe isPriv)

theorem dictLookup_meets {w : ℕ} {p : Program} {f fent Kps Kff : ℕ}
    (hp : p.procs[f]? = some (dictLookup fent))
    (hfe : Meets w p fent ((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1))) :
    Meets w p f ((dictLookupSpec w).withCost fun x _ =>
      (if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100) :=
  meets_iff_omeets_none.mpr <| dictLookup_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hfe)

/-- Pure pool update performed by `dictDelete`: clears `present` bit of found entry `e`. -/
def dictDeletePool (ms : DictMemState) (k1 k2 : ℕ) : List ℕ :=
  let e := dictFindEntryVal ms k1 k2
  if e = 0 then ms.pool else ms.pool.set (4 * (e - 1) + 3) 0

/-- Public dictionary deletion (`O(1)` when `isFast`, `O(poolLen + 1)` otherwise). -/
wram_def dictDelete (fent : ℕ) (buf, k1, k2) {
  e := fent(buf, k1, k2)
  if e {
    mode := mem[buf + 2]
    pPool := buf + 32
    if mode {
      pPool := buf + 3200
    }
    e1 := 4 * (e - 1)
    mem[pPool + e1 + 3] := 0
  }
  return 0
}

def dictDeleteSpec (w : ℕ) : Spec (ℕ × DictMemState × ℕ × ℕ) where
  pre := fun (k, ms, k1, k2) args =>
    ⨆ (buf : ℕ),
      ⌜args = [buf, k1, k2] ∧ DictFindReady w k ms ∧
        (dictFindEntryVal ms k1 k2 ≠ 0 → 4 * dictFindEntryVal ms k1 k2 ≤ ms.pool.length)⌝ *
      ms.toAssn buf k
  post := fun (k, ms, k1, k2) args v =>
    ⨆ (buf : ℕ) (ms' : DictMemState),
      ⌜args = [buf, k1, k2] ∧ v = 0 ∧ ms'.WF k ∧
        match ms, ms' with
        | .small st, .small st' => st' = { st with pool := dictDeletePool (.small st) k1 k2 }
        | .big st, .big st' =>
            ∃ scr', scr'.length = 815 ∧
              st' = { st with pool := dictDeletePool (.big st) k1 k2, scr := scr' }
        | _, _ => False⌝ *
      ms'.toAssn buf k

private theorem dictDelete_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f fent Kps Kff : ℕ}
    (hp : p.procs[f]? = some (dictDelete fent))
    (hfe : OMeets (Oracle.priv isPriv) w p fent (((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((dictDeleteSpec w).withCost fun x _ =>
      (if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90).toOSpec Unit) := by
  sep_enter ⟨k, ms, k1, k2⟩
  have h4w : 4 < 2 ^ w := by
    cases ms with
    | small st => exact h.2.2.2.2.2.2
    | big st => have := h.2.2.2.2.2.2.1; unfold dictMemSize at this; omega
  sep_step -- e := fent(buf, k1, k2)
  set e0 := dictFindEntryVal ms k1 k2
  sep_step -- if e
  · have h4e : 4 * e0 ≤ ms.pool.length := h_1 hcond
    cases ms with
    | small st =>
      cases ms' with
      | big _ => exact False.elim ‹False›
      | small st' =>
        subst st'
        dsimp only [DictMemState.pool] at h4e
        obtain ⟨hk1, hk, hwf, _, hmode, _, _⟩ := h
        have hhdr_len : st.hdr.length = 32 := hwf.1
        dsimp only [DictMemState.toAssn, DictSmallState.toAssn, HDR_SIZE]
        sep_words
        have hpool_w : buf + 32 + st.pool.length ≤ 2 ^ w :=
          ‹st.pool ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
        have hmode_get : st.hdr[2]'(by omega) = 0 := by
          rw [← hmode]; unfold HDR_MODE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
        sep_step; sep_step -- mode
        subst mode; rw [hmode_get]
        sep_step; sep_step -- pPool := buf + 32
        sep_step; sep_step -- if mode (auto-selects else)
        sep_step -- skip nop
        sep_step; sep_step -- e1
        subst e1
        sep_step -- mem[pPool + e1 + 3] := 0
        set st1 : DictSmallState := ({ st with pool := st.pool.set (4 * (e0 - 1) + 3) 0 })
        have hst1_wf : st1.WF k := ⟨hwf.1, by simp [st1, hwf.2.1], hwf.2.2⟩
        have hback : Assn.list buf st.hdr * Assn.list (buf + 32) st1.pool *
            Assn.list (buf + 32 + 4 * k) st.pad = (DictMemState.small st1).toAssn buf k := rfl
        sep_apply hback
        sep_run
        all_goals first
          | omega
          | (dsimp only [st1, dictDeletePool, DictMemState.pool]
             rw [show dictFindEntryVal (.small st) k1 k2 = e0 from rfl]
             simp only [hcond, ↓reduceIte])
    | big st =>
      cases ms' with
      | small _ => exact False.elim ‹False›
      | big st' =>
        obtain ⟨scr', hscr'_len, rfl⟩ := ‹∃ scr', _›
        dsimp only [DictMemState.pool] at h4e
        obtain ⟨hk, hwf, _, hmode, _, _, hmem, _⟩ := h
        have hhdr_len : st.hdr.length = 32 := hwf.1
        dsimp only [DictMemState.toAssn, DictBigState.toAssn, DictBigState.fixedAssn,
          DictBigState.dynAssn, OFF_FIXED]
        sep_words
        have hpool_w : buf + 3200 + st.pool.length ≤ 2 ^ w :=
          ‹st.pool ≠ [] → _› (List.ne_nil_of_length_pos (by omega))
        have hmode_get : st.hdr[2]'(by omega) = 1 := by
          rw [← hmode]; unfold HDR_MODE; exact (List.getD_eq_getElem st.hdr 0 (by omega)).symm
        sep_step; sep_step -- mode
        subst mode; rw [hmode_get]
        sep_step; sep_step -- pPool := buf + 32
        sep_step; sep_step -- if mode (auto-selects then)
        sep_step; sep_step -- pPool := buf + 3200
        sep_step; sep_step -- e1
        subst e1
        sep_step -- mem[pPool + e1 + 3] := 0
        set st1 : DictBigState := ({ st with pool := st.pool.set (4 * (e0 - 1) + 3) 0, scr := scr' })
        have hst1_wf : st1.WF k := by
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.1, hscr'_len,
            by simp [st1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1],
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        have hback_fix : Assn.list buf st.hdr * Assn.list (buf + OFF_A1) st.a1s *
            Assn.list (buf + OFF_A2) st.a2s * Assn.list (buf + OFF_P) st.pBuf *
            Assn.list (buf + OFF_MU) st.muBuf * Assn.list (buf + OFF_H) st.hBuf *
            Assn.list (buf + OFF_HQ) st.hqBuf * Assn.list (buf + OFF_WG1) st.wg1Buf *
            Assn.list (buf + OFF_WG2) st.wg2Buf * Assn.list (buf + OFF_WOLDG1) st.woldg1Buf *
            Assn.list (buf + OFF_WOLDG2) st.woldg2Buf * Assn.list (buf + OFF_SCRATCH) scr' =
            st1.fixedAssn buf := rfl
        have hback_dyn : Assn.list (buf + 3200) st1.pool * Assn.list (buf + offPoolNext k) st.poolNext *
            Assn.list (buf + offMeta k) st.marr * Assn.list (buf + offQueue k) st.queue *
            Assn.list (buf + offQTab k) st.qtab * Assn.list (buf + offWBuf k) st.wBuf *
            Assn.list (buf + offPow2 k) st.pow2 * Assn.list (buf + offArena k) st.arena *
            Assn.list (buf + offArena k + dictArenaMax k) st.tailPad = st1.dynAssn buf k := rfl
        have hback : st1.fixedAssn buf * st1.dynAssn buf k = (DictMemState.big st1).toAssn buf k := rfl
        sep_apply hback_fix; sep_apply hback_dyn; sep_apply hback
        generalize (if (DictMemState.big st).isFast = true then Kff
          else Kps * ((DictMemState.big st).hdr.getD HDR_POOLLEN 0 + 1)) = cost0
        have hpost :
            Assn.credits ((cost0 + 90 : ℕ) - (cost0 : ℤ) - 46) *
              (DictMemState.big st1).toAssn buf k ≤
            (⨆ (buf_1 : ℕ), ⨆ (ms' : DictMemState),
              ⌜[buf, k1, k2] = [buf_1, k1, k2] ∧ 0 = 0 ∧ ms'.WF k ∧
              match DictMemState.big st, ms' with
              | DictMemState.small st, DictMemState.small st' =>
                  st' = { st with pool := dictDeletePool (.small st) k1 k2 }
              | DictMemState.big st, DictMemState.big st' => ∃ scr', scr'.length = 815 ∧
                  st' = { st with pool := dictDeletePool (.big st) k1 k2, scr := scr' }
              | _, _ => False⌝ * ms'.toAssn buf_1 k) * Assn.gc := by
          rw [mul_comm (Assn.credits _)]
          refine Assn.mul_le_mul_of_le ?_ (Assn.credits_le_gc (by omega))
          refine Assn.le_iSup_of buf (Assn.le_iSup_of (.big st1) (Assn.le_pure_mul ?_ le_rfl))
          exact ⟨rfl, rfl, ⟨hk, hst1_wf⟩, ⟨scr', hscr'_len, by
            dsimp only [st1, dictDeletePool, DictMemState.pool]
            rw [show dictFindEntryVal (.big st) k1 k2 = e0 from rfl]
            simp only [hcond, ↓reduceIte]⟩⟩
        exact fun i c hi => by
          rw [mul_assoc]
          exact Assn.pure_mul_apply.mpr ⟨Subsingleton.elim _ _,
            hpost i c (by simpa [List.prod_cons, List.prod_nil, mul_one] using hi)⟩
  · sep_run
    all_goals first
      | omega
      | (cases ms <;> cases ms' <;> try exact ‹False›
         · subst ‹_ = _›; dsimp only [dictDeletePool, DictMemState.pool]
           rw [show dictFindEntryVal _ k1 k2 = e0 from rfl]; simp only [hcond, ↓reduceIte]
         · obtain ⟨scr', hlen, rfl⟩ := ‹∃ scr', _›
           exact ⟨scr', hlen, (by
             dsimp only [dictDeletePool, DictMemState.pool]
             rw [show dictFindEntryVal _ k1 k2 = e0 from rfl]; simp only [hcond, ↓reduceIte])⟩)

theorem dictDelete_meetsPriv {w : ℕ} {p : Program} {f fent Kps Kff : ℕ}
    (hp : p.procs[f]? = some (dictDelete fent))
    (hfe : MeetsPriv w p fent ((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1))) :
    MeetsPriv w p f ((dictDeleteSpec w).withCost fun x _ =>
      (if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90) :=
  fun isPriv => dictDelete_omeets isPriv hp (hfe isPriv)

theorem dictDelete_meets {w : ℕ} {p : Program} {f fent Kps Kff : ℕ}
    (hp : p.procs[f]? = some (dictDelete fent))
    (hfe : Meets w p fent ((dictFindEntrySpec w).withCost fun x _ =>
      if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1))) :
    Meets w p f ((dictDeleteSpec w).withCost fun x _ =>
      (if x.2.1.isFast then Kff else Kps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90) :=
  meets_iff_omeets_none.mpr <| dictDelete_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hfe)

/-- Module packaging creation, lookup, and deletion procedures (callers before callees). -/
def dictOps1Mod : Module String :=
  ⟨[("dictCreate", fun idx => dictCreate (idx "dictCreateBig")),
    ("dictCreateBig", fun idx => dictCreateBig (idx "initMathParams") (idx "dictDrawA1A2")
      (idx "findPrime") (idx "samplePolyCoeffs")),
    ("dictDrawA1A2", fun idx => dictDrawA1A2 (idx "randBits")),
    ("dictLookup", fun idx => dictLookup (idx "dictFindEntry")),
    ("dictDelete", fun idx => dictDelete (idx "dictFindEntry")),
    ("dictFindEntry", fun idx => dictFindEntry (idx "poolScan") (idx "dictFindFast")),
    ("dictFindFast", fun idx => dictFindFast (idx "evalKeyZ") (idx "evalPolyBucket")
      (idx "secLookup") (idx "qTabLookup"))]⟩

end Vizing.Dict
