module

public import Vizing.Sec3Prog.BipColorBaseUpdate
public import Vizing.Sec3Prog.Alg1ModelBridge

/-!
# Helper procedures for Algorithm 1's `for` loop on `bipBase` and `PathUF`

Implements and verifies the four helper procedures composed by `alg1ForLoop`
(`Vizing/Sec3Prog/Alg1ForLoop.lean`):

* `alg1ForPrepAB`: copies the `α`- and `β`-color classes from `bipBase` into `eIds[0..kAB-1]`,
  fills `bitBase[0..kAB-1]` (`0` for `α`, `1` for `β`), and appends `phiBase[0..kPhi-1]` into
  `eIds[kAB..K-1]`, in `O(kAB + kPhi + 1)` steps.
* `alg1ForFillEnds`: reads endpoints `(uArr[eIds[i]], vArr[eIds[i]])` for `i < K` directly from
  `bipBase` into `(eu, ev)` in `O(K + 1)` steps.
* `alg1ForWriteBack`: two-pass write-back of `PathUF` output colors `out[0..K-1]` into `bipBase`
  via `bipBaseSetColor` (Pass 1 uncolors all `K` tracked edges, Pass 2 writes new colors and
  appends newly colored `Φ`-edges to `outSBase`), in `O(K + 1)` steps.
* `alg1ForClearAux`: zeroes `eIds, eu, ev, outBase` (`K` words each) and `bitBase` (`kAB` words)
  back to `Assn.free` in `O(K + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Helper lemma for splitting `Assn.free` -/

theorem free_split {a k n : ℕ} (hk : k ≤ n) :
    Assn.free a n = Assn.free a k * Assn.free (a + k) (n - k) := by
  simp only [Assn.free]
  conv_lhs => rw [show n = k + (n - k) by omega, List.replicate_add]
  rw [Assn.list_append, List.length_replicate]

/-! ### 1. `alg1ForPrepAB`: copy `α, β` classes, fill `abBits`, append `Φ` -/

wram_def alg1ForPrepAB (fCCC : ℕ) (bh, α, β, phiBase, kPhi, eIds, bitBase) {
  kA := fCCC(bh, α, eIds)
  kB := fCCC(bh, β, eIds + kA)
  for i in 0 .. kB {
    mem[bitBase + (kA + i)] := 1
  }
  kAB := kA + kB
  for j in 0 .. kPhi {
    mem[eIds + (kAB + j)] := mem[phiBase + j]
  }
  return kAB
}

structure Alg1ForPrepABData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ : Fin cfg.m → Option ℕ
  α : ℕ
  β : ℕ
  phiL : List ℕ
  Φ : Finset (Fin cfg.m)

def alg1ForPrepABSpec : Spec Alg1ForPrepABData where
  pre D args := ⨆ (bh : ℕ) (phiBase : ℕ) (eIds : ℕ) (bitBase : ℕ),
    ⌜args = [bh, D.α, D.β, phiBase, D.phiL.length, eIds, bitBase] ∧
      D.α ∈ Finset.Icc 1 D.cfg.Δ ∧ D.β ∈ Finset.Icc 1 D.cfg.Δ ∧ D.α ≠ D.β ∧
      D.phiL.Nodup ∧ (∀ e ∈ D.phiL, ∃ he : e < D.cfg.m, ⟨e, he⟩ ∈ D.Φ ∧ D.χ ⟨e, he⟩ = none) ∧
      (∀ e ∈ D.Φ, e.1 ∈ D.phiL)⌝ *
    bipBase bh D.cfg D.G D.χ *
    Assn.list phiBase D.phiL *
    Assn.free eIds (D.cfg.m + 1) *
    Assn.free bitBase D.cfg.m
  post D args kAB := ⨆ (bh : ℕ) (phiBase : ℕ) (eIds : ℕ) (bitBase : ℕ)
      (eList : List ℕ) (abBits : List ℕ),
    ⌜args = [bh, D.α, D.β, phiBase, D.phiL.length, eIds, bitBase] ∧
      kAB = D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β ∧
      kAB + D.phiL.length ≤ D.cfg.m ∧
      eList.length = kAB + D.phiL.length ∧ eList.Nodup ∧
      (∀ e ∈ eList, e < D.cfg.m) ∧
      abBits.length = kAB ∧
      (∀ i, i < kAB → abBits.getD i 0 < 2 ∧
        ∃ he : eList.getD i 0 < D.cfg.m,
          D.χ ⟨eList.getD i 0, he⟩ = some (colorOfBit D.α D.β (abBits.getD i 0))) ∧
      (∀ e : Fin D.cfg.m, D.χ e = some D.α ∨ D.χ e = some D.β →
        ∃ i < kAB, eList.getD i 0 = e.1) ∧
      (∀ j, j < D.phiL.length → ∃ he : eList.getD (kAB + j) 0 < D.cfg.m,
        ⟨eList.getD (kAB + j) 0, he⟩ ∈ D.Φ) ∧
      (∀ e ∈ D.Φ, ∃ j < D.phiL.length, eList.getD (kAB + j) 0 = e.1)⌝ *
    bipBase bh D.cfg D.G D.χ *
    Assn.list phiBase D.phiL *
    Assn.list eIds eList *
    Assn.free (eIds + eList.length) (D.cfg.m + 1 - eList.length) *
    Assn.list bitBase abBits *
    Assn.free (bitBase + kAB) (D.cfg.m - kAB)

private theorem card_disj_ab_phi_le_m {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} {α β : ℕ} {Φ : Finset (Fin m)}
    (hαβ : α ≠ β) (hphi_none : ∀ e ∈ Φ, χ e = none) :
    G.colorCount χ α + G.colorCount χ β + Φ.card ≤ m := by
  have hd_ab : Disjoint (G.colorClass χ α) (G.colorClass χ β) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have c1 := (mem_colorClass.mp h1).2
    have c2 := (mem_colorClass.mp h2).2
    exact hαβ (Option.some.inj (c1.symm.trans c2))
  have hd_phi : Disjoint (G.colorClass χ α ∪ G.colorClass χ β) Φ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hn := hphi_none e h2
    rcases Finset.mem_union.mp h1 with ha | hb
    · rw [(mem_colorClass.mp ha).2] at hn; simp at hn
    · rw [(mem_colorClass.mp hb).2] at hn; simp at hn
  have hcard := Finset.card_union_of_disjoint hd_phi
  rw [Finset.card_union_of_disjoint hd_ab] at hcard
  have hle : ((G.colorClass χ α ∪ G.colorClass χ β) ∪ Φ).card ≤ (Finset.univ : Finset (Fin m)).card :=
    Finset.card_le_univ _
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  unfold EdgeGraph.colorCount
  omega

theorem alg1ForPrepAB_meets {w : ℕ} {p : Program} {f fCCC : ℕ} {K_ccc : ℕ}
    (hp : p.procs[f]? = some (alg1ForPrepAB fCCC))
    (hCCC : Meets w p fCCC (bipBaseColorClassCopySpec.withCost fun x _ =>
      K_ccc * (x.2.1.colorCount x.2.2.1 x.2.2.2.1 + 1))) :
    Meets w p f (alg1ForPrepABSpec.withCost fun D _ =>
      (K_ccc + 80) * (D.G.colorCount D.χ D.α + D.G.colorCount D.χ D.β + D.phiL.length + 2) + 120) := by
  sep_enter D with hα hβ hαβ hphiNd hphiMem hphiSurj
  have heIds_m : Assn.free eIds (D.cfg.m + 1) = Assn.list eIds (List.replicate (D.cfg.m + 1) 0) := rfl
  sep_apply heIds_m.le
  sep_words
  have hphi_none : ∀ e ∈ D.Φ, D.χ e = none := fun e he => by
    obtain ⟨he', _, hnone⟩ := hphiMem e.1 (hphiSurj e he)
    exact hnone
  have hphiL_card : D.phiL.length = D.Φ.card := by
    have hset : D.Φ = D.phiL.attach.toFinset.image fun x =>
        (⟨x.1, (hphiMem x.1 x.2).choose⟩ : Fin D.cfg.m) := by
      ext e
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_attach, true_and, Subtype.exists]
      constructor
      · intro he; exact ⟨e.1, hphiSurj e he, Fin.eta e _⟩
      · rintro ⟨a, ha, rfl⟩; exact (hphiMem a ha).choose_spec.1
    rw [hset, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (congrArg Fin.val hab)),
      List.toFinset_card_of_nodup (List.nodup_attach.mpr hphiNd), List.length_attach]
  set kA_m := D.G.colorCount D.χ D.α
  set kB_m := D.G.colorCount D.χ D.β
  have htot_le : kA_m + kB_m + D.phiL.length ≤ D.cfg.m := by
    rw [hphiL_card]
    exact card_disj_ab_phi_le_m hαβ hphi_none
  -- Call 1: copy α-class into eIds
  sep_step from (⟨D.cfg, D.G, D.χ, D.α, List.replicate (D.cfg.m + 1) 0⟩ :
    Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × ℕ × List ℕ)
  set esA := es
  have hA_len : esA.length = kA_m := h_1
  have hA_nd : esA.Nodup := h_2
  have hA_mem : ∀ e ∈ esA, ∃ he : e < D.cfg.m, D.χ ⟨e, he⟩ = some D.α := h_3
  have hA_surj : ∀ e : Fin D.cfg.m, D.χ e = some D.α → e.1 ∈ esA := h_4
  have hsplitA : Assn.list eIds (esA ++ (List.replicate (D.cfg.m + 1) 0).drop kA_m) =
      Assn.list eIds esA * Assn.list (eIds + kA_m) (List.replicate (D.cfg.m + 1 - kA_m) 0) := by
    rw [Assn.list_append, hA_len, List.drop_replicate]
  sep_apply hsplitA.le
  -- Call 2: copy β-class into `eIds + kA_m`
  have heIds_kA : eIds + kA < 2 ^ w := by
    have h1 := hwords_10 (by simp)
    simp only [List.length_replicate] at h1
    wr_omega
  sep_step from (⟨D.cfg, D.G, D.χ, D.β, List.replicate (D.cfg.m + 1 - kA_m) 0⟩ :
    Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × ℕ × List ℕ)
  set esB := es_1
  have hB_len : esB.length = kB_m := h_5
  have hB_nd : esB.Nodup := h_6
  have hB_mem : ∀ e ∈ esB, ∃ he : e < D.cfg.m, D.χ ⟨e, he⟩ = some D.β := h_7
  have hB_surj : ∀ e : Fin D.cfg.m, D.χ e = some D.β → e.1 ∈ esB := h_8
  have hsplitB : Assn.list (eIds + kA_m) (esB ++ (List.replicate (D.cfg.m + 1 - kA_m) 0).drop kB_m) =
      Assn.list (eIds + kA_m) esB *
      Assn.list (eIds + kA_m + kB_m) (List.replicate (D.cfg.m + 1 - kA_m - kB_m) 0) := by
    rw [Assn.list_append, hB_len, List.drop_replicate]
  sep_apply hsplitB.le
  -- Split `bitBase` at `kA_m + kB_m` and fill `bitBase[kA_m .. kA_m + kB_m - 1]` with `1`
  set abBits := List.replicate kA_m 0 ++ List.replicate kB_m 1
  set abZero := List.replicate (kA_m + kB_m) 0
  have hbit_split : Assn.free bitBase D.cfg.m =
      Assn.list bitBase (abBits.take kA_m ++ abZero.drop kA_m) *
      Assn.free (bitBase + (kA_m + kB_m)) (D.cfg.m - (kA_m + kB_m)) := by
    rw [free_split (by omega : kA_m + kB_m ≤ D.cfg.m), Assn.free]
    have hbit0 : List.replicate (kA_m + kB_m) 0 = abBits.take kA_m ++ abZero.drop kA_m := by
      simp only [abBits, abZero,
        List.take_append_of_le_length (by simp : kA_m ≤ (List.replicate kA_m 0).length),
        List.take_replicate, Nat.min_self, List.drop_replicate, ← List.replicate_add]
      congr 1; omega
    rw [hbit0]
  sep_apply hbit_split.le
  sep_for fun i =>
    ⟨[bh, D.α, D.β, phiBase, D.phiL.length, eIds, bitBase, kA_m, kB_m, i, 0, 0], i ≤ kB_m,
      35 * (kB_m - i) + 55 * D.phiL.length + 50,
      [bipBase bh D.cfg D.G D.χ, Assn.list phiBase D.phiL,
       Assn.list eIds esA, Assn.list (eIds + kA_m) esB,
       Assn.list (eIds + kA_m + kB_m) (List.replicate (D.cfg.m + 1 - kA_m - kB_m) 0),
       Assn.list bitBase (abBits.take (kA_m + i) ++ abZero.drop (kA_m + i)),
       Assn.free (bitBase + (kA_m + kB_m)) (D.cfg.m - (kA_m + kB_m))]⟩
  · have hget1 : abBits[kA_m + i]'(by simp [abBits]; omega) = 1 := by
      simp only [abBits]
      rw [List.getElem_append_right (by simp)]
      simp
    have hlen_bit : (abBits.take (kA_m + i) ++ abZero.drop (kA_m + i)).length = kA_m + kB_m := by
      simp [abBits, abZero]; omega
    sep_run
    simpa [show kA_m + i + 1 = kA_m + (i + 1) by omega] using
      set_take_append_drop (i := kA_m + i) (P := abBits) (Y := abZero)
        (by simp [abBits]; omega) (by simp [abBits, abZero]) hget1
  · -- Append `phiL` into `eIds + (kA_m + kB_m)`
    sep_step
    have hrem_split : Assn.list (eIds + kA_m + kB_m) (List.replicate (D.cfg.m + 1 - kA_m - kB_m) 0) =
        Assn.list (eIds + (kA_m + kB_m)) (List.replicate D.phiL.length 0) *
        Assn.free (eIds + (kA_m + kB_m + D.phiL.length)) (D.cfg.m + 1 - (kA_m + kB_m + D.phiL.length)) := by
      have heq : D.cfg.m + 1 - kA_m - kB_m = D.phiL.length + (D.cfg.m + 1 - (kA_m + kB_m + D.phiL.length)) := by omega
      rw [heq, List.replicate_add, Assn.list_append, List.length_replicate, Assn.free]
      congr 1 <;> congr 1 <;> omega
    sep_apply hrem_split.le
    have hbit_done : abBits.take (kA_m + kB) ++ abZero.drop (kA_m + kB) = abBits := by
      have hkB_eq : kB = kB_m := by omega
      rw [hkB_eq]
      exact take_append_drop_eq (by simp [abBits]) (by simp [abZero])
    rw [hbit_done]
    sep_for fun j =>
      ⟨[bh, D.α, D.β, phiBase, D.phiL.length, eIds, bitBase, kA_m, kB_m, kB, kA_m + kB_m, j],
        j ≤ D.phiL.length, 40 * (D.phiL.length - j) + 20,
        [bipBase bh D.cfg D.G D.χ, Assn.list phiBase D.phiL,
         Assn.list eIds esA, Assn.list (eIds + kA_m) esB,
         Assn.list (eIds + (kA_m + kB_m)) (D.phiL.take j ++ (List.replicate D.phiL.length 0).drop j),
         Assn.free (eIds + (kA_m + kB_m + D.phiL.length)) (D.cfg.m + 1 - (kA_m + kB_m + D.phiL.length)),
         Assn.list bitBase abBits,
         Assn.free (bitBase + (kA_m + kB_m)) (D.cfg.m - (kA_m + kB_m))]⟩
    · have hlen_phi : (D.phiL.take j ++ (List.replicate D.phiL.length 0).drop j).length = D.phiL.length := by
        simp; omega
      sep_run
      exact set_take_append_drop hhi (by simp) rfl
    · have htake_full : D.phiL.take D.phiL.length ++ (List.replicate D.phiL.length 0).drop D.phiL.length = D.phiL := by
        simp
      rw [htake_full]
      set eList := esA ++ esB ++ D.phiL
      have hjoin : Assn.list eIds esA * Assn.list (eIds + kA_m) esB *
          Assn.list (eIds + (kA_m + kB_m)) D.phiL =
          Assn.list eIds eList := by
        simp only [eList]
        rw [Assn.list_append, Assn.list_append, List.length_append, hA_len, hB_len]
      have heList_len : eList.length = kA_m + kB_m + D.phiL.length := by
        simp [eList, hA_len, hB_len]; omega
      have habBits_len : abBits.length = kA_m + kB_m := by
        simp [abBits]
      have heList_nd : eList.Nodup := by
        rw [List.nodup_append]
        refine ⟨?_, hphiNd, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hA_nd, hB_nd, fun x hxA y hyB hxy => ?_⟩
          subst hxy
          obtain ⟨_, hx_α⟩ := hA_mem x hxA
          obtain ⟨_, hx_β⟩ := hB_mem x hyB
          exact hαβ (Option.some.inj (hx_α.symm.trans hx_β))
        · intro x hxAB y hyP hxy
          subst hxy
          obtain ⟨_, _, hx_none⟩ := hphiMem x hyP
          rcases List.mem_append.mp hxAB with hxA | hxB
          · obtain ⟨_, hx_α⟩ := hA_mem x hxA
            rw [hx_α] at hx_none; simp at hx_none
          · obtain ⟨_, hx_β⟩ := hB_mem x hxB
            rw [hx_β] at hx_none; simp at hx_none
      sep_apply hjoin.le
      rw [← heList_len]
      sep_run
      · intro e he
        rcases List.mem_append.mp he with heAB | heP
        · rcases List.mem_append.mp heAB with heA | heB
          · exact (hA_mem e heA).1
          · exact (hB_mem e heB).1
        · exact (hphiMem e heP).1
      · intro i hi
        by_cases hiA : i < kA_m
        · have hb0 : abBits.getD i 0 = 0 := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            simp only [abBits]
            rw [List.getElem_append_left (by simp; omega)]
            simp
          have he_eq : eList.getD i 0 = esA[i]'(by omega) := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            simp only [eList]
            rw [List.getElem_append_left (by simp [hA_len, hB_len]; omega),
              List.getElem_append_left (by omega)]
          obtain ⟨he_lt, he_α⟩ := hA_mem _ (List.getElem_mem (by omega : i < esA.length))
          rw [hb0, he_eq]
          exact ⟨by omega, he_lt, by simpa [colorOfBit] using he_α⟩
        · have hb1 : abBits.getD i 0 = 1 := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            simp only [abBits]
            rw [List.getElem_append_right (by simp; omega)]
            simp
          have he_eq : eList.getD i 0 = esB[i - kA_m]'(by omega) := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            simp only [eList]
            rw [List.getElem_append_left (by simp [hA_len, hB_len]; omega),
              List.getElem_append_right (by omega)]
            simp [hA_len]
          obtain ⟨he_lt, he_β⟩ := hB_mem _ (List.getElem_mem (by omega : i - kA_m < esB.length))
          rw [hb1, he_eq]
          exact ⟨by omega, he_lt, by simpa [colorOfBit] using he_β⟩
      · intro e hcol
        rcases hcol with hαe | hβe
        · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hA_surj e hαe)
          refine ⟨i, by omega, ?_⟩
          rw [List.getD_eq_getElem _ _ (by omega)]
          simp only [eList]
          rw [List.getElem_append_left (by simp [hA_len, hB_len]; omega),
            List.getElem_append_left (by omega)]
          exact heq
        · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hB_surj e hβe)
          refine ⟨kA_m + i, by omega, ?_⟩
          rw [List.getD_eq_getElem _ _ (by omega)]
          simp only [eList]
          rw [List.getElem_append_left (by simp [hA_len, hB_len]; omega),
            List.getElem_append_right (by omega)]
          simpa [hA_len] using heq
      · intro j hj
        have he_eq : eList.getD (kA_m + kB_m + j) 0 = D.phiL[j]'hj := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          simp only [eList]
          rw [List.getElem_append_right (by simp [hA_len, hB_len])]
          simp [hA_len, hB_len]
        rw [he_eq]
        obtain ⟨he_lt, hmem, _⟩ := hphiMem _ (List.getElem_mem hj)
        exact ⟨he_lt, hmem⟩
      · intro e heΦ
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp (hphiSurj e heΦ)
        refine ⟨j, hj, ?_⟩
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp only [eList]
        rw [List.getElem_append_right (by simp [hA_len, hB_len])]
        simpa [hA_len, hB_len] using heq
  · simp only [Nat.sub_zero, hkB, kA_m, kB_m]
    push_cast
    nlinarith

/-! ### 2. `alg1ForFillEnds`: gather endpoints `(eu, ev)` of `K` tracked edges from `bipBase` -/

wram_def alg1ForFillEnds (bh, eIds, K, euBase, evBase) {
  uBase := mem[bh + 3]
  vBase := mem[bh + 4]
  for i in 0 .. K {
    e := mem[eIds + i]
    mem[euBase + i] := mem[uBase + e]
    mem[evBase + i] := mem[vBase + e]
  }
  return 0
}

def alg1ForFillEndsSpec :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × List ℕ) where
  pre := fun ⟨cfg, G, χ, eList⟩ args => ⨆ (bh : ℕ) (eIds : ℕ) (euBase : ℕ) (evBase : ℕ),
    ⌜args = [bh, eIds, eList.length, euBase, evBase] ∧
      (∀ e ∈ eList, e < cfg.m)⌝ *
    bipBase bh cfg G χ *
    Assn.list eIds eList *
    Assn.free euBase eList.length *
    Assn.free evBase eList.length
  post := fun ⟨cfg, G, χ, eList⟩ args v => ⨆ (bh : ℕ) (eIds : ℕ) (euBase : ℕ) (evBase : ℕ)
      (eu : List ℕ) (ev : List ℕ),
    ⌜args = [bh, eIds, eList.length, euBase, evBase] ∧ v = 0 ∧
      eu.length = eList.length ∧ ev.length = eList.length ∧
      (∀ i, i < eList.length → ∃ hu : eu.getD i 0 < cfg.n, ∃ hv : ev.getD i 0 < cfg.n,
        ∃ he : eList.getD i 0 < cfg.m,
          G.ends ⟨eList.getD i 0, he⟩ = s(⟨eu.getD i 0, hu⟩, ⟨ev.getD i 0, hv⟩))⌝ *
    bipBase bh cfg G χ *
    Assn.list eIds eList *
    Assn.list euBase eu *
    Assn.list evBase ev

theorem alg1ForFillEnds_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some alg1ForFillEnds) :
    Meets w p f (alg1ForFillEndsSpec.withCost fun x _ => 55 * x.2.2.2.length + 35) := by
  sep_enter ⟨cfg, G, χ, eList⟩ with heLt
  sep_words
  sep_apply bipBase_eq bh cfg G χ
  have huL := h.graphRep.uArr_len
  have hvL := h.graphRep.vArr_len
  set K := eList.length
  set euTgt := eList.map fun e => uArr.getD e 0
  set evTgt := eList.map fun e => vArr.getD e 0
  dsimp only [Assn.free]
  sep_step; sep_step
  sep_for (fun i (e_cur : ℕ) =>
    ⟨[bh, eIds, K, euBase, evBase, cfg.uBase, cfg.vBase, i, e_cur], i ≤ K,
      45 * (K - i) + 12,
      [(bh ↦ cfg.n), (bh + 1 ↦ cfg.m), (bh + 2 ↦ cfg.Δ),
       (bh + 3 ↦ cfg.uBase), (bh + 4 ↦ cfg.vBase), (bh + 5 ↦ cfg.phiBase),
       (bh + 6 ↦ cfg.incBase), (bh + 7 ↦ cfg.ccBase), (bh + 8 ↦ cfg.ccHeadBase),
       (bh + 9 ↦ cfg.ccPrevBase), (bh + 10 ↦ cfg.ccNextBase), (bh + 11 ↦ cfg.vsH),
       Assn.list cfg.uBase uArr, Assn.list cfg.vBase vArr,
       Assn.list cfg.phiBase basePhi, Assn.list cfg.incBase baseInc,
       colorCount cfg.ccBase cfg.Δ cfg.m (bipBaseCCFun G χ),
       Assn.list cfg.ccHeadBase ccHead, Assn.list cfg.ccPrevBase ccPrev,
       Assn.list cfg.ccNextBase ccNext,
       vsets cfg.vsH cfg.vsCfg (bipBaseVSetState G cfg.Δ χ),
       Assn.list eIds eList,
       Assn.list euBase (euTgt.take i ++ (List.replicate K 0).drop i),
       Assn.list evBase (evTgt.take i ++ (List.replicate K 0).drop i)]⟩)
    with e_cur
  · have he_lt : eList[i]'hhi < cfg.m := heLt _ (List.getElem_mem hhi)
    have hu_eq : uArr[eList[i]'hhi]'(by wr_omega) = euTgt[i]'(by simp [euTgt, K, hhi]) := by
      simp only [euTgt, List.getElem_map]
      exact (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hv_eq : vArr[eList[i]'hhi]'(by wr_omega) = evTgt[i]'(by simp [evTgt, K, hhi]) := by
      simp only [evTgt, List.getElem_map]
      exact (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hlen1 : (euTgt.take i ++ (List.replicate K 0).drop i).length = K := by simp [euTgt, K]; omega
    have hlen2 : (evTgt.take i ++ (List.replicate K 0).drop i).length = K := by simp [evTgt, K]; omega
    sep_run
    · exact set_take_append_drop (by simp [euTgt, K, hhi]) (by simp [euTgt, K]) hu_eq.symm
    · exact set_take_append_drop (by simp [evTgt, K, hhi]) (by simp [evTgt, K]) hv_eq.symm
  · have ht1 : euTgt.take K ++ (List.replicate K 0).drop K = euTgt := by simp [euTgt, K]
    have ht2 : evTgt.take K ++ (List.replicate K 0).drop K = evTgt := by simp [evTgt, K]
    rw [ht1, ht2]
    sep_apply bipBase_intro h
    sep_run
    · simp [euTgt, K]
    · simp [evTgt, K]
    · intro i hi
      have he_lt : eList.getD i 0 < cfg.m := by
        rw [List.getD_eq_getElem _ _ hi]; exact heLt _ (List.getElem_mem hi)
      have heu : euTgt.getD i 0 = uArr.getD (eList.getD i 0) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp only [euTgt, List.length_map]; exact hi),
          List.getD_eq_getElem _ _ hi]
        simp only [euTgt, List.getElem_map]
      have hev : evTgt.getD i 0 = vArr.getD (eList.getD i 0) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp only [evTgt, List.length_map]; exact hi),
          List.getD_eq_getElem _ _ hi]
        simp only [evTgt, List.getElem_map]
      obtain ⟨hu, hv, hends⟩ := h.graphRep.ends_eq ⟨eList.getD i 0, he_lt⟩
      refine ⟨by rw [heu]; exact hu, by rw [hev]; exact hv, he_lt, ?_⟩
      convert hends using 1
      congr 1
      · exact Fin.ext heu
      · exact Fin.ext hev

/-! ### 3. `alg1ForWriteBack`: two-pass write-back + collect `fRes.colored` into `outSBase` -/

wram_def alg1ForWriteBack (fSetColor : ℕ) (bh, eIds, outBase, kAB, K, outSBase) {
  for i1 in 0 .. K {
    e := mem[eIds + i1]
    r := fSetColor(bh, e, 0)
  }
  nCol := 0
  for i2 in 0 .. K {
    e := mem[eIds + i2]
    c := mem[outBase + i2]
    if 0 < c {
      r := fSetColor(bh, e, c)
      if i2 < kAB {
        r := 0
      } else {
        mem[outSBase + nCol] := e
        nCol := nCol + 1
      }
    }
  }
  return nCol
}

structure Alg1WriteBackData where
  cfg : BipBaseCfg
  M : PathUFMap cfg.n cfg.m
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_mid : Fin cfg.m → Option ℕ
  χ_final : Fin cfg.m → Option ℕ
  out : List ℕ
  kAB : ℕ
  kPhi : ℕ
  outSOld : List ℕ

def alg1ForWriteBackSpec : Spec Alg1WriteBackData where
  pre D args := ⨆ (bh : ℕ) (eIds : ℕ) (outBase : ℕ) (outSBase : ℕ),
    ⌜args = [bh, eIds, outBase, D.kAB, D.M.K, outSBase] ∧
      D.G.edges = Finset.univ ∧
      D.kAB + D.kPhi = D.M.K ∧
      D.kPhi ≤ D.outSOld.length ∧
      D.G.IsPartialColoring D.cfg.Δ D.χ_final ∧
      (∀ e : Fin D.cfg.m,
        (¬ ∃ j : ℕ, ∃ hj : j < D.M.K, D.M.globE j hj = e) → D.χ_mid e = D.χ_final e) ∧
      D.out.length = D.M.K ∧
      (∀ i (hi : i < D.M.K), D.out.getD i 0 = optColorWord (D.χ_final (D.M.globE i hi)))⌝ *
    bipBase bh D.cfg D.G D.χ_mid *
    Assn.list eIds D.M.edgeId *
    Assn.list outBase D.out *
    Assn.list outSBase D.outSOld
  post D args nCol := ⨆ (bh : ℕ) (eIds : ℕ) (outBase : ℕ) (outSBase : ℕ) (colPhi : List ℕ),
    ⌜args = [bh, eIds, outBase, D.kAB, D.M.K, outSBase] ∧
      nCol = colPhi.length ∧ nCol ≤ D.kPhi ∧ colPhi.Nodup ∧
      (∀ e ∈ colPhi, ∃ j, j < D.kPhi ∧ ∃ hK : D.kAB + j < D.M.K,
        e = (D.M.globE (D.kAB + j) hK).1 ∧ D.χ_final (D.M.globE (D.kAB + j) hK) ≠ none) ∧
      (∀ j, j < D.kPhi → ∀ (hK : D.kAB + j < D.M.K),
        D.χ_final (D.M.globE (D.kAB + j) hK) ≠ none → (D.M.globE (D.kAB + j) hK).1 ∈ colPhi)⌝ *
    bipBase bh D.cfg D.G D.χ_final *
    Assn.list eIds D.M.edgeId *
    Assn.list outBase D.out *
    Assn.list outSBase (colPhi ++ D.outSOld.drop nCol)

private theorem set_append_drop_snoc {xs old : List ℕ} {x : ℕ} (hlt : xs.length < old.length) :
    (xs ++ old.drop xs.length).set xs.length x =
      (xs ++ [x]) ++ old.drop (xs.length + 1) := by
  refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ => ?_
  simp only [List.getElem_set]
  by_cases hje : xs.length = j
  · subst hje
    simp only [↓reduceIte, List.append_assoc]
    rw [List.getElem_append_right le_rfl]
    simp
  · simp only [hje, ↓reduceIte]
    by_cases hjlt : j < xs.length
    · rw [List.getElem_append_left hjlt, List.getElem_append_left (by simp; omega),
        List.getElem_append_left hjlt]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_drop, List.length_append, List.length_singleton]
      congr 1; omega

theorem alg1ForWriteBack_meets {w : ℕ} {p : Program} {f fSetColor : ℕ} {K_set : ℕ}
    (hp : p.procs[f]? = some (alg1ForWriteBack fSetColor))
    (hSet : Meets w p fSetColor (bipBaseSetColorSpec.withCost fun _ _ => K_set)) :
    Meets w p f (alg1ForWriteBackSpec.withCost fun D _ =>
      (2 * K_set + 220) * (D.M.K + 1) + 100) := by
  sep_enter D with huniv hsum hkPhi_out hfinal hagree houtL houtSpec
  sep_words
  have heIdL : D.M.edgeId.length = D.M.K := D.M.edgeId_len
  -- Pass 1: uncolor all `M.K` tracked edges
  sep_for (fun i1 (s : ℕ × ℕ) =>
    ⟨[bh, eIds, outBase, D.kAB, D.M.K, outSBase, i1, s.1, s.2, 0, 0, 0], i1 ≤ D.M.K,
      (K_set + 55) * (D.M.K - i1) + (K_set + 120) * D.M.K + 60,
      [bipBase bh D.cfg D.G (writeBackPass1 D.M D.χ_mid (min i1 D.M.K) (Nat.min_le_right ..)),
       Assn.list eIds D.M.edgeId, Assn.list outBase D.out, Assn.list outSBase D.outSOld]⟩)
    with ⟨e_cur, r_cur⟩
  · have hi1_e : i1 < D.M.edgeId.length := by rw [heIdL]; exact hhi
    have he_lt : D.M.edgeId[i1]'hi1_e < D.cfg.m := D.M.edgeId_lt _ (List.getElem_mem hi1_e)
    have he_eq : (⟨D.M.edgeId[i1]'hi1_e, he_lt⟩ : Fin D.cfg.m) = D.M.globE i1 hhi := by
      apply Fin.ext; simp only [PathUFMap.globE]
    have hmin1 : min i1 D.M.K = i1 := Nat.min_eq_left (by omega)
    have hmin2 : min (i1 + 1) D.M.K = i1 + 1 := Nat.min_eq_left (by omega)
    sep_step; subst he
    sep_step from (⟨D.cfg, D.G, writeBackPass1 D.M D.χ_mid (min i1 D.M.K) (Nat.min_le_right ..)⟩ :
      Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ))
    · exact ⟨he_lt, fun h0 => by omega⟩
    · have hupd : χ' = writeBackPass1 D.M D.χ_mid (min (i1 + 1) D.M.K) (Nat.min_le_right ..) := by
        rw [h_1 he_lt, he_eq]
        have hw1 : writeBackPass1 D.M D.χ_mid (min i1 D.M.K) (Nat.min_le_right ..) =
            writeBackPass1 D.M D.χ_mid i1 (by omega) := by congr 1
        have hw2' : writeBackPass1 D.M D.χ_mid (min (i1 + 1) D.M.K) (Nat.min_le_right ..) =
            writeBackPass1 D.M D.χ_mid (i1 + 1) (by omega) := by congr 1
        rw [hw1, hw2']; simp [writeBackPass1]
      rw [hupd]
  · -- Pass 2: write `out[i2]` for `i2 = 0 .. M.K - 1` and collect newly colored `Φ` edges
    have hminK : writeBackPass1 D.M D.χ_mid (min D.M.K D.M.K) (Nat.min_le_right ..) =
        writeBackPass1 D.M D.χ_mid D.M.K le_rfl := by congr 1; exact Nat.min_self _
    rw [hminK]
    set χ_cleared := writeBackPass1 D.M D.χ_mid D.M.K le_rfl
    have hwb2 := writeBackPass2_isPartial_and_full D.M hfinal hagree
    have hcleared_none : ∀ j (hj : j < D.M.K), χ_cleared (D.M.globE j hj) = none := fun j hj => by
      dsimp only [χ_cleared]; rw [writeBackPass1_apply]; exact ite_eq_left ⟨j, hj, rfl⟩
    have hsub_final : ∀ (i : ℕ) (hi : i ≤ D.M.K) (e : Fin D.cfg.m) (c : ℕ),
        writeBackPass2 D.M χ_cleared D.χ_final i hi e = some c → D.χ_final e = some c := by
      intro i hi e c hc
      rw [writeBackPass2_apply D.M χ_cleared D.χ_final hcleared_none i hi e] at hc
      by_cases h1 : ∃ j : ℕ, ∃ hj : j < i, D.M.globE j (by omega) = e
      · rwa [ite_eq_left h1] at hc
      · rw [ite_eq_right h1] at hc
        dsimp only [χ_cleared] at hc
        rw [writeBackPass1_apply] at hc
        by_cases h2 : ∃ j : ℕ, ∃ hj : j < D.M.K, D.M.globE j hj = e
        · rw [ite_eq_left h2] at hc; simp at hc
        · rw [ite_eq_right h2] at hc
          rw [← hagree e h2]; exact hc
    let colPrefix : ℕ → List ℕ := fun n =>
      (List.range n).filterMap fun k =>
        if D.kAB ≤ k ∧ 0 < D.out.getD k 0 then some (D.M.edgeId.getD k 0) else none
    have hcolP_succ : ∀ i, colPrefix (i + 1) =
        colPrefix i ++ if D.kAB ≤ i ∧ 0 < D.out.getD i 0 then [D.M.edgeId.getD i 0] else [] := by
      intro i
      simp only [colPrefix, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      split_ifs <;> rfl
    have hcolP_len : ∀ n, (colPrefix n).length ≤ n - D.kAB := by
      intro n
      induction n with
      | zero => simp [colPrefix]
      | succ n ih =>
        rw [hcolP_succ, List.length_append]
        split_ifs <;> simp only [List.length_nil, List.length_singleton, Nat.add_zero] <;> omega
    sep_step
    sep_for (fun i2 (s : ℕ × ℕ × ℕ) =>
      ⟨[bh, eIds, outBase, D.kAB, D.M.K, outSBase, D.M.K, s.1, s.2.1, (colPrefix i2).length, i2, s.2.2],
       i2 ≤ D.M.K,
       (K_set + 95) * (D.M.K - i2) + 25,
       [bipBase bh D.cfg D.G (writeBackPass2 D.M χ_cleared D.χ_final (min i2 D.M.K) (Nat.min_le_right ..)),
        Assn.list eIds D.M.edgeId, Assn.list outBase D.out,
        Assn.list outSBase (colPrefix i2 ++ D.outSOld.drop (colPrefix i2).length)]⟩)
      with ⟨e2_cur, r2_cur, c2_cur⟩
    · have hi2_e : i2 < D.M.edgeId.length := by rw [heIdL]; exact hhi
      have hi2_o : i2 < D.out.length := by rw [houtL]; exact hhi
      have he_lt : D.M.edgeId[i2]'hi2_e < D.cfg.m := D.M.edgeId_lt _ (List.getElem_mem hi2_e)
      have he_eq : (⟨D.M.edgeId[i2]'hi2_e, he_lt⟩ : Fin D.cfg.m) = D.M.globE i2 hhi := by
        apply Fin.ext; simp only [PathUFMap.globE]
      have hc_eq : D.out[i2]'hi2_o = optColorWord (D.χ_final (D.M.globE i2 hhi)) := by
        rw [← List.getD_eq_getElem _ _ hi2_o]; exact houtSpec i2 hhi
      have hgetD_o : D.out.getD i2 0 = D.out[i2]'hi2_o := List.getD_eq_getElem _ _ hi2_o
      have hgetD_e : D.M.edgeId.getD i2 0 = D.M.edgeId[i2]'hi2_e := List.getD_eq_getElem _ _ hi2_e
      have hmin1 : min i2 D.M.K = i2 := Nat.min_eq_left (by omega)
      have hmin2 : min (i2 + 1) D.M.K = i2 + 1 := Nat.min_eq_left (by omega)
      have hwb_i2 : writeBackPass2 D.M χ_cleared D.χ_final (min i2 D.M.K) (Nat.min_le_right ..) =
          writeBackPass2 D.M χ_cleared D.χ_final i2 (by omega) := by congr 1
      have hwb_i2s : writeBackPass2 D.M χ_cleared D.χ_final (min (i2 + 1) D.M.K) (Nat.min_le_right ..) =
          writeBackPass2 D.M χ_cleared D.χ_final (i2 + 1) (by omega) := by congr 1
      sep_step; subst he
      sep_step; subst hc
      sep_step
      · -- `0 < c`: edge `i2` has color `some cVal` in `χ_final`
        have hcol_some : ∃ cVal, D.χ_final (D.M.globE i2 hhi) = some cVal ∧
            D.out[i2]'hi2_o = cVal ∧ 1 ≤ cVal ∧ cVal ≤ D.cfg.Δ := by
          cases hcv : D.χ_final (D.M.globE i2 hhi) with
          | none => rw [hcv, optColorWord] at hc_eq; omega
          | some cVal =>
            rw [hcv, optColorWord] at hc_eq
            have hb := hfinal.1 _ (by rw [huniv]; exact Finset.mem_univ _) cVal hcv
            exact ⟨cVal, rfl, hc_eq, hb.1, hb.2⟩
        obtain ⟨cVal, hcv, hcout, hc1, hcΔ⟩ := hcol_some
        have hmiss_upd : ∀ v ∈ D.G.ends ⟨D.M.edgeId[i2]'hi2_e, he_lt⟩,
            D.out[i2]'hi2_o ∈ D.G.miss D.cfg.Δ
              (Function.update (writeBackPass2 D.M χ_cleared D.χ_final (min i2 D.M.K) (Nat.min_le_right ..))
                ⟨D.M.edgeId[i2]'hi2_e, he_lt⟩ none) v := by
          intro v hv
          rw [he_eq] at hv
          rw [hwb_i2, hcout, mem_miss]
          refine ⟨⟨hc1, hcΔ⟩, fun f hfE hfv hfc => ?_⟩
          by_cases hfe : f = D.M.globE i2 hhi
          · rw [hfe, ← he_eq, Function.update_self] at hfc; simp at hfc
          · have hne' : f ≠ ⟨D.M.edgeId[i2]'hi2_e, he_lt⟩ := by rwa [he_eq]
            rw [Function.update_of_ne hne'] at hfc
            have hcf := hsub_final i2 (by omega) f cVal hfc
            exact hfinal.2 (D.M.globE i2 hhi) (by rw [huniv]; exact Finset.mem_univ _) f hfE
              (Ne.symm hfe) ⟨v, hv, hfv⟩ cVal hcv hcf
        sep_step from (⟨D.cfg, D.G, writeBackPass2 D.M χ_cleared D.χ_final (min i2 D.M.K) (Nat.min_le_right ..)⟩ :
          Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ)) with hχ2
        · have hupd : χ' = writeBackPass2 D.M χ_cleared D.χ_final (min (i2 + 1) D.M.K) (Nat.min_le_right ..) := by
            rw [hχ2 he_lt, he_eq, hwb_i2, hwb_i2s, ite_eq_right (by omega : D.out[i2]'hi2_o ≠ 0), hcout]
            simp [writeBackPass2, hcv]
          rw [hupd]
          sep_step
          · -- `i2 < kAB`: `colPrefix (i2 + 1) = colPrefix i2`
            have hcp : colPrefix (i2 + 1) = colPrefix i2 := by
              rw [hcolP_succ, ite_eq_right (by omega), List.append_nil]
            rw [← hcp]
            sep_run
          · -- `kAB ≤ i2`: `colPrefix (i2 + 1) = colPrefix i2 ++ [e]`
            have hcp : colPrefix (i2 + 1) = colPrefix i2 ++ [D.M.edgeId[i2]'hi2_e] := by
              rw [hcolP_succ, hgetD_o, hgetD_e, ite_eq_left (by omega)]
            have hlen_lt : (colPrefix i2).length < D.outSOld.length := by
              have := hcolP_len i2; omega
            have hlen_w : (colPrefix i2).length + 1 < 2 ^ w := by
              have := hcolP_len i2; wr_omega
            sep_run
            · rw [hcp, List.length_append, List.length_singleton]
              exact set_append_drop_snoc hlen_lt
            · rw [hcp, List.length_append, List.length_singleton]
        · exact ⟨he_lt, fun _ => hmiss_upd⟩
      · -- `c = 0`: edge `i2` is `none` in `χ_final`, `colPrefix (i2 + 1) = colPrefix i2`
        have hnone : D.χ_final (D.M.globE i2 hhi) = none := by
          cases hcv : D.χ_final (D.M.globE i2 hhi) with
          | none => rfl
          | some cVal =>
            rw [hcv, optColorWord] at hc_eq
            have hb := hfinal.1 _ (by rw [huniv]; exact Finset.mem_univ _) cVal hcv
            omega
        have hstep_eq : writeBackPass2 D.M χ_cleared D.χ_final (min (i2 + 1) D.M.K) (Nat.min_le_right ..) =
            writeBackPass2 D.M χ_cleared D.χ_final (min i2 D.M.K) (Nat.min_le_right ..) := by
          rw [hwb_i2, hwb_i2s]; simp [writeBackPass2, hnone]
        have hcp : colPrefix (i2 + 1) = colPrefix i2 := by
          rw [hcolP_succ, hgetD_o, ite_eq_right (by omega), List.append_nil]
        rw [← hstep_eq, ← hcp]
        sep_run
    · have hminK2 : writeBackPass2 D.M χ_cleared D.χ_final (min D.M.K D.M.K) (Nat.min_le_right ..) = D.χ_final := by
        have h1 : writeBackPass2 D.M χ_cleared D.χ_final (min D.M.K D.M.K) (Nat.min_le_right ..) =
            writeBackPass2 D.M χ_cleared D.χ_final D.M.K le_rfl := by congr 1; exact Nat.min_self _
        rw [h1, hwb2.2]
      rw [hminK2]
      have hcol_nd : ∀ n ≤ D.M.K, (colPrefix n).Nodup := by
        intro n hn
        induction n with
        | zero => simp [colPrefix]
        | succ n ih =>
          rw [hcolP_succ]
          split_ifs with hcond
          · rw [List.nodup_append]
            refine ⟨ih (by omega), List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
            simp only [List.mem_singleton] at hy; subst hy; subst hxy
            simp only [colPrefix, List.mem_filterMap, List.mem_range] at hx
            obtain ⟨k, hk, hsome⟩ := hx
            split_ifs at hsome with hck
            simp only [Option.some.injEq] at hsome
            have hk_lt : k < D.M.K := by omega
            have hn_lt : n < D.M.K := by omega
            have hinj := D.M.globE_inj hk_lt hn_lt (Fin.ext (by
              simp only [PathUFMap.globE]
              rw [← List.getD_eq_getElem _ _ (by rw [heIdL]; omega),
                ← List.getD_eq_getElem _ _ (by rw [heIdL]; omega)]
              exact hsome))
            omega
          · simpa using ih (by omega)
      sep_run
      · have := hcolP_len D.M.K; omega
      · exact hcol_nd D.M.K le_rfl
      · intro e he
        simp only [colPrefix, List.mem_filterMap, List.mem_range] at he
        obtain ⟨k, hk, hsome⟩ := he
        split_ifs at hsome with hcond
        simp only [Option.some.injEq] at hsome
        have hj : k - D.kAB < D.kPhi := by omega
        have hK : D.kAB + (k - D.kAB) < D.M.K := by omega
        have hk_eq : D.kAB + (k - D.kAB) = k := by omega
        refine ⟨k - D.kAB, hj, hK, ?_, ?_⟩
        · simp only [PathUFMap.globE, hk_eq]
          rw [← List.getD_eq_getElem _ _ (by rw [heIdL]; omega)]
          exact hsome.symm
        · intro hnone
          have ho := houtSpec k hk
          have hfin : D.M.globE (D.kAB + (k - D.kAB)) hK = D.M.globE k hk := by congr 1
          rw [hfin] at hnone
          rw [hnone, optColorWord] at ho
          omega
      · intro j hj hK hne
        simp only [colPrefix, List.mem_filterMap, List.mem_range]
        refine ⟨D.kAB + j, hK, ?_⟩
        have hpos : 0 < D.out.getD (D.kAB + j) 0 := by
          rw [houtSpec (D.kAB + j) hK]
          cases hcv : D.χ_final (D.M.globE (D.kAB + j) hK) with
          | none => exact absurd hcv hne
          | some cVal =>
            have hb := hfinal.1 _ (by rw [huniv]; exact Finset.mem_univ _) cVal hcv
            simp [optColorWord]; omega
        rw [ite_eq_left ⟨by omega, hpos⟩]
        simp only [PathUFMap.globE, List.getD_eq_getElem _ _ (by rw [heIdL]; exact hK)]

/-! ### 4. `alg1ForClearAux`: zero `eIds, eu, ev, outBase` (`K`) and `bitBase` (`kAB`) -/

wram_def alg1ForClearAux (eIds, euBase, evBase, outBase, bitBase, K, kAB) {
  for i in 0 .. K {
    mem[eIds + i] := 0
    mem[euBase + i] := 0
    mem[evBase + i] := 0
    mem[outBase + i] := 0
  }
  for j in 0 .. kAB {
    mem[bitBase + j] := 0
  }
  return 0
}

def alg1ForClearAuxSpec : Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (eIdsL, euL, evL, outL, bitL) args =>
    ⨆ (eIds : ℕ) (euBase : ℕ) (evBase : ℕ) (outBase : ℕ) (bitBase : ℕ),
      ⌜args = [eIds, euBase, evBase, outBase, bitBase, eIdsL.length, bitL.length] ∧
        euL.length = eIdsL.length ∧ evL.length = eIdsL.length ∧ outL.length = eIdsL.length⌝ *
      Assn.list eIds eIdsL * Assn.list euBase euL * Assn.list evBase evL *
      Assn.list outBase outL * Assn.list bitBase bitL
  post := fun (eIdsL, _, _, _, bitL) args v =>
    ⨆ (eIds : ℕ) (euBase : ℕ) (evBase : ℕ) (outBase : ℕ) (bitBase : ℕ),
      ⌜args = [eIds, euBase, evBase, outBase, bitBase, eIdsL.length, bitL.length] ∧ v = 0⌝ *
      Assn.free eIds eIdsL.length * Assn.free euBase eIdsL.length *
      Assn.free evBase eIdsL.length * Assn.free outBase eIdsL.length *
      Assn.free bitBase bitL.length

theorem alg1ForClearAux_meets {w : ℕ} {p : Program} {f : ℕ}
    (hw2 : 2 < 2 ^ w)
    (hp : p.procs[f]? = some alg1ForClearAux) :
    Meets w p f (alg1ForClearAuxSpec.withCost fun x _ =>
      70 * x.1.length + 45 * x.2.2.2.2.length + 50) := by
  sep_enter ⟨eIdsL, euL, evL, outL, bitL⟩ with heuL hevL houtL
  sep_words
  set K := eIdsL.length
  set kAB := bitL.length
  sep_for fun i =>
    ⟨[eIds, euBase, evBase, outBase, bitBase, K, kAB, i, 0], i ≤ K,
      55 * (K - i) + 45 * kAB + 35,
      [Assn.list eIds ((List.replicate K 0).take i ++ eIdsL.drop i),
       Assn.list euBase ((List.replicate K 0).take i ++ euL.drop i),
       Assn.list evBase ((List.replicate K 0).take i ++ evL.drop i),
       Assn.list outBase ((List.replicate K 0).take i ++ outL.drop i),
       Assn.list bitBase bitL]⟩
  · sep_run
    · exact set_take_append_drop (by simp [K]; omega) (by simp [K]) (by simp)
    · exact set_take_append_drop (by simp [K]; omega) (by simp [K, heuL]) (by simp)
    · exact set_take_append_drop (by simp [K]; omega) (by simp [K, hevL]) (by simp)
    · exact set_take_append_drop (by simp [K]; omega) (by simp [K, houtL]) (by simp)
  · sep_for fun j =>
      ⟨[eIds, euBase, evBase, outBase, bitBase, K, kAB, K, j], j ≤ kAB,
        25 * (kAB - j) + 12,
        [Assn.list eIds ((List.replicate K 0).take K ++ eIdsL.drop K),
         Assn.list euBase ((List.replicate K 0).take K ++ euL.drop K),
         Assn.list evBase ((List.replicate K 0).take K ++ evL.drop K),
         Assn.list outBase ((List.replicate K 0).take K ++ outL.drop K),
         Assn.list bitBase ((List.replicate kAB 0).take j ++ bitL.drop j)]⟩
    · sep_run
      exact set_take_append_drop (by simp [kAB]; omega) (by simp [kAB]) (by simp)
    · have ht1 : (List.replicate K 0).take K ++ eIdsL.drop K = List.replicate K 0 := by simp [K]
      have ht2 : (List.replicate K 0).take K ++ euL.drop K = List.replicate K 0 := by
        rw [List.take_of_length_le (by simp), List.drop_of_length_le (by omega), List.append_nil]
      have ht3 : (List.replicate K 0).take K ++ evL.drop K = List.replicate K 0 := by
        rw [List.take_of_length_le (by simp), List.drop_of_length_le (by omega), List.append_nil]
      have ht4 : (List.replicate K 0).take K ++ outL.drop K = List.replicate K 0 := by
        rw [List.take_of_length_le (by simp), List.drop_of_length_le (by omega), List.append_nil]
      have ht5 : (List.replicate kAB 0).take kAB ++ bitL.drop kAB = List.replicate kAB 0 := by simp [kAB]
      rw [ht1, ht2, ht3, ht4, ht5]
      dsimp only [Assn.free]
      sep_run

end Sec3

end Vizing
