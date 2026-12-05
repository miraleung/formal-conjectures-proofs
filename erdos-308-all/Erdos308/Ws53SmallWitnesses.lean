/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos308.Defs

/-!
# Erdős Problem 308: Explicit Small-`k` Witnesses (`k = 1..9`) and Small-`N` Closure

Explicit kernel-verified Egyptian fraction representations of `1, …, 9` and harmonic bounds
closing `N < 420` (unconditionally) and `420 ≤ N ≤ 190000` (for `k ≤ H_N - 11/4`).
-/

@[expose] public section

namespace Erdos308Ws53SmallWitnesses

/-! ### Part 1: Structural binary-tree kernel-verified `(N, L, D)` Egyptian fraction engine -/

/-- Structural binary-tree `ℕ` sum of `L / n` over `{n ∈ [lo, lo + len) : n ∣ L ∧ n ∉ ds}`
for `len ≤ 2 ^ fuel`. Pure structural recursion on `fuel` ensures fast pure-kernel `decide`
verification with `O(log len)` recursion depth. -/
def sumLcmTree (L : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | _, _, 0, _ => 0
  | 0, lo, _, ds => if L % lo == 0 && !ds.elem lo then L / lo else 0
  | fuel + 1, lo, len, ds =>
    if len ≤ 1 then
      if L % lo == 0 && !ds.elem lo then L / lo else 0
    else
      let half := len / 2
      let mid := lo + half
      let part := ds.partition (fun d => decide (d < mid))
      sumLcmTree L fuel lo half part.1 + sumLcmTree L fuel mid (len - half) part.2

private lemma sumLcmTree_leaf (L lo : ℕ) (ds : List ℕ) :
    (if L % lo == 0 && !ds.elem lo then L / lo else 0) =
      ∑ n ∈ (Finset.Ico lo (lo + 1)).filter (fun n => n ∣ L ∧ n ∉ ds), L / n := by
  have hIco : Finset.Ico lo (lo + 1) = {lo} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hIco, Finset.filter_singleton]
  have hiff : (L % lo == 0 && !ds.elem lo) = true ↔ (lo ∣ L ∧ lo ∉ ds) := by
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hmem => ?_⟩
      have := List.elem_eq_true_of_mem hmem
      rw [h2] at this
      exact Bool.false_ne_true this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      cases h : ds.elem lo with
      | false => rfl
      | true => exact absurd (List.mem_of_elem_eq_true h) h2
  by_cases h : lo ∣ L ∧ lo ∉ ds
  · have ht : (L % lo == 0 && !ds.elem lo) = true := hiff.mpr h
    rw [ht]
    simp [h]
  · have hf : (L % lo == 0 && !ds.elem lo) = false := by
      cases hb : (L % lo == 0 && !ds.elem lo) with
      | false => rfl
      | true => exact absurd (hiff.mp hb) h
    rw [hf]
    simp [h]

private lemma sumLcmTree_eq_finset_sum (L : ℕ) :
    ∀ (fuel lo len : ℕ) (ds : List ℕ), len ≤ 2 ^ fuel →
      sumLcmTree L fuel lo len ds =
        ∑ n ∈ (Finset.Ico lo (lo + len)).filter (fun n => n ∣ L ∧ n ∉ ds), L / n
  | 0, lo, 0, ds, _ => by simp [sumLcmTree]
  | 0, lo, len + 1, ds, hlen => by
    have h1 : len = 0 := by simp at hlen; omega
    subst h1
    simpa [sumLcmTree] using sumLcmTree_leaf L lo ds
  | fuel + 1, lo, 0, ds, _ => by simp [sumLcmTree]
  | fuel + 1, lo, len + 1, ds, hlen => by
    change (if len + 1 ≤ 1 then
        if L % lo == 0 && !ds.elem lo then L / lo else 0
      else
        let half := (len + 1) / 2
        let mid := lo + half
        let part := ds.partition (fun d => decide (d < mid))
        sumLcmTree L fuel lo half part.1 + sumLcmTree L fuel mid (len + 1 - half) part.2) = _
    by_cases hle1 : len + 1 ≤ 1
    · have h0 : len = 0 := by omega
      subst h0
      simp only [hle1, ↓reduceIte]
      exact sumLcmTree_leaf L lo ds
    · simp only [hle1, ↓reduceIte]
      set half := (len + 1) / 2
      set mid := lo + half
      set part := ds.partition (fun d => decide (d < mid))
      have hhalf_le : half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hrem_le : len + 1 - half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [sumLcmTree_eq_finset_sum L fuel lo half part.1 hhalf_le,
        sumLcmTree_eq_finset_sum L fuel mid (len + 1 - half) part.2 hrem_le]
      have hpart_eq : part = (ds.filter (fun d => decide (d < mid)),
          ds.filter (not ∘ fun d => decide (d < mid))) :=
        @List.partition_eq_filter_filter ℕ (fun d => decide (d < mid)) ds
      have hleft_filt :
          (Finset.Ico lo mid).filter (fun n => n ∣ L ∧ n ∉ part.1) =
          (Finset.Ico lo mid).filter (fun n => n ∣ L ∧ n ∉ ds) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ico, hpart_eq, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hdvd, hnot⟩
          exact ⟨⟨hx1, hx2⟩, hdvd, fun hmem => hnot ⟨hmem, hx2⟩⟩
        · rintro ⟨⟨hx1, hx2⟩, hdvd, hnot⟩
          exact ⟨⟨hx1, hx2⟩, hdvd, fun hmem => hnot hmem.1⟩
      have htop : mid + (len + 1 - half) = lo + (len + 1) := by omega
      have hright_filt :
          (Finset.Ico mid (mid + (len + 1 - half))).filter (fun n => n ∣ L ∧ n ∉ part.2) =
          (Finset.Ico mid (lo + (len + 1))).filter (fun n => n ∣ L ∧ n ∉ ds) := by
        rw [htop]
        ext x
        simp only [Finset.mem_filter, Finset.mem_Ico, hpart_eq, List.mem_filter,
          Function.comp_apply, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hdvd, hnot⟩
          exact ⟨⟨hx1, hx2⟩, hdvd, fun hmem => hnot ⟨hmem, by omega⟩⟩
        · rintro ⟨⟨hx1, hx2⟩, hdvd, hnot⟩
          exact ⟨⟨hx1, hx2⟩, hdvd, fun hmem => hnot hmem.1⟩
      change ∑ n ∈ (Finset.Ico lo mid).filter (fun n => n ∣ L ∧ n ∉ part.1), L / n +
          ∑ n ∈ (Finset.Ico mid (mid + (len + 1 - half))).filter
            (fun n => n ∣ L ∧ n ∉ part.2), L / n = _
      rw [hleft_filt, hright_filt]
      have hdisj : Disjoint
          ((Finset.Ico lo mid).filter (fun n => n ∣ L ∧ n ∉ ds))
          ((Finset.Ico mid (lo + (len + 1))).filter (fun n => n ∣ L ∧ n ∉ ds)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
        omega
      rw [← Finset.sum_union hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      have hmid_lo : lo ≤ mid := Nat.le_add_right lo half
      have hmid_hi : mid ≤ lo + (len + 1) := by omega
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, lt_of_lt_of_le h2 hmid_hi⟩, h3⟩
        · exact ⟨⟨le_trans hmid_lo h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hxm : x < mid
        · exact Or.inl ⟨⟨h1, hxm⟩, h3⟩
        · exact Or.inr ⟨⟨Nat.le_of_not_lt hxm, h2⟩, h3⟩

private lemma rep_of_sumLcmTree (fuel N k L : ℕ) (ds : List ℕ)
    (hL : 0 < L) (hfuel : N ≤ 2 ^ fuel) (hsum : sumLcmTree L fuel 1 N ds = k * L) :
    ∃ B ⊆ Finset.Icc (1 : ℕ) N, ∑ n ∈ B, (1 : ℚ) / n = (k : ℚ) := by
  let B := (Finset.Ico 1 (1 + N)).filter (fun n => n ∣ L ∧ n ∉ ds)
  refine ⟨B, ?_, ?_⟩
  · intro x hx
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at hx
    exact Finset.mem_Icc.mpr ⟨hx.1.1, by omega⟩
  · have hnat : ∑ n ∈ B, L / n = k * L := by
      rw [← sumLcmTree_eq_finset_sum L fuel 1 N ds hfuel]
      exact hsum
    have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
    apply mul_left_cancel₀ hL_ne
    rw [Finset.mul_sum]
    have hterm :
        ∑ n ∈ B, (L : ℚ) * ((1 : ℚ) / (n : ℚ)) = ∑ n ∈ B, ((L / n : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [B, Finset.mem_filter, Finset.mem_Ico] at hn
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_div hn.2.1 hn_ne]
      ring
    rw [hterm, ← Nat.cast_sum, hnat, Nat.cast_mul, mul_comm]

private lemma rep_mono {N M k : ℕ} (hNM : N ≤ M)
    (h : ∃ B ⊆ Finset.Icc (1 : ℕ) N, ∑ n ∈ B, (1 : ℚ) / n = (k : ℚ)) :
    ∃ B ⊆ Finset.Icc (1 : ℕ) M, ∑ n ∈ B, (1 : ℚ) / n = (k : ℚ) := by
  obtain ⟨B, hB, hsum⟩ := h
  exact ⟨B, hB.trans (Finset.Icc_subset_Icc_right hNM), hsum⟩

/-! ### Part 2: Explicit kernel-verified witnesses for `k = 1, …, 9` -/

private lemma rep_1 : ∃ B ⊆ Finset.Icc (1 : ℕ) 1, ∑ n ∈ B, (1 : ℚ) / n = (1 : ℚ) :=
  rep_of_sumLcmTree 1 1 1 1 [] (by omega) (by decide) (by decide)

private lemma rep_2 : ∃ B ⊆ Finset.Icc (1 : ℕ) 6, ∑ n ∈ B, (1 : ℚ) / n = (2 : ℚ) :=
  rep_of_sumLcmTree 3 6 2 6 [] (by omega) (by decide) (by decide)

private lemma rep_3 : ∃ B ⊆ Finset.Icc (1 : ℕ) 24, ∑ n ∈ B, (1 : ℚ) / n = (3 : ℚ) :=
  rep_of_sumLcmTree 5 24 3 360 [12] (by omega) (by decide) (by decide)

private lemma rep_4 : ∃ B ⊆ Finset.Icc (1 : ℕ) 80, ∑ n ∈ B, (1 : ℚ) / n = (4 : ℚ) :=
  rep_of_sumLcmTree 7 80 4 205405200 [72, 70, 60, 38, 26, 25, 24, 16, 8]
    (by omega) (by decide) (by decide)

private lemma rep_5 : ∃ B ⊆ Finset.Icc (1 : ℕ) 207, ∑ n ∈ B, (1 : ℚ) / n = (5 : ℚ) :=
  rep_of_sumLcmTree 8 207 5 6746328388800
    [189, 184, 170, 150, 147, 138, 133, 96, 95, 72, 65, 54]
    (by omega) (by decide) (by decide)

private lemma rep_6 : ∃ B ⊆ Finset.Icc (1 : ℕ) 600, ∑ n ∈ B, (1 : ℚ) / n = (6 : ℚ) :=
  rep_of_sumLcmTree 10 600 6 6136108118407073478672000
    [595, 594, 560, 555, 540, 518, 494, 484, 470, 392, 390, 329, 319, 279, 253, 205, 64]
    (by omega) (by decide) (by decide)

private lemma rep_7 : ∃ B ⊆ Finset.Icc (1 : ℕ) 1674, ∑ n ∈ B, (1 : ℚ) / n = (7 : ℚ) :=
  rep_of_sumLcmTree 11 1674 7 2221640675609333612458318850279328320253592878624000
    [1643, 1616, 1602, 1568, 1460, 1442, 1414, 1406, 1395, 1386, 1358, 1344, 1311, 1278,
     1273, 1239, 1236, 1216, 1212, 1204, 1156, 1106, 1105, 1065, 1029, 1027, 987, 968,
     949, 913, 873, 867, 845, 750, 747, 648, 576, 507, 486, 445, 305, 256, 128]
    (by omega) (by decide) (by decide)

private lemma rep_8 : ∃ B ⊆ Finset.Icc (1 : ℕ) 5500, ∑ n ∈ B, (1 : ℚ) / n = (8 : ℚ) :=
  rep_of_sumLcmTree 13 5500 8
    798682762970199556121616413912251360177007243538604450755153046029719479186186933175786880000
    [5460, 5456, 5454, 5371, 5368, 5344, 5324, 5320, 5304, 5250, 5207, 5198, 5150, 5032,
     5017, 4966, 4841, 4795, 4768, 4732, 4726, 4704, 4671, 4587, 4584, 4553, 4508, 4344,
     4318, 4268, 4181, 4040, 3880, 3750, 3741, 3586, 3562, 3507, 3468, 3430, 3422, 3384,
     3200, 3132, 3103, 3072, 3043, 3013, 2943, 2923, 2880, 2864, 2848, 2739, 2669, 2645,
     2592, 2542, 2416, 2304, 1908, 1825, 1815, 1444, 1407, 852, 841]
    (by omega) (by decide) (by decide)

private lemma rep_9 : ∃ B ⊆ Finset.Icc (1 : ℕ) 13000, ∑ n ∈ B, (1 : ℚ) / n = (9 : ℚ) :=
  rep_of_sumLcmTree 14 13000 9
    (66685413708702808446262337480323403124963714402272878572926091727929109395507836 * 10 ^ 140 +
      7604263189023847342565957482765798989096179892852485256129320301602375 * 10 ^ 70 +
      1224071525278642675741037318386621583672829828197812425104204115200000)
    [12960, 12851, 12832, 12815, 12801, 12742, 12731, 12696, 12596, 12572, 12555, 12551,
     12545, 12507, 12488, 12351, 12322, 12299, 12225, 12169, 12127, 12100, 12002, 11985,
     11873, 11776, 11704, 11674, 11583, 11575, 11563, 11542, 11473, 11452, 11412, 11370,
     11357, 11313, 11304, 11229, 11228, 11225, 11205, 11190, 11107, 11088, 11001, 10990,
     10750, 10649, 10611, 10481, 10431, 10426, 10285, 10266, 10261, 10257, 10056, 10054,
     9952, 9950, 9925, 9919, 9881, 9854, 9744, 9725, 9723, 9653, 9563, 9510,
     9468, 9435, 9407, 9390, 9261, 9216, 9159, 9126, 8924, 8797, 8745, 8711,
     8675, 8604, 8588, 8490, 8473, 8440, 8413, 8404, 8337, 8172, 8155, 8018,
     7982, 7786, 7712, 7707, 7704, 7626, 7587, 7414, 7396, 7220, 7120, 6936,
     6928, 6845, 6821, 6789, 6724, 6591, 6585, 6576, 6477, 6447, 6446, 6168,
     6040, 6001, 6000, 5911, 5909, 5860, 5832, 5678, 5190, 4771, 4537, 4430,
     4188, 4113, 4108, 3892, 3888, 3879, 3698, 3456, 3231, 3112, 2776, 2738,
     2710, 2526, 2401, 2152, 2048, 1772, 1685, 1331, 1024, 961, 862, 512,
     461, 433, 421, 412, 256]
    (by decide) (by decide) (by decide)

/-! ### Part 3: Fast exact harmonic upper bounds -/

private lemma sum_Icc_one_inv_eq_harmonic (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℚ) / n = harmonic N := by
  induction N with
  | zero => simp [harmonic]
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, harmonic_succ]
    ring

private lemma sum_subset_Icc_le_harmonic {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    ∑ n ∈ A, (1 : ℚ) / n ≤ harmonic N := by
  rw [← sum_Icc_one_inv_eq_harmonic]
  exact Finset.sum_le_sum_of_subset_of_nonneg hA fun n _ _ => by positivity

private lemma harmonic_mono {a b : ℕ} (hab : a ≤ b) : harmonic a ≤ harmonic b := by
  rw [← sum_Icc_one_inv_eq_harmonic, ← sum_Icc_one_inv_eq_harmonic]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    fun n _ _ => by positivity

/-- Structural binary-tree integer upper bound on `S * ∑_{n ∈ [lo, lo + len)} 1/n`. -/
def sumUpperTree (S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | 0, lo, _ => S / lo + 1
  | fuel + 1, lo, len =>
    if len ≤ 1 then S / lo + 1
    else
      let half := len / 2
      sumUpperTree S fuel lo half + sumUpperTree S fuel (lo + half) (len - half)

private lemma sumUpperTree_eq_finset_sum (S : ℕ) :
    ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel →
      sumUpperTree S fuel lo len = ∑ n ∈ Finset.Ico lo (lo + len), (S / n + 1)
  | 0, lo, 0, _ => by simp [sumUpperTree]
  | 0, lo, len + 1, hlen => by
    have h0 : len = 0 := by simp at hlen; omega
    subst h0
    have hIco : Finset.Ico lo (lo + 1) = {lo} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    simp [sumUpperTree, hIco]
  | fuel + 1, lo, 0, _ => by simp [sumUpperTree]
  | fuel + 1, lo, len + 1, hlen => by
    change (if len + 1 ≤ 1 then S / lo + 1
      else
        let half := (len + 1) / 2
        sumUpperTree S fuel lo half + sumUpperTree S fuel (lo + half) (len + 1 - half)) = _
    by_cases hle1 : len + 1 ≤ 1
    · have h0 : len = 0 := by omega
      subst h0
      have hIco : Finset.Ico lo (lo + 1) = {lo} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      simp [hIco]
    · simp only [hle1, ↓reduceIte]
      set half := (len + 1) / 2
      have hhalf_le : half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hrem_le : len + 1 - half ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [sumUpperTree_eq_finset_sum S fuel lo half hhalf_le,
        sumUpperTree_eq_finset_sum S fuel (lo + half) (len + 1 - half) hrem_le]
      have htop : lo + half + (len + 1 - half) = lo + (len + 1) := by omega
      rw [htop]
      have hdisj : Disjoint (Finset.Ico lo (lo + half)) (Finset.Ico (lo + half) (lo + (len + 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1 hx2
        omega
      rw [← Finset.sum_union hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_Ico]
      have hmid_lo : lo ≤ lo + half := Nat.le_add_right lo half
      have hmid_hi : lo + half ≤ lo + (len + 1) := by omega
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, lt_of_lt_of_le h2 hmid_hi⟩
        · exact ⟨le_trans hmid_lo h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hxm : x < lo + half
        · exact Or.inl ⟨h1, hxm⟩
        · exact Or.inr ⟨Nat.le_of_not_lt hxm, h2⟩

private lemma harmonic_le_sumUpperTree (S fuel N : ℕ) (hfuel : N ≤ 2 ^ fuel) :
    (S : ℚ) * (harmonic N : ℚ) ≤ (sumUpperTree S fuel 1 N : ℚ) := by
  rw [← sum_Icc_one_inv_eq_harmonic, Finset.mul_sum, sumUpperTree_eq_finset_sum S fuel 1 N hfuel,
    Nat.cast_sum]
  have hset : Finset.Icc 1 N = Finset.Ico 1 (1 + N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset]
  refine Finset.sum_le_sum fun n hn => ?_
  simp only [Finset.mem_Ico] at hn
  have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr (by omega)
  have hdiv : S < (S / n + 1) * n := by
    have := Nat.div_add_mod S n
    have := Nat.mod_lt S (by omega : 0 < n)
    nlinarith
  have hdiv_q : (S : ℚ) ≤ ((S / n + 1 : ℕ) : ℚ) * (n : ℚ) := by exact_mod_cast le_of_lt hdiv
  rw [mul_one_div, div_le_iff₀ hn_pos]
  exact hdiv_q

private lemma harmonic_lt_nat_of_sumUpperTree (S fuel N p : ℕ) (hS : 0 < S)
    (hfuel : N ≤ 2 ^ fuel) (h : sumUpperTree S fuel 1 N < p * S) :
    (harmonic N : ℚ) < (p : ℚ) := by
  have h1 := harmonic_le_sumUpperTree S fuel N hfuel
  have hS_pos : (0 : ℚ) < S := Nat.cast_pos.mpr hS
  have hlt : (sumUpperTree S fuel 1 N : ℚ) < (p : ℚ) * (S : ℚ) := by exact_mod_cast h
  nlinarith

private lemma harmonic_le_add_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (harmonic b : ℝ) ≤ (harmonic a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self ha_ne]
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos),
        Real.log_div (ne_of_gt hm1_pos) (ne_of_gt hm_pos)] at *
      have hsub : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        field_simp
        push_cast
        ring
      linarith
    have hlog_add :
        Real.log ((m : ℝ) / (a : ℝ)) + Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
        Real.log (((m + 1 : ℕ) : ℝ) / (a : ℝ)) := by
      rw [← Real.log_mul (ne_of_gt (div_pos hm_pos ha_pos))
        (ne_of_gt (div_pos hm1_pos hm_pos))]
      congr 1
      field_simp
    rw [harmonic_succ]
    push_cast at hstep hlog_add ⊢
    linarith

private lemma log_lt_of_taylor4 {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (m : ℕ) (hm : 0 < m)
    (hpoly : x < (1 + (r / m) + (r / m) ^ 2 / 2 + (r / m) ^ 3 / 6 + (r / m) ^ 4 / 24) ^ m) :
    Real.log x < r := by
  rw [Real.log_lt_iff_lt_exp hx]
  have ht : 0 ≤ r / m := div_nonneg hr (Nat.cast_nonneg m)
  have hexp1 : 1 + (r / m) + (r / m) ^ 2 / 2 + (r / m) ^ 3 / 6 + (r / m) ^ 4 / 24 ≤
      Real.exp (r / m) := by
    have h := Real.sum_le_exp_of_nonneg ht 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpow :
      (1 + (r / m) + (r / m) ^ 2 / 2 + (r / m) ^ 3 / 6 + (r / m) ^ 4 / 24) ^ m ≤
      (Real.exp (r / m)) ^ m := by
    gcongr
  have hexp_eq : (Real.exp (r / m)) ^ m = Real.exp r := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    field_simp
  linarith

private lemma harmonic_128_le : (harmonic 128 : ℝ) ≤ (5433223 : ℝ) / 1000000 := by
  have hq : (harmonic 128 : ℚ) ≤ (5433223 : ℚ) / 1000000 := by
    have h1 := harmonic_le_sumUpperTree 1000000 7 128 (by decide)
    have hval : sumUpperTree 1000000 7 1 128 = 5433223 := by decide
    rw [hval] at h1
    push_cast at h1
    linarith
  have hreal : ((harmonic 128 : ℚ) : ℝ) ≤ (((5433223 : ℚ) / 1000000 : ℚ) : ℝ) := by
    exact_mod_cast hq
  simpa using hreal

private lemma harmonic_lt_via_128 {b : ℕ} {target r : ℚ} (hb : 128 ≤ b) (hr : 0 ≤ r)
    (m : ℕ) (hm : 0 < m)
    (htot : (5433223 : ℝ) / 1000000 + (r : ℝ) < (target : ℝ))
    (hpoly : ((b : ℝ) / 128) <
      (1 + ((r : ℝ) / m) + ((r : ℝ) / m) ^ 2 / 2 + ((r : ℝ) / m) ^ 3 / 6 +
        ((r : ℝ) / m) ^ 4 / 24) ^ m) :
    (harmonic b : ℚ) < target := by
  have hreal : (harmonic b : ℝ) < (target : ℝ) := by
    have hle := harmonic_le_add_log (a := 128) (b := b) (by omega) hb
    have hlog := log_lt_of_taylor4 (x := (b : ℝ) / 128) (r := (r : ℝ))
      (by positivity) (by exact_mod_cast hr) m hm hpoly
    have h128 := harmonic_128_le
    linarith
  exact_mod_cast hreal

private lemma harmonic_5_lt : (harmonic 5 : ℚ) < 3 := by
  have h := harmonic_lt_nat_of_sumUpperTree 10000 3 5 3 (by omega) (by decide) (by decide)
  exact_mod_cast h

private lemma harmonic_23_lt : (harmonic 23 : ℚ) < 4 := by
  have h := harmonic_lt_nat_of_sumUpperTree 10000 5 23 4 (by omega) (by decide) (by decide)
  exact_mod_cast h

private lemma harmonic_79_lt : (harmonic 79 : ℚ) < 5 := by
  have h := harmonic_lt_nat_of_sumUpperTree 10000 7 79 5 (by omega) (by decide) (by decide)
  exact_mod_cast h

private lemma harmonic_206_lt : (harmonic 206 : ℚ) < 6 := by
  have h := harmonic_lt_nat_of_sumUpperTree 10000 8 206 6 (by omega) (by decide) (by decide)
  exact_mod_cast h

private lemma harmonic_419_lt : (harmonic 419 : ℚ) < 7 :=
  harmonic_lt_via_128 (b := 419) (target := 7) (r := 3 / 2)
    (by omega) (by norm_num) 4 (by omega) (by norm_num) (by norm_num)

private lemma harmonic_599_lt : (harmonic 599 : ℚ) < 35 / 4 :=
  harmonic_lt_via_128 (b := 599) (target := 35 / 4) (r := 2)
    (by omega) (by norm_num) 4 (by omega) (by norm_num) (by norm_num)

private lemma harmonic_1673_lt : (harmonic 1673 : ℚ) < 39 / 4 :=
  harmonic_lt_via_128 (b := 1673) (target := 39 / 4) (r := 3)
    (by omega) (by norm_num) 8 (by omega) (by norm_num) (by norm_num)

private lemma harmonic_5499_lt : (harmonic 5499 : ℚ) < 43 / 4 :=
  harmonic_lt_via_128 (b := 5499) (target := 43 / 4) (r := 4)
    (by omega) (by norm_num) 8 (by omega) (by norm_num) (by norm_num)

private lemma harmonic_70000_lt : (harmonic 70000 : ℚ) < 47 / 4 :=
  harmonic_lt_via_128 (b := 70000) (target := 47 / 4) (r := 631 / 100)
    (by omega) (by norm_num) 16 (by omega) (by norm_num) (by norm_num)

private lemma harmonic_190000_lt : (harmonic 190000 : ℚ) < 51 / 4 :=
  harmonic_lt_via_128 (b := 190000) (target := 51 / 4) (r := 731 / 100)
    (by omega) (by norm_num) 16 (by omega) (by norm_num) (by norm_num)

/-! ### Part 4: Main Exported Theorems -/

/-- Unconditional downward closure for all `1 ≤ N < 420`. -/
theorem small_N_downward (N k : ℕ) (hN1 : 1 ≤ N) (hN : N < 420) (hk1 : 1 ≤ k)
    (hrep : ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = ((k + 1 : ℕ) : ℚ)) :
    ∃ B ⊆ Finset.Icc 1 N, ∑ n ∈ B, (1 : ℚ) / n = (k : ℚ) := by
  obtain ⟨A, hA, hAsum⟩ := hrep
  have hk_le_H : ((k + 1 : ℕ) : ℚ) ≤ harmonic N := by
    rw [← hAsum]
    exact sum_subset_Icc_le_harmonic hA
  have hH_lt : (harmonic N : ℚ) < 7 :=
    lt_of_le_of_lt (harmonic_mono (by omega : N ≤ 419)) harmonic_419_lt
  have hk_lt_6 : k < 6 := by
    have hq : ((k + 1 : ℕ) : ℚ) < ((7 : ℕ) : ℚ) := by
      have h7 : ((7 : ℕ) : ℚ) = 7 := by norm_num
      linarith
    have hn : k + 1 < 7 := Nat.cast_lt.mp hq
    omega
  interval_cases k
  · exact rep_mono hN1 rep_1
  · have h6 : 6 ≤ N := by
      by_contra hlt
      have : (harmonic N : ℚ) < 3 :=
        lt_of_le_of_lt (harmonic_mono (by omega : N ≤ 5)) harmonic_5_lt
      norm_num at hk_le_H
      linarith
    exact rep_mono h6 rep_2
  · have h24 : 24 ≤ N := by
      by_contra hlt
      have : (harmonic N : ℚ) < 4 :=
        lt_of_le_of_lt (harmonic_mono (by omega : N ≤ 23)) harmonic_23_lt
      norm_num at hk_le_H
      linarith
    exact rep_mono h24 rep_3
  · have h80 : 80 ≤ N := by
      by_contra hlt
      have : (harmonic N : ℚ) < 5 :=
        lt_of_le_of_lt (harmonic_mono (by omega : N ≤ 79)) harmonic_79_lt
      norm_num at hk_le_H
      linarith
    exact rep_mono h80 rep_4
  · have h207 : 207 ≤ N := by
      by_contra hlt
      have : (harmonic N : ℚ) < 6 :=
        lt_of_le_of_lt (harmonic_mono (by omega : N ≤ 206)) harmonic_206_lt
      norm_num at hk_le_H
      linarith
    exact rep_mono h207 rep_5

/-- Explicit representability for `420 ≤ N ≤ 190000` whenever `1 ≤ k ≤ H_N - 11/4`. -/
theorem medium_N_representable (N k : ℕ) (hN : 420 ≤ N) (hN_hi : N ≤ 190000)
    (hk1 : 1 ≤ k) (hk : (k : ℚ) ≤ (harmonic N : ℚ) - (11 : ℚ) / 4) :
    ∃ B ⊆ Finset.Icc 1 N, ∑ n ∈ B, (1 : ℚ) / n = (k : ℚ) := by
  have hH_lt : (harmonic N : ℚ) < 51 / 4 :=
    lt_of_le_of_lt (harmonic_mono hN_hi) harmonic_190000_lt
  have hk_lt_10 : k < 10 := by
    have hq : (k : ℚ) < (10 : ℕ) := by push_cast; linarith
    exact Nat.cast_lt.mp hq
  interval_cases k
  · exact rep_mono (by omega : 1 ≤ N) rep_1
  · exact rep_mono (by omega : 6 ≤ N) rep_2
  · exact rep_mono (by omega : 24 ≤ N) rep_3
  · exact rep_mono (by omega : 80 ≤ N) rep_4
  · exact rep_mono (by omega : 207 ≤ N) rep_5
  · have h600 : 600 ≤ N := by
      by_contra hlt
      have : (harmonic N : ℚ) < 35 / 4 :=
        lt_of_le_of_lt (harmonic_mono (by omega : N ≤ 599)) harmonic_599_lt
      norm_num at hk
      linarith
    exact rep_mono h600 rep_6
  · have h1674 : 1674 ≤ N := by
      by_contra hlt
      have : (harmonic N : ℚ) < 39 / 4 :=
        lt_of_le_of_lt (harmonic_mono (by omega : N ≤ 1673)) harmonic_1673_lt
      norm_num at hk
      linarith
    exact rep_mono h1674 rep_7
  · have h5500 : 5500 ≤ N := by
      by_contra hlt
      have : (harmonic N : ℚ) < 43 / 4 :=
        lt_of_le_of_lt (harmonic_mono (by omega : N ≤ 5499)) harmonic_5499_lt
      norm_num at hk
      linarith
    exact rep_mono h5500 rep_8
  · have h13000 : 13000 ≤ N := by
      by_contra hlt
      have : (harmonic N : ℚ) < 47 / 4 :=
        lt_of_le_of_lt (harmonic_mono (by omega : N ≤ 70000)) harmonic_70000_lt
      norm_num at hk
      linarith
    exact rep_mono h13000 rep_9

end Erdos308Ws53SmallWitnesses
