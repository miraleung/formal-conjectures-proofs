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

public import Erdos1189.Defs

@[expose] public section

open Filter Asymptotics

namespace Erdos1189

private lemma sum_inv_le_harmonic_from_two (M : Finset ℕ) (hgt : ∀ m ∈ M, 1 < m) :
    ∑ m ∈ M, (m : ℝ)⁻¹ ≤ ∑ j ∈ Finset.Icc 2 (M.card + 1), (j : ℝ)⁻¹ := by
  set I := Finset.Icc 2 (M.card + 1)
  have hcard_I : I.card = M.card := by
    simp [I]
  set M₁ := M ∩ I
  set M₂ := M \ I
  set R := I \ M
  have hdisj_M : Disjoint M₁ M₂ := disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
  have hM_union : M₁ ∪ M₂ = M := by
    ext x
    simp only [M₁, M₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj_I : Disjoint M₁ R := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hI_union : M₁ ∪ R = I := by
    ext x
    simp only [M₁, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hM_split : ∑ m ∈ M, (m : ℝ)⁻¹ = (∑ m ∈ M₁, (m : ℝ)⁻¹) + ∑ m ∈ M₂, (m : ℝ)⁻¹ := by
    rw [← Finset.sum_union hdisj_M, hM_union]
  have hI_split : ∑ j ∈ I, (j : ℝ)⁻¹ = (∑ j ∈ M₁, (j : ℝ)⁻¹) + ∑ j ∈ R, (j : ℝ)⁻¹ := by
    rw [← Finset.sum_union hdisj_I, hI_union]
  have hcard_eq : M₂.card = R.card := by
    have h1 : M₁.card + M₂.card = M.card := by
      rw [← Finset.card_union_of_disjoint hdisj_M, hM_union]
    have h2 : M₁.card + R.card = I.card := by
      rw [← Finset.card_union_of_disjoint hdisj_I, hI_union]
    omega
  have hM2_le : ∑ m ∈ M₂, (m : ℝ)⁻¹ ≤ (M₂.card : ℝ) * ((M.card + 1 : ℕ) : ℝ)⁻¹ := by
    calc ∑ m ∈ M₂, (m : ℝ)⁻¹
        ≤ ∑ _m ∈ M₂, ((M.card + 1 : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_mem := Finset.mem_sdiff.mp hm
          have hm_gt1 : 2 ≤ m := hgt m hm_mem.1
          have hm_notI := hm_mem.2
          simp only [I, Finset.mem_Icc] at hm_notI
          have hle : M.card + 1 ≤ m := by omega
          have hpos : (0 : ℝ) < ((M.card + 1 : ℕ) : ℝ) := by positivity
          exact inv_anti₀ hpos (by exact_mod_cast hle)
      _ = (M₂.card : ℝ) * ((M.card + 1 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hR_ge : (R.card : ℝ) * ((M.card + 1 : ℕ) : ℝ)⁻¹ ≤ ∑ j ∈ R, (j : ℝ)⁻¹ := by
    calc (R.card : ℝ) * ((M.card + 1 : ℕ) : ℝ)⁻¹
        = ∑ _j ∈ R, ((M.card + 1 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ R, (j : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          exact inv_anti₀ hj_pos (by exact_mod_cast hjI.2)
  rw [hM_split, hI_split, hcard_eq] at *
  linarith

private lemma harmonic_from_two_le_log (k : ℕ) :
    ∑ j ∈ Finset.Icc 2 (k + 1), (j : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ n ih =>
    have hsplit : Finset.Icc 2 (n + 1 + 1) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 2 ∉ Finset.Icc 2 (n + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hstep : ((n + 2 : ℕ) : ℝ)⁻¹ ≤
        Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
      have hsub : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -((n + 2 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp
        ring
      linarith
    have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by norm_cast
    rw [hcast]
    linarith

private lemma bddAbove_reciprocalSums (k : ℕ) :
    BddAbove {s : ℝ | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧
      s = ∑ m ∈ M, (m : ℝ)⁻¹} := by
  refine ⟨Real.log ((k + 1 : ℕ) : ℝ), ?_⟩
  rintro s ⟨M, hM, hcard, rfl⟩
  calc ∑ m ∈ M, (m : ℝ)⁻¹
      ≤ ∑ j ∈ Finset.Icc 2 (M.card + 1), (j : ℝ)⁻¹ :=
        sum_inv_le_harmonic_from_two M hM.1.1
    _ = ∑ j ∈ Finset.Icc 2 (k + 1), (j : ℝ)⁻¹ := by rw [hcard]
    _ ≤ Real.log ((k + 1 : ℕ) : ℝ) := harmonic_from_two_le_log k

lemma maxReciprocalSum_nonneg (k : ℕ) : 0 ≤ maxReciprocalSum k := by
  unfold maxReciprocalSum
  refine Real.sSup_nonneg ?_
  rintro s ⟨M, _, _, rfl⟩
  exact Finset.sum_nonneg fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m)

lemma maxReciprocalSum_le_two_mul_log {k : ℕ} (hk : 2 ≤ k) :
    maxReciprocalSum k ≤ 2 * Real.log (k : ℝ) := by
  unfold maxReciprocalSum
  have hlog_nn : 0 ≤ 2 * Real.log (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith [Real.log_nonneg h1]
  refine Real.sSup_le ?_ hlog_nn
  rintro s ⟨M, hM, hcard, rfl⟩
  have h1 : ∑ m ∈ M, (m : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
    calc ∑ m ∈ M, (m : ℝ)⁻¹
        ≤ ∑ j ∈ Finset.Icc 2 (M.card + 1), (j : ℝ)⁻¹ :=
          sum_inv_le_harmonic_from_two M hM.1.1
      _ = ∑ j ∈ Finset.Icc 2 (k + 1), (j : ℝ)⁻¹ := by rw [hcard]
      _ ≤ Real.log ((k + 1 : ℕ) : ℝ) := harmonic_from_two_le_log k
  have hsq : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : k + 1 ≤ k * k := by nlinarith
    exact_mod_cast (by simpa [sq] using this : k + 1 ≤ k ^ 2)
  have h2 : Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    have h := Real.log_le_log (by positivity) hsq
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  exact le_trans h1 h2

private lemma exists_zmod_crt {a b : ℕ} (hcop : Nat.Coprime a b) (r s : ℤ) :
    ∃ z : ℤ, z ≡ r [ZMOD a] ∧ z ≡ s [ZMOD b] := by
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  refine ⟨r * ((b : ℤ) * Nat.gcdB a b) + s * ((a : ℤ) * Nat.gcdA a b), ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨(r - s) * Nat.gcdA a b, ?_⟩
    linear_combination r * hbez
  · rw [Int.modEq_iff_dvd]
    refine ⟨(s - r) * Nat.gcdB a b, ?_⟩
    linear_combination s * hbez

private lemma card_filter_mod_two_pow_le (r j c : ℕ) (hj : j ≤ r) (b : ℤ) :
    ((Finset.range (2 ^ r)).filter
      (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b [ZMOD (2 ^ j : ℕ)])).card ≤ 2 ^ (r - j) := by
  set S := (Finset.range (2 ^ r)).filter
    (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b [ZMOD (2 ^ j : ℕ)])
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
  have hcop : Nat.Coprime (2 ^ j) 3 := (by decide : Nat.Coprime 2 3).pow_left j
  have hcard : S.card ≤ (Finset.range (2 ^ (r - j))).card := by
    refine Finset.card_le_card_of_injOn (fun u => u / 2 ^ j) ?_ ?_
    · intro u hu
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu ⊢
      rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.sub_add_cancel hj]
      exact hu.1
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
      dsimp only at heq
      have haux : ∀ x y : ℕ, x ≤ y →
          ((3 * x + c : ℕ) : ℤ) ≡ b [ZMOD (2 ^ j : ℕ)] →
          ((3 * y + c : ℕ) : ℤ) ≡ b [ZMOD (2 ^ j : ℕ)] →
          x / 2 ^ j = y / 2 ^ j → x = y := by
        intro x y hxy hx hy hdiv
        have hcong : ((3 * x + c : ℕ) : ℤ) ≡ ((3 * y + c : ℕ) : ℤ) [ZMOD (2 ^ j : ℕ)] :=
          hx.trans hy.symm
        rw [Int.modEq_iff_dvd] at hcong
        have hdiff : ((3 * y + c : ℕ) : ℤ) - ((3 * x + c : ℕ) : ℤ) =
            ((3 * (y - x) : ℕ) : ℤ) := by
          omega
        rw [hdiff] at hcong
        have hdvd_nat : 2 ^ j ∣ 3 * (y - x) := Int.ofNat_dvd.mp hcong
        have hdvd_sub : 2 ^ j ∣ y - x := hcop.dvd_of_dvd_mul_left hdvd_nat
        have hlt : y - x < 2 ^ j := by
          have h1 := Nat.div_add_mod x (2 ^ j)
          have h2 := Nat.div_add_mod y (2 ^ j)
          rw [hdiv] at h1
          have hm1 := Nat.mod_lt x hpos
          have hm2 := Nat.mod_lt y hpos
          omega
        rcases hdvd_sub with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hqne
          have : 2 ^ j ≤ 2 ^ j * q := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hqne)
          omega
        subst hq0
        simp at hq
        omega
      rcases le_total u₁ u₂ with hle | hle
      · exact haux u₁ u₂ hle hu₁.2 hu₂.2 heq
      · exact (haux u₂ u₁ hle hu₂.2 hu₁.2 heq.symm).symm
  simpa using hcard

private lemma card_filter_mod_three_mul_le (r d c : ℕ) (hd_pos : 0 < d) (hd : d ∣ 2 ^ r) (b : ℤ) :
    ((Finset.range (2 ^ r)).filter
      (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b [ZMOD (3 * d : ℕ)])).card ≤ 2 ^ r / d := by
  set S := (Finset.range (2 ^ r)).filter
    (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b [ZMOD (3 * d : ℕ)])
  have hcard : S.card ≤ (Finset.range (2 ^ r / d)).card := by
    refine Finset.card_le_card_of_injOn (fun u => u / d) ?_ ?_
    · intro u hu
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu ⊢
      rw [Nat.div_lt_iff_lt_mul hd_pos, Nat.div_mul_cancel hd]
      exact hu.1
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
      dsimp only at heq
      have haux : ∀ x y : ℕ, x ≤ y →
          ((3 * x + c : ℕ) : ℤ) ≡ b [ZMOD (3 * d : ℕ)] →
          ((3 * y + c : ℕ) : ℤ) ≡ b [ZMOD (3 * d : ℕ)] →
          x / d = y / d → x = y := by
        intro x y hxy hx hy hdiv
        have hcong : ((3 * x + c : ℕ) : ℤ) ≡ ((3 * y + c : ℕ) : ℤ) [ZMOD (3 * d : ℕ)] :=
          hx.trans hy.symm
        rw [Int.modEq_iff_dvd] at hcong
        have hdiff : ((3 * y + c : ℕ) : ℤ) - ((3 * x + c : ℕ) : ℤ) =
            ((3 * (y - x) : ℕ) : ℤ) := by
          omega
        rw [hdiff] at hcong
        have hdvd_nat : 3 * d ∣ 3 * (y - x) := Int.ofNat_dvd.mp hcong
        have hdvd_sub : d ∣ y - x := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp hdvd_nat
        have hlt : y - x < d := by
          have h1 := Nat.div_add_mod x d
          have h2 := Nat.div_add_mod y d
          rw [hdiv] at h1
          have hm1 := Nat.mod_lt x hd_pos
          have hm2 := Nat.mod_lt y hd_pos
          omega
        rcases hdvd_sub with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hqne
          have : d ≤ d * q := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hqne)
          omega
        subst hq0
        simp at hq
        omega
      rcases le_total u₁ u₂ with hle | hle
      · exact haux u₁ u₂ hle hu₁.2 hu₂.2 heq
      · exact (haux u₂ u₁ hle hu₂.2 hu₁.2 heq.symm).symm
  simpa using hcard

private def baseSet (r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 r).image (2 ^ ·) ∪ {3, 3 * 2 ^ (r - 1), 3 * 2 ^ r}

private lemma not_three_dvd_two_pow (j : ℕ) : ¬ 3 ∣ 2 ^ j := by
  intro hdvd
  have hcop : Nat.Coprime 3 (2 ^ j) := (by decide : Nat.Coprime 3 2).pow_right j
  have h1 : 3 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl hdvd
  omega

private lemma disjoint_baseSet_parts (r : ℕ) :
    Disjoint ((Finset.Icc 1 r).image (2 ^ ·)) ({3, 3 * 2 ^ (r - 1), 3 * 2 ^ r} : Finset ℕ) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  rcases Finset.mem_image.mp hm1 with ⟨j, _, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
  have h3 : 3 ∣ 2 ^ j := by
    rcases hm2 with h | h | h
    · rw [h]
    · rw [h]; exact dvd_mul_right 3 _
    · rw [h]; exact dvd_mul_right 3 _
  exact not_three_dvd_two_pow j h3

private lemma card_baseSet {r : ℕ} (hr : 2 ≤ r) : (baseSet r).card = r + 3 := by
  unfold baseSet
  rw [Finset.card_union_of_disjoint (disjoint_baseSet_parts r)]
  have h1 : ((Finset.Icc 1 r).image (2 ^ ·)).card = r := by
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num))]
    simp
  have h2 : ({3, 3 * 2 ^ (r - 1), 3 * 2 ^ r} : Finset ℕ).card = 3 := by
    have hp1 : 1 < 2 ^ (r - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hp2 : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, h2]

private lemma baseSet_dvd {r : ℕ} (hr : 2 ≤ r) : ∀ m ∈ baseSet r, m ∣ 3 * 2 ^ r := by
  intro m hm
  rcases Finset.mem_union.mp hm with hm1 | hm2
  · rcases Finset.mem_image.mp hm1 with ⟨j, hj, rfl⟩
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp hj).2) 3
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    rcases hm2 with rfl | rfl | rfl
    · exact dvd_mul_right 3 _
    · exact Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (by omega))
    · exact dvd_rfl

private lemma sum_inv_two_pow_Icc (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, ((2 ^ j : ℕ) : ℝ)⁻¹ = 1 - ((2 ^ r : ℕ) : ℝ)⁻¹ := by
  induction r with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have hpow : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by
      simp [pow_succ', Nat.cast_mul]
    rw [hpow]
    have hpos : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private lemma sum_inv_baseSet {r : ℕ} (hr : 2 ≤ r) :
    ∑ m ∈ baseSet r, (m : ℝ)⁻¹ = 4 / 3 := by
  unfold baseSet
  rw [Finset.sum_union (disjoint_baseSet_parts r)]
  rw [Finset.sum_image fun _ _ _ _ h => Nat.pow_right_injective (by norm_num) h]
  rw [sum_inv_two_pow_Icc r]
  have hp1 : 1 < 2 ^ (r - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp2 : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · have hpow : ((2 ^ r : ℕ) : ℝ) = 2 * ((2 ^ (r - 1) : ℕ) : ℝ) := by
      have : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      exact_mod_cast this
    push_cast
    rw [show ((2 : ℝ) ^ r) = ((2 ^ r : ℕ) : ℝ) by push_cast; rfl,
      show ((2 : ℝ) ^ (r - 1)) = ((2 ^ (r - 1) : ℕ) : ℝ) by push_cast; rfl, hpow]
    have hpos : ((2 ^ (r - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · simp only [Finset.mem_singleton]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

private lemma isCoveringSet_baseSet {r : ℕ} (hr : 2 ≤ r) : IsCoveringSet (baseSet r) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · rcases Finset.mem_image.mp hm1 with ⟨j, hj, rfl⟩
      have hj1 := (Finset.mem_Icc.mp hj).1
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
      have hp : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ 2 (by norm_num)
      have hp2 : 1 ≤ 2 ^ r := Nat.one_le_pow _ 2 (by norm_num)
      rcases hm2 with rfl | rfl | rfl <;> omega
  · let u1 : ℤ :=
      if (2 ^ (r - 1)) % 3 = 1 then ((2 ^ (r - 1) : ℕ) : ℤ) else 2 * ((2 ^ (r - 1) : ℕ) : ℤ)
    let u2 : ℤ := if (2 ^ r) % 3 = 2 then ((2 ^ r : ℕ) : ℤ) else 2 * ((2 ^ r : ℕ) : ℤ)
    let a : ℕ → ℤ := fun m =>
      if m = 3 then 0
      else if m = 3 * 2 ^ (r - 1) then u1
      else if m = 3 * 2 ^ r then u2
      else ((m / 2 : ℕ) : ℤ)
    refine ⟨a, fun z => ?_⟩
    by_cases h2r : ((2 ^ r : ℕ) : ℤ) ∣ z
    · -- z is divisible by 2^r; split on z % 3 ∈ {0, 1, 2}
      have hzmod : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hzmod with h0 | h1 | h2
      · refine ⟨3, Finset.mem_union_right _ (by simp), ?_⟩
        simp only [a, ↓reduceIte]
        rw [Int.modEq_iff_dvd]
        omega
      · refine ⟨3 * 2 ^ (r - 1), Finset.mem_union_right _ (by simp), ?_⟩
        have hne3 : 3 * 2 ^ (r - 1) ≠ 3 := by
          have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        simp only [a, hne3, ↓reduceIte]
        have hcop : Nat.Coprime 3 (2 ^ (r - 1)) := (by decide : Nat.Coprime 3 2).pow_right _
        have hmod3 : z ≡ u1 [ZMOD (3 : ℕ)] := by
          have hndvd : (2 ^ (r - 1)) % 3 ≠ 0 := fun h =>
            not_three_dvd_two_pow (r - 1) (Nat.dvd_of_mod_eq_zero h)
          have hcast : ((2 ^ (r - 1) : ℕ) : ℤ) % 3 = ((2 ^ (r - 1) % 3 : ℕ) : ℤ) := by norm_cast
          rw [Int.modEq_iff_dvd]
          dsimp only [u1]
          split_ifs with hc <;> omega
        have hmod2 : z ≡ u1 [ZMOD (2 ^ (r - 1) : ℕ)] := by
          have h2z : ((2 ^ (r - 1) : ℕ) : ℤ) ∣ z :=
            dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))) h2r
          have h2u : ((2 ^ (r - 1) : ℕ) : ℤ) ∣ u1 := by
            dsimp only [u1]
            split_ifs
            · exact dvd_rfl
            · exact dvd_mul_left _ 2
          rw [Int.modEq_iff_dvd]
          exact dvd_sub h2u h2z
        rw [Int.modEq_iff_dvd] at hmod3 hmod2 ⊢
        rw [Nat.cast_mul]
        exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).mul_dvd hmod3 hmod2
      · refine ⟨3 * 2 ^ r, Finset.mem_union_right _ (by simp), ?_⟩
        have hne1 : 3 * 2 ^ r ≠ 3 := by
          have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
          omega
        have hne2 : 3 * 2 ^ r ≠ 3 * 2 ^ (r - 1) := by
          have : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        simp only [a, hne1, hne2, ↓reduceIte]
        have hcop : Nat.Coprime 3 (2 ^ r) := (by decide : Nat.Coprime 3 2).pow_right _
        have hmod3 : z ≡ u2 [ZMOD (3 : ℕ)] := by
          have hndvd : (2 ^ r) % 3 ≠ 0 := fun h =>
            not_three_dvd_two_pow r (Nat.dvd_of_mod_eq_zero h)
          have hcast : ((2 ^ r : ℕ) : ℤ) % 3 = ((2 ^ r % 3 : ℕ) : ℤ) := by norm_cast
          rw [Int.modEq_iff_dvd]
          dsimp only [u2]
          split_ifs with hc <;> omega
        have hmod2 : z ≡ u2 [ZMOD (2 ^ r : ℕ)] := by
          have h2u : ((2 ^ r : ℕ) : ℤ) ∣ u2 := by
            dsimp only [u2]
            split_ifs
            · exact dvd_rfl
            · exact dvd_mul_left _ 2
          rw [Int.modEq_iff_dvd]
          exact dvd_sub h2u h2r
        rw [Int.modEq_iff_dvd] at hmod3 hmod2 ⊢
        rw [Nat.cast_mul]
        exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).mul_dvd hmod3 hmod2
    · -- z is not divisible by 2^r; covered by 2^(v+1) where v = v_2(z mod 2^r)
      have hpow_pos : (0 : ℤ) < ((2 ^ r : ℕ) : ℤ) := by positivity
      have hrem_nn : 0 ≤ z % ((2 ^ r : ℕ) : ℤ) := Int.emod_nonneg z hpow_pos.ne'
      have hrem_lt : z % ((2 ^ r : ℕ) : ℤ) < ((2 ^ r : ℕ) : ℤ) := Int.emod_lt_of_pos z hpow_pos
      have hrem_ne : z % ((2 ^ r : ℕ) : ℤ) ≠ 0 := fun h => h2r (Int.dvd_of_emod_eq_zero h)
      set w : ℕ := (z % ((2 ^ r : ℕ) : ℤ)).toNat
      have hw_cast : (w : ℤ) = z % ((2 ^ r : ℕ) : ℤ) := Int.toNat_of_nonneg hrem_nn
      have hw_pos : 0 < w := by omega
      have hw_lt : w < 2 ^ r := by omega
      set v : ℕ := w.factorization 2
      have hv_dvd : 2 ^ v ∣ w := Nat.ordProj_dvd w 2
      have hv_ndvd : ¬ 2 ^ (v + 1) ∣ w :=
        Nat.pow_succ_factorization_not_dvd hw_pos.ne' Nat.prime_two
      have hv_lt_r : v < r := by
        by_contra hge
        push Not at hge
        have : 2 ^ r ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hge
        have : 2 ^ v ≤ w := Nat.le_of_dvd hw_pos hv_dvd
        omega
      refine ⟨2 ^ (v + 1), Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨v + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩), ?_⟩
      have hne1 : 2 ^ (v + 1) ≠ 3 := fun h => not_three_dvd_two_pow (v + 1) (by rw [h])
      have hne2 : 2 ^ (v + 1) ≠ 3 * 2 ^ (r - 1) := fun h =>
        not_three_dvd_two_pow (v + 1) (by rw [h]; exact dvd_mul_right 3 _)
      have hne3 : 2 ^ (v + 1) ≠ 3 * 2 ^ r := fun h =>
        not_three_dvd_two_pow (v + 1) (by rw [h]; exact dvd_mul_right 3 _)
      simp only [a, hne1, hne2, hne3, ↓reduceIte]
      have hdiv2 : 2 ^ (v + 1) / 2 = 2 ^ v := by
        rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      rw [hdiv2]
      rcases hv_dvd with ⟨q, hq⟩
      have hq_odd : q % 2 = 1 := by
        by_contra heven
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        rcases h2q with ⟨t, rfl⟩
        exact hv_ndvd ⟨t, by rw [hq, pow_succ]; ring⟩
      have hw_cong : (w : ℤ) ≡ (2 ^ v : ℕ) [ZMOD (2 ^ (v + 1) : ℕ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-((q / 2 : ℕ) : ℤ), ?_⟩
        have hq_eq : q = 2 * (q / 2) + 1 := by omega
        have hnat : w = 2 ^ v + 2 ^ (v + 1) * (q / 2) := by
          conv_lhs => rw [hq, hq_eq]
          rw [pow_succ]
          ring
        push_cast [hnat]
        ring
      have hz_cong : z ≡ (w : ℤ) [ZMOD (2 ^ (v + 1) : ℕ)] := by
        have hz_mod : z ≡ (w : ℤ) [ZMOD (2 ^ r : ℕ)] := by
          rw [hw_cast]
          exact (Int.mod_modEq z _).symm
        exact Int.ModEq.of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))) hz_mod
      exact hz_cong.trans hw_cong

private lemma sum_two_pow_sub_Icc (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, 2 ^ (r - j) = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero]
    have hshift : ∑ j ∈ Finset.Icc 1 n, 2 ^ (n + 1 - j) =
        2 * ∑ j ∈ Finset.Icc 1 n, 2 ^ (n - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le := (Finset.mem_Icc.mp hj).2
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ']
    rw [hshift, ih, pow_succ']
    have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    omega

private lemma isIrreducibleCoveringSet_baseSet {r : ℕ} (hr : 2 ≤ r) :
    IsIrreducibleCoveringSet (baseSet r) := by
  refine ⟨isCoveringSet_baseSet hr, fun N hNsub hNcov => ?_⟩
  rcases hNcov with ⟨_, b, hb⟩
  set P2 := (Finset.Icc 1 r).image (2 ^ ·)
  set P3 : Finset ℕ := {3, 3 * 2 ^ (r - 1), 3 * 2 ^ r}
  have hN_le : N ⊆ baseSet r := hNsub.1
  obtain ⟨x, hxB, hxN⟩ := Finset.exists_of_ssubset hNsub
  have hmod3_empty : ∀ (c d : ℕ) (m : ℕ), c < 3 → m = 3 * d →
      (b m % 3).toNat ≠ c →
      ((Finset.range (2 ^ r)).filter
        (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b m [ZMOD (m : ℕ)])).card = 0 := by
    intro c d m hc hm hne
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hcong
    have h3 : ((3 * u + c : ℕ) : ℤ) ≡ b m [ZMOD (3 : ℕ)] :=
      Int.ModEq.of_dvd (Int.ofNat_dvd.mpr (by rw [hm]; exact dvd_mul_right 3 d)) hcong
    rw [Int.ModEq] at h3
    have hrem : ((3 * u + c : ℕ) : ℤ) % 3 = (c : ℤ) := by omega
    have hb_nn : 0 ≤ b m % 3 := Int.emod_nonneg _ (by norm_num)
    omega
  rcases Finset.mem_union.mp hxB with hx2 | hx3
  · -- Case 2: some power of 2, x = 2^j0, is missing from N
    rcases Finset.mem_image.mp hx2 with ⟨j₀, hj₀, rfl⟩
    set c₀ : ℕ := (b 3 % 3).toNat
    have hc₀_lt : c₀ < 3 := by
      have h1 : 0 ≤ b 3 % 3 := Int.emod_nonneg _ (by norm_num)
      have h2 : b 3 % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
      omega
    set C := (Finset.range 3).erase c₀
    have hC_card : C.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hc₀_lt), Finset.card_range]
    -- Count total covered pairs (c, u) ∈ C ×ˢ range (2^r)
    have hper_c : ∀ c ∈ C,
        2 ^ r ≤ (∑ j ∈ (Finset.Icc 1 r).erase j₀, 2 ^ (r - j)) +
          ((Finset.range (2 ^ r)).filter
            (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (3 * 2 ^ (r - 1))
              [ZMOD ((3 * 2 ^ (r - 1) : ℕ) : ℤ)])).card +
          ((Finset.range (2 ^ r)).filter
            (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (3 * 2 ^ r)
              [ZMOD ((3 * 2 ^ r : ℕ) : ℤ)])).card := by
      intro c hc
      have hc_lt : c < 3 := Finset.mem_range.mp (Finset.mem_of_mem_erase hc)
      have hc_ne : c ≠ c₀ := Finset.ne_of_mem_erase hc
      have hcov_u : Finset.range (2 ^ r) ⊆
          N.biUnion (fun m => (Finset.range (2 ^ r)).filter
            (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b m [ZMOD (m : ℕ)])) := by
        intro u hu
        obtain ⟨m, hmN, hmcong⟩ := hb (3 * u + c : ℕ)
        exact Finset.mem_biUnion.mpr ⟨m, hmN, Finset.mem_filter.mpr ⟨hu, hmcong⟩⟩
      have hsub_N : N ⊆ ((Finset.Icc 1 r).erase j₀).image (2 ^ ·) ∪ P3 := by
        intro m hm
        rcases Finset.mem_union.mp (hN_le hm) with hm2 | hm3
        · rcases Finset.mem_image.mp hm2 with ⟨j, hj, rfl⟩
          have hne : j ≠ j₀ := fun h => hxN (h ▸ hm)
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, rfl⟩)
        · exact Finset.mem_union_right _ hm3
      have h1 : 2 ^ r ≤ ∑ m ∈ (((Finset.Icc 1 r).erase j₀).image (2 ^ ·) ∪ P3),
          ((Finset.range (2 ^ r)).filter
            (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b m [ZMOD (m : ℕ)])).card := by
        calc 2 ^ r = (Finset.range (2 ^ r)).card := (Finset.card_range _).symm
          _ ≤ (N.biUnion (fun m => (Finset.range (2 ^ r)).filter
                (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b m [ZMOD (m : ℕ)]))).card :=
              Finset.card_le_card hcov_u
          _ ≤ ∑ m ∈ N, ((Finset.range (2 ^ r)).filter
                (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b m [ZMOD (m : ℕ)])).card :=
              Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum_of_subset hsub_N
      have hdisj : Disjoint (((Finset.Icc 1 r).erase j₀).image (2 ^ ·)) P3 :=
        (disjoint_baseSet_parts r).mono_left (Finset.image_subset_image (Finset.erase_subset _ _))
      rw [Finset.sum_union hdisj,
        Finset.sum_image fun _ _ _ _ h => Nat.pow_right_injective (by norm_num) h] at h1
      dsimp only at h1
      have hsum2 : ∑ j ∈ (Finset.Icc 1 r).erase j₀,
          ((Finset.range (2 ^ r)).filter
            (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (2 ^ j) [ZMOD ((2 ^ j : ℕ) : ℤ)])).card ≤
          ∑ j ∈ (Finset.Icc 1 r).erase j₀, 2 ^ (r - j) :=
        Finset.sum_le_sum fun j hj =>
          card_filter_mod_two_pow_le r j c (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).2 _
      have hp1 : 1 < 2 ^ (r - 1) := by
        have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hp2 : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hP3_sum : ∑ m ∈ P3, ((Finset.range (2 ^ r)).filter
          (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b m [ZMOD (m : ℕ)])).card =
          ((Finset.range (2 ^ r)).filter
            (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (3 * 2 ^ (r - 1))
              [ZMOD ((3 * 2 ^ (r - 1) : ℕ) : ℤ)])).card +
          ((Finset.range (2 ^ r)).filter
            (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (3 * 2 ^ r)
              [ZMOD ((3 * 2 ^ r : ℕ) : ℤ)])).card := by
        dsimp only [P3]
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · have h0 := hmod3_empty c 1 3 hc_lt (by norm_num) hc_ne.symm
          omega
        · simp only [Finset.mem_singleton]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      omega
    have hsum_C := Finset.sum_le_sum hper_c
    rw [Finset.sum_const, hC_card, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, hC_card, smul_eq_mul] at hsum_C
    -- Each of 3*2^(r-1) and 3*2^r hits at most one residue c ∈ C
    have hterm1 : ∑ c ∈ C, ((Finset.range (2 ^ r)).filter
        (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (3 * 2 ^ (r - 1))
          [ZMOD ((3 * 2 ^ (r - 1) : ℕ) : ℤ)])).card ≤ 2 := by
      set c₁ := (b (3 * 2 ^ (r - 1)) % 3).toNat
      have hzero : ∀ c ∈ C, c ≠ c₁ → ((Finset.range (2 ^ r)).filter
          (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (3 * 2 ^ (r - 1))
            [ZMOD ((3 * 2 ^ (r - 1) : ℕ) : ℤ)])).card = 0 := fun c hc hne =>
        hmod3_empty c (2 ^ (r - 1)) (3 * 2 ^ (r - 1))
          (Finset.mem_range.mp (Finset.mem_of_mem_erase hc)) rfl hne.symm
      by_cases hc₁ : c₁ ∈ C
      · rw [← Finset.add_sum_erase _ _ hc₁,
          Finset.sum_eq_zero fun c hc => hzero c (Finset.mem_of_mem_erase hc)
            (Finset.ne_of_mem_erase hc), add_zero]
        have h := card_filter_mod_three_mul_le r (2 ^ (r - 1)) c₁
          (Nat.pow_pos (by norm_num)) (Nat.pow_dvd_pow 2 (by omega)) (b (3 * 2 ^ (r - 1)))
        have hdiv : 2 ^ r / 2 ^ (r - 1) = 2 := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
          exact Nat.mul_div_cancel_left 2 (Nat.pow_pos (by norm_num))
        omega
      · rw [Finset.sum_eq_zero fun c hc => hzero c hc (fun h => hc₁ (h ▸ hc))]
        omega
    have hterm2 : ∑ c ∈ C, ((Finset.range (2 ^ r)).filter
        (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (3 * 2 ^ r)
          [ZMOD ((3 * 2 ^ r : ℕ) : ℤ)])).card ≤ 1 := by
      set c₂ := (b (3 * 2 ^ r) % 3).toNat
      have hzero : ∀ c ∈ C, c ≠ c₂ → ((Finset.range (2 ^ r)).filter
          (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (3 * 2 ^ r)
            [ZMOD ((3 * 2 ^ r : ℕ) : ℤ)])).card = 0 := fun c hc hne =>
        hmod3_empty c (2 ^ r) (3 * 2 ^ r)
          (Finset.mem_range.mp (Finset.mem_of_mem_erase hc)) rfl hne.symm
      by_cases hc₂ : c₂ ∈ C
      · rw [← Finset.add_sum_erase _ _ hc₂,
          Finset.sum_eq_zero fun c hc => hzero c (Finset.mem_of_mem_erase hc)
            (Finset.ne_of_mem_erase hc), add_zero]
        have h := card_filter_mod_three_mul_le r (2 ^ r) c₂
          (Nat.pow_pos (by norm_num)) dvd_rfl (b (3 * 2 ^ r))
        rw [Nat.div_self (Nat.pow_pos (by norm_num))] at h
        exact h
      · rw [Finset.sum_eq_zero fun c hc => hzero c hc (fun h => hc₂ (h ▸ hc))]
        omega
    have herase_sum : ∑ j ∈ (Finset.Icc 1 r).erase j₀, 2 ^ (r - j) + 2 ^ (r - j₀) = 2 ^ r - 1 := by
      rw [add_comm, Finset.add_sum_erase _ (fun j => 2 ^ (r - j)) hj₀, sum_two_pow_sub_Icc r]
    have hpow_ge1 : 1 ≤ 2 ^ (r - j₀) := Nat.one_le_pow _ 2 (by norm_num)
    have h2r_ge4 : 4 ≤ 2 ^ r := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  · -- Case 1: some multiple of 3 in P3 is missing from N
    set N3 := N ∩ P3
    have hN3_card : N3.card ≤ 2 := by
      have hsub : N3 ⊆ P3.erase x := by
        intro m hm
        exact Finset.mem_erase.mpr ⟨fun h => hxN (h ▸ (Finset.mem_inter.mp hm).1),
          (Finset.mem_inter.mp hm).2⟩
      have hP3_card : P3.card ≤ 3 := by
        calc P3.card ≤ 1 + 1 + 1 := by
              dsimp only [P3]
              exact le_trans (Finset.card_insert_le _ _)
                (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
          _ = 3 := by norm_num
      have : (P3.erase x).card = P3.card - 1 := Finset.card_erase_of_mem hx3
      have := Finset.card_le_card hsub
      omega
    set R3 := N3.image (fun m => (b m % 3).toNat)
    have hR3_lt : R3.card < 3 := lt_of_le_of_lt Finset.card_image_le (by omega)
    have hR3_sub : R3 ⊆ Finset.range 3 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨m, _, rfl⟩
      rw [Finset.mem_range]
      have h1 : 0 ≤ b m % 3 := Int.emod_nonneg _ (by norm_num)
      have h2 : b m % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
      omega
    obtain ⟨c, hc_mem, hc_notR⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := R3) (t := Finset.range 3) (by rwa [Finset.card_range])
    have hc_lt : c < 3 := Finset.mem_range.mp hc_mem
    have hcov_u : Finset.range (2 ^ r) ⊆
        (Finset.Icc 1 r).biUnion (fun j => (Finset.range (2 ^ r)).filter
          (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (2 ^ j) [ZMOD ((2 ^ j : ℕ) : ℤ)])) := by
      intro u hu
      obtain ⟨m, hmN, hmcong⟩ := hb (3 * u + c : ℕ)
      rcases Finset.mem_union.mp (hN_le hmN) with hm2 | hm3
      · rcases Finset.mem_image.mp hm2 with ⟨j, hj, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hu, hmcong⟩⟩
      · exfalso
        have hmN3 : m ∈ N3 := Finset.mem_inter.mpr ⟨hmN, hm3⟩
        have h3m : 3 ∣ m := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm3
          rcases hm3 with rfl | rfl | rfl
          · exact dvd_rfl
          · exact dvd_mul_right 3 _
          · exact dvd_mul_right 3 _
        have h3cong : ((3 * u + c : ℕ) : ℤ) ≡ b m [ZMOD (3 : ℕ)] :=
          Int.ModEq.of_dvd (Int.ofNat_dvd.mpr h3m) hmcong
        rw [Int.ModEq] at h3cong
        have hb_nn : 0 ≤ b m % 3 := Int.emod_nonneg _ (by norm_num)
        have hceq : (b m % 3).toNat = c := by omega
        exact hc_notR (Finset.mem_image.mpr ⟨m, hmN3, hceq⟩)
    have hbound : 2 ^ r ≤ ∑ j ∈ Finset.Icc 1 r, 2 ^ (r - j) := by
      calc 2 ^ r = (Finset.range (2 ^ r)).card := (Finset.card_range _).symm
        _ ≤ ((Finset.Icc 1 r).biUnion (fun j => (Finset.range (2 ^ r)).filter
              (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (2 ^ j) [ZMOD ((2 ^ j : ℕ) : ℤ)]))).card :=
            Finset.card_le_card hcov_u
        _ ≤ ∑ j ∈ Finset.Icc 1 r, ((Finset.range (2 ^ r)).filter
              (fun u => ((3 * u + c : ℕ) : ℤ) ≡ b (2 ^ j) [ZMOD ((2 ^ j : ℕ) : ℤ)])).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.Icc 1 r, 2 ^ (r - j) :=
            Finset.sum_le_sum fun j hj =>
              card_filter_mod_two_pow_le r j c (Finset.mem_Icc.mp hj).2 _
    rw [sum_two_pow_sub_Icc r] at hbound
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    omega

private lemma prime_split_irreducible {M' D : Finset ℕ} {m0 p : ℕ}
    (hM' : IsIrreducibleCoveringSet M') (hm0_mem : m0 ∈ M') (hm0_dvd : ∀ m ∈ M', m ∣ m0)
    (hp : p.Prime) (hp_ndvd : ¬ p ∣ m0) (hD_sub : D ⊆ m0.divisors) (hD_card : D.card = p)
    (hm0_D : m0 ∈ D) :
    let M := M'.erase m0 ∪ D.image (p * ·)
    IsIrreducibleCoveringSet M ∧
    M.card = M'.card - 1 + p ∧
    p * m0 ∈ M ∧
    (∀ m ∈ M, m ∣ p * m0) ∧
    ∑ m ∈ M, (m : ℝ)⁻¹ =
      (∑ m ∈ M', (m : ℝ)⁻¹) - (m0 : ℝ)⁻¹ + (p : ℝ)⁻¹ * ∑ d ∈ D, (d : ℝ)⁻¹ := by
  classical
  intro M
  have hp_pos : 0 < p := hp.pos
  have hp_gt1 : 1 < p := hp.one_lt
  have hcop_m0 : Nat.Coprime p m0 := hp.coprime_iff_not_dvd.mpr hp_ndvd
  have hdisj : Disjoint (M'.erase m0) (D.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
    exact hp_ndvd (dvd_trans (dvd_mul_right p d) (hm0_dvd (p * d) (Finset.mem_of_mem_erase hx1)))
  have hinj : Function.Injective (p * ·) := mul_right_injective₀ hp_pos.ne'
  have hcard : M.card = M'.card - 1 + p := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hm0_mem,
      Finset.card_image_of_injective _ hinj, hD_card]
  have hpm0_mem : p * m0 ∈ M :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m0, hm0_D, rfl⟩)
  have hdvd : ∀ m ∈ M, m ∣ p * m0 := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · exact dvd_mul_of_dvd_right (hm0_dvd m (Finset.mem_of_mem_erase hm1)) p
    · rcases Finset.mem_image.mp hm2 with ⟨d, hd, rfl⟩
      exact Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors (hD_sub hd))
  have hsum : ∑ m ∈ M, (m : ℝ)⁻¹ =
      (∑ m ∈ M', (m : ℝ)⁻¹) - (m0 : ℝ)⁻¹ + (p : ℝ)⁻¹ * ∑ d ∈ D, (d : ℝ)⁻¹ := by
    rw [Finset.sum_union hdisj, Finset.sum_erase_eq_sub hm0_mem,
      Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [Nat.cast_mul, mul_inv]
  have hgt1 : ∀ m ∈ M, 1 < m := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · exact hM'.1.1 m (Finset.mem_of_mem_erase hm1)
    · rcases Finset.mem_image.mp hm2 with ⟨d, hd, rfl⟩
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (hD_sub hd)
      nlinarith
  have hcov : IsCoveringSet M := by
    refine ⟨hgt1, ?_⟩
    rcases hM'.1.2 with ⟨a', ha'⟩
    let e : D ≃ Fin p := D.equivFin.trans (finCongr hD_card)
    have hex_c : ∀ d (hd : d ∈ D), ∃ c : ℤ,
        c ≡ a' m0 [ZMOD (d : ℕ)] ∧ c ≡ ((e ⟨d, hd⟩ : Fin p).val : ℤ) [ZMOD (p : ℕ)] := by
      intro d hd
      have hcop_dp : Nat.Coprime d p :=
        (hcop_m0.coprime_dvd_right (Nat.dvd_of_mem_divisors (hD_sub hd))).symm
      exact exists_zmod_crt hcop_dp (a' m0) ((e ⟨d, hd⟩ : Fin p).val : ℤ)
    let a : ℕ → ℤ := fun m =>
      if h : m / p ∈ D ∧ p ∣ m then (hex_c (m / p) h.1).choose else a' m
    refine ⟨a, fun z => ?_⟩
    obtain ⟨m, hmM', hzm⟩ := ha' z
    by_cases hmm0 : m = m0
    · subst hmm0
      have hz_nn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (by positivity)
      have hz_lt : z % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos z (by positivity)
      let j : Fin p := ⟨(z % (p : ℤ)).toNat, by omega⟩
      let d_sub : D := e.symm j
      set d : ℕ := d_sub.1
      have hd : d ∈ D := d_sub.2
      refine ⟨p * d, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩), ?_⟩
      have hdiv : (p * d) / p = d := Nat.mul_div_cancel_left d hp_pos
      have hcond : (p * d) / p ∈ D ∧ p ∣ p * d := ⟨by rw [hdiv]; exact hd, dvd_mul_right p d⟩
      have ha_spec : a (p * d) ≡ a' m [ZMOD (d : ℕ)] ∧
          a (p * d) ≡ ((e ⟨d, hd⟩ : Fin p).val : ℤ) [ZMOD (p : ℕ)] := by
        have hspec := (hex_c ((p * d) / p) hcond.1).choose_spec
        have ha_eq : a (p * d) = (hex_c ((p * d) / p) hcond.1).choose := by
          simp only [a, dite_eq_left hcond]
        rw [ha_eq]
        simpa [hdiv] using hspec
      have hmod_d : z ≡ a (p * d) [ZMOD (d : ℕ)] :=
        (Int.ModEq.of_dvd (Int.ofNat_dvd.mpr (Nat.dvd_of_mem_divisors (hD_sub hd))) hzm).trans
          ha_spec.1.symm
      have he_val : (e ⟨d, hd⟩ : Fin p) = j := e.apply_symm_apply j
      have hmod_p : z ≡ a (p * d) [ZMOD (p : ℕ)] := by
        have hz_j : z ≡ (j.val : ℤ) [ZMOD (p : ℕ)] := by
          rw [Int.ModEq]
          have : (j.val : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg hz_nn
          rw [this, Int.emod_emod]
        have h2 := ha_spec.2
        rw [he_val] at h2
        exact hz_j.trans h2.symm
      have hcop_pd : Nat.Coprime p d :=
        hcop_m0.coprime_dvd_right (Nat.dvd_of_mem_divisors (hD_sub hd))
      rw [Int.modEq_iff_dvd] at hmod_p hmod_d ⊢
      rw [Nat.cast_mul]
      exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_pd)).mul_dvd hmod_p hmod_d
    · refine ⟨m, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hmm0, hmM'⟩), ?_⟩
      have hndvd_m : ¬ p ∣ m := fun h => hp_ndvd (dvd_trans h (hm0_dvd m hmM'))
      have ha_eq : a m = a' m := by
        simp only [a]
        rw [dite_eq_right (fun h => hndvd_m h.2)]
      rw [ha_eq]
      exact hzm
  have hirr : ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N := by
    intro N hNsub hNcov
    rcases hNcov with ⟨_, b, hb⟩
    set N0 := N ∩ M'.erase m0
    set N1 := N ∩ D.image (p * ·)
    set R := N1.image (fun m => (b m % (p : ℤ)).toNat)
    have hR_sub : R ⊆ Finset.range p := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨m, _, rfl⟩
      rw [Finset.mem_range]
      have h1 : 0 ≤ b m % (p : ℤ) := Int.emod_nonneg _ (by positivity)
      have h2 : b m % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ (by positivity)
      omega
    by_cases hR_lt : R.card < p
    · -- Subcase A: some residue r0 mod p is missed by N1 → M'.erase m0 covers ℤ
      obtain ⟨r₀, hr₀_mem, hr₀_notR⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := R) (t := Finset.range p) (by rwa [Finset.card_range])
      have hr₀_lt : r₀ < p := Finset.mem_range.mp hr₀_mem
      have hcov' : IsCoveringSet (M'.erase m0) := by
        refine ⟨fun m hm => hM'.1.1 m (Finset.mem_of_mem_erase hm), b, fun y => ?_⟩
        obtain ⟨z, hzp, hzm0⟩ := exists_zmod_crt hcop_m0 (r₀ : ℤ) y
        obtain ⟨m, hmN, hzm⟩ := hb z
        rcases Finset.mem_union.mp (hNsub.1 hmN) with hm0 | hm1
        · exact ⟨m, hm0, hzm0.symm.of_dvd
            (Int.ofNat_dvd.mpr (hm0_dvd m (Finset.mem_of_mem_erase hm0))) |>.trans hzm⟩
        · exfalso
          rcases Finset.mem_image.mp hm1 with ⟨d, hd, rfl⟩
          have hzp_b : z ≡ b (p * d) [ZMOD (p : ℕ)] :=
            Int.ModEq.of_dvd (Int.ofNat_dvd.mpr (dvd_mul_right p d)) hzm
          have hr_eq : (r₀ : ℤ) ≡ b (p * d) [ZMOD (p : ℕ)] := hzp.symm.trans hzp_b
          rw [Int.ModEq] at hr_eq
          have h1 : 0 ≤ b (p * d) % (p : ℤ) := Int.emod_nonneg _ (by positivity)
          have h2 : (r₀ : ℤ) % (p : ℤ) = (r₀ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
          have htoNat : (b (p * d) % (p : ℤ)).toNat = r₀ := by omega
          exact hr₀_notR (Finset.mem_image.mpr ⟨p * d, Finset.mem_inter.mpr ⟨hmN, hm1⟩, htoNat⟩)
      exact hM'.2 (M'.erase m0) (Finset.erase_ssubset hm0_mem) hcov'
    · -- Subcase B: R.card = p, so N1 = D.image (p * ·) and some x ∈ M'.erase m0 is missing from N
      have hR_eq : R.card = p :=
        le_antisymm (le_trans (Finset.card_le_card hR_sub) (by simp)) (by omega)
      have hN1_sub : N1 ⊆ D.image (p * ·) := Finset.inter_subset_right
      have hN1_card : N1.card = p := by
        have h1 : p ≤ N1.card := hR_eq ▸ Finset.card_image_le
        have h2 : N1.card ≤ p := by
          calc N1.card ≤ (D.image (p * ·)).card := Finset.card_le_card hN1_sub
            _ = p := by rw [Finset.card_image_of_injective _ hinj, hD_card]
        omega
      have hN1_eq : N1 = D.image (p * ·) :=
        Finset.eq_of_subset_of_card_le hN1_sub
          (by rw [Finset.card_image_of_injective _ hinj, hD_card, hN1_card])
      have hinj_R : Set.InjOn (fun m => (b m % (p : ℤ)).toNat) (N1 : Set ℕ) :=
        Finset.injOn_of_card_image_eq (by rw [hR_eq, hN1_card])
      obtain ⟨x, hxM, hxN⟩ := Finset.exists_of_ssubset hNsub
      have hx0 : x ∈ M'.erase m0 := by
        rcases Finset.mem_union.mp hxM with hx0 | hx1
        · exact hx0
        · exfalso
          rw [← hN1_eq] at hx1
          exact hxN (Finset.mem_inter.mp hx1).1
      have hpm0_N1 : p * m0 ∈ N1 := by
        rw [hN1_eq]
        exact Finset.mem_image.mpr ⟨m0, hm0_D, rfl⟩
      set r_star : ℕ := (b (p * m0) % (p : ℤ)).toNat
      have hr_star_lt : r_star < p := by
        have h1 : 0 ≤ b (p * m0) % (p : ℤ) := Int.emod_nonneg _ (by positivity)
        have h2 : b (p * m0) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ (by positivity)
        omega
      let b' : ℕ → ℤ := fun m => if m = m0 then b (p * m0) else b m
      have hcov' : IsCoveringSet (M'.erase x) := by
        refine ⟨fun m hm => hM'.1.1 m (Finset.mem_of_mem_erase hm), b', fun y => ?_⟩
        obtain ⟨z, hzp, hzm0⟩ := exists_zmod_crt hcop_m0 (r_star : ℤ) y
        obtain ⟨m, hmN, hzm⟩ := hb z
        rcases Finset.mem_union.mp (hNsub.1 hmN) with hm0 | hm1
        · have hne_x : m ≠ x := fun h => hxN (h ▸ hmN)
          have hne_m0 : m ≠ m0 := Finset.ne_of_mem_erase hm0
          refine ⟨m, Finset.mem_erase.mpr ⟨hne_x, Finset.mem_of_mem_erase hm0⟩, ?_⟩
          simp only [b', hne_m0, ↓reduceIte]
          exact (hzm0.symm.of_dvd
            (Int.ofNat_dvd.mpr (hm0_dvd m (Finset.mem_of_mem_erase hm0)))).trans hzm
        · rcases Finset.mem_image.mp hm1 with ⟨d, hd, rfl⟩
          have hzp_b : z ≡ b (p * d) [ZMOD (p : ℕ)] :=
            Int.ModEq.of_dvd (Int.ofNat_dvd.mpr (dvd_mul_right p d)) hzm
          have hr_eq : (r_star : ℤ) ≡ b (p * d) [ZMOD (p : ℕ)] := hzp.symm.trans hzp_b
          rw [Int.ModEq] at hr_eq
          have h1 : 0 ≤ b (p * d) % (p : ℤ) := Int.emod_nonneg _ (by positivity)
          have h2 : (r_star : ℤ) % (p : ℤ) = (r_star : ℤ) :=
            Int.emod_eq_of_lt (by omega) (by omega)
          have htoNat : (b (p * d) % (p : ℤ)).toNat = r_star := by omega
          have hm_eq : p * d = p * m0 :=
            hinj_R (Finset.mem_inter.mpr ⟨hmN, hm1⟩) hpm0_N1 htoNat
          have hx_ne_m0 : m0 ≠ x := (Finset.ne_of_mem_erase hx0).symm
          refine ⟨m0, Finset.mem_erase.mpr ⟨hx_ne_m0, hm0_mem⟩, ?_⟩
          simp only [b', ↓reduceIte]
          rw [hm_eq] at hzm
          exact hzm0.symm.trans (Int.ModEq.of_dvd (Int.ofNat_dvd.mpr (dvd_mul_left m0 p)) hzm)
      exact hM'.2 (M'.erase x) (Finset.erase_ssubset (Finset.mem_of_mem_erase hx0)) hcov'
  exact ⟨⟨hcov, hirr⟩, hcard, hpm0_mem, hdvd, hsum⟩

private noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime n

private lemma nthPrime_prime (n : ℕ) : (nthPrime n).Prime :=
  Nat.prime_nth_prime n

private lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nthPrime_succ_le_two_mul (n : ℕ) : nthPrime (n + 1) ≤ 2 * nthPrime n := by
  have hp := nthPrime_prime n
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrime n) hp.ne_zero
  have hcount : n < Nat.count Nat.Prime q := by
    have h1 := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
    have h2 : Nat.count Nat.Prime (nthPrime n) < Nat.count Nat.Prime q :=
      Nat.count_strict_mono hp hq_gt
    unfold nthPrime at h2
    rw [h1] at h2
    exact h2
  have hle : nthPrime (n + 1) ≤ q := by
    unfold nthPrime
    calc Nat.nth Nat.Prime (n + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
          nthPrime_strictMono.monotone (by omega)
      _ = q := Nat.nth_count hq_prime
  exact le_trans hle hq_le

private lemma nthPrime_add_two_le (t : ℕ) : nthPrime (t + 2) ≤ 5 * 2 ^ t := by
  induction t with
  | zero =>
    simp [nthPrime, Nat.nth_prime_two_eq_five]
  | succ k ih =>
    have h1 := nthPrime_succ_le_two_mul (k + 2)
    have : k + 1 + 2 = k + 2 + 1 := by omega
    rw [this, pow_succ']
    omega

private lemma sq_mul_squarefree_decomp :
    ∀ n : ℕ, 1 ≤ n → ∃ s d : ℕ, 1 ≤ s ∧ 1 ≤ d ∧ Squarefree d ∧ n = s ^ 2 * d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsf : Squarefree n
    · exact ⟨1, n, le_rfl, hn, hsf, by simp⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      rcases hsf with ⟨p, hp, hpp⟩
      rcases hpp with ⟨m, hm⟩
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        omega
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p := hp.two_le
        have : 4 ≤ p * p := by nlinarith
        nlinarith
      obtain ⟨s, d, hs, hd, hdsf, hmeq⟩ := ih m hm_lt hm_pos
      refine ⟨p * s, d, by nlinarith [hp.two_le], hd, hdsf, ?_⟩
      rw [hm, hmeq]
      ring

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, ((s : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have haux : ∀ k : ℕ, 1 ≤ k →
      ∑ s ∈ Finset.Icc 1 k, ((s : ℝ) ^ 2)⁻¹ ≤ 2 - (k : ℝ)⁻¹ := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        norm_num
      | succ m =>
        have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by
          simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hnotmem]
        have hih := ih (by omega)
        have hstep : (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
            ((m + 1 : ℕ) : ℝ)⁻¹ - ((m + 2 : ℕ) : ℝ)⁻¹ := by
          have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
          have heq : ((m + 1 : ℕ) : ℝ)⁻¹ - ((m + 2 : ℕ) : ℝ)⁻¹ =
              (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))⁻¹ := by
            push_cast
            field_simp
            ring
          rw [heq]
          refine inv_anti₀ (mul_pos h1 h2) ?_
          push_cast
          nlinarith
        linarith
  cases N with
  | zero => simp
  | succ n =>
    have h := haux (n + 1) (by omega)
    have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith

private lemma log_succ_le_harmonic (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
      rw [Real.log_div h2.ne' h1.ne'] at h
      have heq : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp
        ring
      linarith
    have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by norm_cast
    rw [hcast]
    linarith

private lemma half_log_le_sum_inv_squarefree (N : ℕ) (hN : 1 ≤ N) :
    (1 / 2 : ℝ) * Real.log (N : ℝ) ≤
      ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (d : ℝ)⁻¹ := by
  set Q := (Finset.Icc 1 N).filter Squarefree
  have hlog : Real.log (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
    refine le_trans (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ N))
      (log_succ_le_harmonic N)
  have hsub : Finset.Icc 1 N ⊆
      (Finset.Icc 1 N ×ˢ Q).image (fun p : ℕ × ℕ => p.1 ^ 2 * p.2) := by
    intro n hn
    have hn_mem := Finset.mem_Icc.mp hn
    obtain ⟨s, d, hs, hd, hdsf, hneq⟩ := sq_mul_squarefree_decomp n hn_mem.1
    have hs_le : s ≤ N := by
      have : s ≤ s ^ 2 := by nlinarith
      have : s ^ 2 ≤ n := by rw [hneq]; exact Nat.le_mul_of_pos_right _ hd
      omega
    have hd_le : d ≤ N := by
      have : d ≤ n := by
        rw [hneq]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      omega
    exact Finset.mem_image.mpr ⟨(s, d),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs, hs_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd, hd_le⟩, hdsf⟩⟩, hneq.symm⟩
  have hsum_le : ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤
      (∑ s ∈ Finset.Icc 1 N, ((s : ℝ) ^ 2)⁻¹) * ∑ d ∈ Q, (d : ℝ)⁻¹ := by
    let g : ℕ × ℕ → ℕ := fun p => p.1 ^ 2 * p.2
    calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹
        ≤ ∑ n ∈ (Finset.Icc 1 N ×ˢ Q).image g, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
      _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Q, ((g p : ℕ) : ℝ)⁻¹ :=
          Finset.sum_image_le_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹)
            (g := g) fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
      _ = ∑ s ∈ Finset.Icc 1 N, ∑ d ∈ Q, ((s : ℝ) ^ 2)⁻¹ * (d : ℝ)⁻¹ := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Nat.cast_mul, Nat.cast_pow, mul_inv]
      _ = (∑ s ∈ Finset.Icc 1 N, ((s : ℝ) ^ 2)⁻¹) * ∑ d ∈ Q, (d : ℝ)⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  have hsq_le := sum_inv_sq_le_two N
  have hQ_nn : 0 ≤ ∑ d ∈ Q, (d : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  have hprod_le : (∑ s ∈ Finset.Icc 1 N, ((s : ℝ) ^ 2)⁻¹) * ∑ d ∈ Q, (d : ℝ)⁻¹ ≤
      2 * ∑ d ∈ Q, (d : ℝ)⁻¹ := by nlinarith
  linarith

private lemma factorial_sq_ge_pow (N : ℕ) : N ^ N ≤ (Nat.factorial N) ^ 2 := by
  have hprod1 : ∏ i ∈ Finset.range N, (i + 1) = Nat.factorial N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
  have hprod2 : ∏ i ∈ Finset.range N, (N - i) = Nat.factorial N := by
    have h := Finset.prod_range_reflect (fun i => i + 1) N
    rw [hprod1] at h
    rw [← h]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    omega
  calc N ^ N = ∏ _i ∈ Finset.range N, N := by simp
    _ ≤ ∏ i ∈ Finset.range N, ((i + 1) * (N - i)) := by
        refine Finset.prod_le_prod fun i hi => ?_
        have hiN := Finset.mem_range.mp hi
        have h1 : (i + 1) * (N - i) = N + i * (N - 1 - i) := by
          zify [show i ≤ N by omega, show 1 ≤ N by omega, show i ≤ N - 1 by omega]
          ring
        omega
    _ = (∏ i ∈ Finset.range N, (i + 1)) * ∏ i ∈ Finset.range N, (N - i) :=
        Finset.prod_mul_distrib
    _ = (Nat.factorial N) ^ 2 := by rw [hprod1, hprod2, sq]

private lemma legendre_mertens_lower (N : ℕ) (hN : 1 ≤ N) :
    (1 / 4 : ℝ) * Real.log (N : ℝ) ≤
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_ne : Nat.factorial N ≠ 0 := Nat.factorial_ne_zero N
  have hlog_lb : (N : ℝ) * Real.log (N : ℝ) ≤ 2 * Real.log ((Nat.factorial N : ℕ) : ℝ) := by
    have hpow : ((N ^ N : ℕ) : ℝ) ≤ (((Nat.factorial N) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast factorial_sq_ge_pow N
    have h := Real.log_le_log (by positivity) hpow
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have hfac_prod : Nat.factorial N =
      ∏ q ∈ (Nat.factorial N).primeFactors, q ^ (Nat.factorial N).factorization q :=
    Nat.prod_primeFactors_pow_factorization hfac_ne
  have hlog_fac : Real.log ((Nat.factorial N : ℕ) : ℝ) =
      ∑ q ∈ (Nat.factorial N).primeFactors,
        (((Nat.factorial N).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) := by
    conv_lhs => rw [hfac_prod]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro q hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hq_prime.ne_zero)
  have hpf_sub : (Nat.factorial N).primeFactors ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd := Nat.dvd_of_mem_primeFactors hq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq_prime.one_le, hq_prime.dvd_factorial.mp hq_dvd⟩, hq_prime⟩
  have hterm_le : ∀ q ∈ (Nat.factorial N).primeFactors,
      (((Nat.factorial N).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        2 * (N : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) := by
    intro q hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : 2 ≤ q := hq_prime.two_le
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_prime.one_le)
    have hval_le : (((Nat.factorial N).factorization q : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (q : ℝ) := by
      have hnat := Nat.factorization_factorial_le_div_pred hq_prime N
      have h1 : (((Nat.factorial N).factorization q : ℕ) : ℝ) ≤
          (N : ℝ) / ((q - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hq1_pos]
        have hmul : (Nat.factorial N).factorization q * (q - 1) ≤ N :=
          le_trans (Nat.mul_le_mul_right (q - 1) hnat) (Nat.div_mul_le_self N (q - 1))
        exact_mod_cast hmul
      have h2 : (N : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (q : ℝ) := by
        rw [div_le_div_iff₀ hq1_pos hq_pos]
        have hq_sub : (q : ℝ) ≤ 2 * ((q - 1 : ℕ) : ℝ) := by
          have : q ≤ 2 * (q - 1) := by omega
          exact_mod_cast this
        nlinarith
      exact le_trans h1 h2
    calc (((Nat.factorial N).factorization q : ℕ) : ℝ) * Real.log (q : ℝ)
        ≤ (2 * (N : ℝ) / (q : ℝ)) * Real.log (q : ℝ) := by gcongr
      _ = 2 * (N : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) := by ring
  have hlog_ub : Real.log ((Nat.factorial N : ℕ) : ℝ) ≤
      2 * (N : ℝ) * ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) := by
    rw [hlog_fac, Finset.mul_sum]
    calc ∑ q ∈ (Nat.factorial N).primeFactors,
            (((Nat.factorial N).factorization q : ℕ) : ℝ) * Real.log (q : ℝ)
        ≤ ∑ q ∈ (Nat.factorial N).primeFactors,
            2 * (N : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
            2 * (N : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hpf_sub fun q hq _ => ?_
          have hq_prime := (Finset.mem_filter.mp hq).2
          have hlog_nn : 0 ≤ Real.log (q : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hq_prime.one_le)
          positivity
  nlinarith

private noncomputable def splitSize (T : ℕ) : ℕ :=
  5 + ∑ t ∈ Finset.range T, (nthPrime (t + 2) - 1)

private noncomputable def stageMod (r T : ℕ) : ℕ :=
  3 * 2 ^ r * ∏ t ∈ Finset.range T, nthPrime (t + 2)

private lemma nthPrime_not_dvd_stageMod (r T : ℕ) :
    ¬ nthPrime (T + 2) ∣ stageMod r T := by
  intro hdvd
  have hp := nthPrime_prime (T + 2)
  have hgt3 : 3 < nthPrime (T + 2) := by
    have : nthPrime 1 < nthPrime (T + 2) := nthPrime_strictMono (by omega)
    simpa [nthPrime, Nat.nth_prime_one_eq_three] using this
  have hgt2 : 2 < nthPrime (T + 2) := by omega
  unfold stageMod at hdvd
  rcases hp.dvd_mul.mp hdvd with h32 | hprod
  · rcases hp.dvd_mul.mp h32 with h3 | h2
    · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have h2' : nthPrime (T + 2) ∣ 2 := hp.dvd_of_dvd_pow h2
      have := Nat.le_of_dvd (by norm_num) h2'; omega
  · obtain ⟨t, ht, hpt⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
    have ht_lt := Finset.mem_range.mp ht
    have heq := (Nat.prime_dvd_prime_iff_eq hp (nthPrime_prime (t + 2))).mp hpt
    have hlt : nthPrime (t + 2) < nthPrime (T + 2) := nthPrime_strictMono (by omega)
    omega

private lemma stageMod_ge (r T : ℕ) (hr : 2 ≤ r) : 12 * 2 ^ T ≤ stageMod r T := by
  unfold stageMod
  have h2r : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hprod : 2 ^ T ≤ ∏ t ∈ Finset.range T, nthPrime (t + 2) := by
    calc 2 ^ T = ∏ _t ∈ Finset.range T, 2 := by simp
      _ ≤ ∏ t ∈ Finset.range T, nthPrime (t + 2) :=
          Finset.prod_le_prod fun t _ => (nthPrime_prime (t + 2)).two_le
  calc 12 * 2 ^ T = 3 * 4 * 2 ^ T := by ring
    _ ≤ 3 * 2 ^ r * ∏ t ∈ Finset.range T, nthPrime (t + 2) := by gcongr

private lemma card_divisors_stageMod_ge (r T : ℕ) (hr : 2 ≤ r) :
    6 * 2 ^ T ≤ (stageMod r T).divisors.card := by
  induction T with
  | zero =>
    unfold stageMod
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, pow_zero]
    have hcop : Nat.Coprime 3 (2 ^ r) := (by decide : Nat.Coprime 3 2).pow_right r
    rw [hcop.card_divisors_mul, Nat.Prime.divisors Nat.prime_three,
      Finset.card_pair (by norm_num), Nat.divisors_prime_pow Nat.prime_two,
      Finset.card_map, Finset.card_range]
    omega
  | succ k ih =>
    have hstep : stageMod r (k + 1) = stageMod r k * nthPrime (k + 2) := by
      unfold stageMod
      rw [Finset.prod_range_succ]
      ring
    have hp := nthPrime_prime (k + 2)
    have hcop : Nat.Coprime (stageMod r k) (nthPrime (k + 2)) :=
      (hp.coprime_iff_not_dvd.mpr (nthPrime_not_dvd_stageMod r k)).symm
    rw [hstep, hcop.card_divisors_mul, hp.divisors, Finset.card_pair hp.ne_one.symm, pow_succ]
    omega

private lemma squarefree_le_nthPrime_dvd_stageMod (r T d : ℕ) (hr : 2 ≤ r)
    (hd1 : 1 ≤ d) (hd_le : d ≤ nthPrime (T + 1)) (hdsf : Squarefree d) :
    d ∣ stageMod r T := by
  have hd_ne : d ≠ 0 := by omega
  have hprod_pf : ∏ q ∈ d.primeFactors, q = d := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd_ne]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_ndvd : ¬ q * q ∣ d := (Nat.squarefree_iff_prime_squarefree.mp hdsf) q hq_prime
    have hval1 : d.factorization q = 1 := by
      have hge1 : 1 ≤ d.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      have hle1 : d.factorization q ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ d.factorization q := by omega
        have : q ^ 2 ∣ d := dvd_trans (Nat.pow_dvd_pow q h2) (Nat.ordProj_dvd d q)
        exact hq_ndvd (by simpa [sq] using this)
      omega
    rw [hval1, pow_one]
  rw [← hprod_pf]
  have hprod_dvd : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q ∣ stageMod r T) →
      (∏ q ∈ s, q) ∣ stageMod r T := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have ha_info := hs a (Finset.mem_insert_self a s)
      have hs_dvd := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes ha_info.1 (hs q (Finset.mem_insert_of_mem hq)).1).mpr
            (fun heq => ha (heq ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd ha_info.2 hs_dvd
  refine hprod_dvd d.primeFactors fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, ?_⟩
  have hq_prime := Nat.prime_of_mem_primeFactors hq
  have hq_le : q ≤ nthPrime (T + 1) := le_trans (Nat.le_of_dvd (by omega)
    (Nat.dvd_of_mem_primeFactors hq)) hd_le
  set idx := Nat.count Nat.Prime q
  have hq_eq : nthPrime idx = q := Nat.nth_count hq_prime
  have hidx_le : idx ≤ T + 1 := by
    by_contra hgt
    have : nthPrime (T + 1) < nthPrime idx := nthPrime_strictMono (by omega)
    omega
  unfold stageMod
  by_cases h0 : idx = 0
  · rw [← hq_eq, h0, show nthPrime 0 = 2 from Nat.nth_prime_zero_eq_two]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_trans (by norm_num : 2 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 hr)) 3) _
  · by_cases h1 : idx = 1
    · rw [← hq_eq, h1, show nthPrime 1 = 3 from Nat.nth_prime_one_eq_three]
      exact dvd_mul_of_dvd_left (dvd_mul_right 3 _) _
    · rw [← hq_eq]
      refine dvd_mul_of_dvd_right ?_ _
      have ht_mem : idx - 2 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
      have hteq : idx - 2 + 2 = idx := by omega
      rw [← hteq]
      exact Finset.dvd_prod_of_mem (fun t => nthPrime (t + 2)) ht_mem

private lemma exists_iterated_covering (r T : ℕ) (hr : 2 ≤ r) :
    ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧
      M.card = r + 3 + ∑ t ∈ Finset.range T, (nthPrime (t + 2) - 1) ∧
      stageMod r T ∈ M ∧ (∀ m ∈ M, m ∣ stageMod r T) ∧
      (4 / 3 : ℝ) + ∑ t ∈ Finset.range T,
        ((nthPrime (t + 2) : ℝ)⁻¹ *
          (∑ d ∈ (Finset.Icc 1 (nthPrime (t + 1))).filter Squarefree, (d : ℝ)⁻¹) -
          (stageMod r t : ℝ)⁻¹) ≤ ∑ m ∈ M, (m : ℝ)⁻¹ := by
  induction T with
  | zero =>
    refine ⟨baseSet r, isIrreducibleCoveringSet_baseSet hr, ?_, ?_, ?_, ?_⟩
    · simp [card_baseSet hr]
    · simp [stageMod, baseSet]
    · simpa [stageMod] using baseSet_dvd hr
    · simp [sum_inv_baseSet hr]
  | succ k ih =>
    obtain ⟨M', hM'_irr, hM'_card, hm0_mem, hm0_dvd, hM'_sum⟩ := ih
    set m0 := stageMod r k
    set p := nthPrime (k + 2)
    have hp : p.Prime := nthPrime_prime (k + 2)
    have hp_ndvd : ¬ p ∣ m0 := nthPrime_not_dvd_stageMod r k
    set Q := (Finset.Icc 1 (nthPrime (k + 1))).filter Squarefree
    set S := insert m0 Q
    have hm0_pos : 0 < m0 := lt_of_lt_of_le (by positivity) (stageMod_ge r k hr)
    have hS_sub : S ⊆ m0.divisors := by
      intro d hd
      rw [Nat.mem_divisors]
      rcases Finset.mem_insert.mp hd with rfl | hdQ
      · exact ⟨dvd_rfl, hm0_pos.ne'⟩
      · have hmem := Finset.mem_filter.mp hdQ
        have hicc := Finset.mem_Icc.mp hmem.1
        exact ⟨squarefree_le_nthPrime_dvd_stageMod r k d hr hicc.1 hicc.2 hmem.2, hm0_pos.ne'⟩
    have hS_card : S.card ≤ p := by
      have hQ_le : Q.card ≤ nthPrime (k + 1) := by
        calc Q.card ≤ (Finset.Icc 1 (nthPrime (k + 1))).card := Finset.card_filter_le _ _
          _ = nthPrime (k + 1) := by simp
      have hlt : nthPrime (k + 1) < p := nthPrime_strictMono (by omega)
      have hS_ins : S.card ≤ Q.card + 1 := Finset.card_insert_le m0 Q
      omega
    have hdiv_ge : p ≤ m0.divisors.card := by
      have h1 : p ≤ 5 * 2 ^ k := nthPrime_add_two_le k
      have h2 : 6 * 2 ^ k ≤ m0.divisors.card := card_divisors_stageMod_ge r k hr
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    have hrem_le : p - S.card ≤ (m0.divisors \ S).card := by
      rw [Finset.card_sdiff_of_subset hS_sub]
      omega
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hrem_le
    set D := S ∪ U
    have hSU_disj : Disjoint S U :=
      Disjoint.mono_right hU_sub disjoint_sdiff_self_right
    have hD_sub : D ⊆ m0.divisors := Finset.union_subset hS_sub (hU_sub.trans Finset.sdiff_subset)
    have hD_card : D.card = p := by
      rw [Finset.card_union_of_disjoint hSU_disj, hU_card]
      omega
    have hm0_D : m0 ∈ D := Finset.mem_union_left _ (Finset.mem_insert_self m0 Q)
    have hQ_sub_D : Q ⊆ D := fun d hd => Finset.mem_union_left _ (Finset.mem_insert_of_mem hd)
    obtain ⟨hM_irr, hM_card, hpm0_mem, hM_dvd, hM_sum⟩ :=
      prime_split_irreducible hM'_irr hm0_mem hm0_dvd hp hp_ndvd hD_sub hD_card hm0_D
    have hmod_eq : p * m0 = stageMod r (k + 1) := by
      unfold m0 p stageMod
      rw [Finset.prod_range_succ]
      ring
    refine ⟨M'.erase m0 ∪ D.image (p * ·), hM_irr, ?_, hmod_eq ▸ hpm0_mem,
      fun m hm => hmod_eq ▸ hM_dvd m hm, ?_⟩
    · rw [hM_card, hM'_card, Finset.sum_range_succ]
      have hp1 : 1 ≤ p := hp.one_le
      omega
    · rw [hM_sum, Finset.sum_range_succ]
      have hQ_le_D : ∑ d ∈ Q, (d : ℝ)⁻¹ ≤ ∑ d ∈ D, (d : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hQ_sub_D fun _ _ _ => by positivity
      have hp_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      have hmul_le : (p : ℝ)⁻¹ * ∑ d ∈ Q, (d : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ * ∑ d ∈ D, (d : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hQ_le_D hp_nn
      linarith

private lemma sum_inv_stageMod_le (r T : ℕ) (hr : 2 ≤ r) :
    ∑ t ∈ Finset.range T, (stageMod r t : ℝ)⁻¹ ≤ 1 / 6 := by
  have hgeom : ∀ n : ℕ, ∑ t ∈ Finset.range n, ((2 ^ t : ℕ) : ℝ)⁻¹ ≤ 2 := by
    intro n
    have haux : ∀ m : ℕ, ∑ t ∈ Finset.range m, ((2 ^ t : ℕ) : ℝ)⁻¹ =
        2 - ((2 ^ m : ℕ) : ℝ)⁻¹ * 2 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
          simp [pow_succ', Nat.cast_mul]
        rw [hpow]
        have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
        ring
    rw [haux n]
    have hnn : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ * 2 := by positivity
    linarith
  calc ∑ t ∈ Finset.range T, (stageMod r t : ℝ)⁻¹
      ≤ ∑ t ∈ Finset.range T, ((12 * 2 ^ t : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact inv_anti₀ (by positivity) (by exact_mod_cast stageMod_ge r t hr)
    _ = (12 : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((2 ^ t : ℕ) : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv]
    _ ≤ (12 : ℝ)⁻¹ * 2 := by gcongr; exact hgeom T
    _ = 1 / 6 := by norm_num

private lemma exists_max_splitSize {k : ℕ} (hk : 5 ≤ k) :
    ∃ T : ℕ, splitSize T ≤ k ∧ k < splitSize (T + 1) := by
  have hgrow : ∀ T : ℕ, 5 + T ≤ splitSize T := by
    intro T
    unfold splitSize
    have h1 : T ≤ ∑ t ∈ Finset.range T, (nthPrime (t + 2) - 1) := by
      calc T = ∑ _t ∈ Finset.range T, 1 := by simp
        _ ≤ ∑ t ∈ Finset.range T, (nthPrime (t + 2) - 1) :=
            Finset.sum_le_sum fun t _ => by
              have := (nthPrime_prime (t + 2)).two_le
              omega
    omega
  have hne : ∃ T : ℕ, k < splitSize T := ⟨k, by have := hgrow k; omega⟩
  classical
  set T1 := Nat.find hne
  have hT1_gt : k < splitSize T1 := Nat.find_spec hne
  have hT1_pos : 0 < T1 := by
    by_contra h0
    have : T1 = 0 := by omega
    rw [this] at hT1_gt
    simp [splitSize] at hT1_gt
    omega
  refine ⟨T1 - 1, ?_, by rwa [Nat.sub_add_cancel hT1_pos]⟩
  have hnot := Nat.find_min hne (show T1 - 1 < T1 by omega)
  omega

lemma maxReciprocalSum_ge_const_mul_log {k : ℕ} (hk : 262144 ≤ k) :
    (1 / 64 : ℝ) * Real.log (k : ℝ) ≤ maxReciprocalSum k := by
  obtain ⟨T, hT_le, hT_lt⟩ := exists_max_splitSize (by omega : 5 ≤ k)
  have hT_pos : 1 ≤ T := by
    by_contra h0
    have : T = 0 := by omega
    subst this
    have h1 : splitSize (0 + 1) = 9 := by
      simp [splitSize, nthPrime, Nat.nth_prime_two_eq_five]
    omega
  set r := 2 + (k - splitSize T)
  have hr : 2 ≤ r := by omega
  obtain ⟨M, hM_irr, hM_card, _, _, hM_sum⟩ := exists_iterated_covering r T hr
  have hcard_eq : M.card = k := by
    rw [hM_card]
    dsimp only [r]
    unfold splitSize at hT_le ⊢
    omega
  have hmem : ∑ m ∈ M, (m : ℝ)⁻¹ ∈
      {s : ℝ | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧
        s = ∑ m ∈ M, (m : ℝ)⁻¹} := ⟨M, hM_irr, hcard_eq, rfl⟩
  have hle_sup : ∑ m ∈ M, (m : ℝ)⁻¹ ≤ maxReciprocalSum k :=
    le_csSup (bddAbove_reciprocalSums k) hmem
  -- Relate k to nthPrime T: k < 9 * (nthPrime T)^2
  have hk_lt_9sq : k < 9 * (nthPrime T) ^ 2 := by
    have hpT_ge : T + 2 ≤ nthPrime T := by
      have hall : ∀ m : ℕ, m + 2 ≤ nthPrime m := fun m => by
        induction m with
        | zero => simp [nthPrime, Nat.nth_prime_zero_eq_two]
        | succ n ih =>
          have hlt : nthPrime n < nthPrime (n + 1) := nthPrime_strictMono (Nat.lt_succ_self n)
          omega
      exact hall T
    have hstep1 : nthPrime (T + 1) ≤ 2 * nthPrime T := nthPrime_succ_le_two_mul T
    have hstep2 : nthPrime (T + 2) ≤ 2 * nthPrime (T + 1) := nthPrime_succ_le_two_mul (T + 1)
    have hsum_le : ∑ t ∈ Finset.range (T + 1), (nthPrime (t + 2) - 1) ≤
        (T + 1) * (4 * nthPrime T) := by
      calc ∑ t ∈ Finset.range (T + 1), (nthPrime (t + 2) - 1)
          ≤ ∑ _t ∈ Finset.range (T + 1), (4 * nthPrime T) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht_le : t + 2 ≤ T + 2 := by have := Finset.mem_range.mp ht; omega
            have := nthPrime_strictMono.monotone ht_le
            omega
        _ = (T + 1) * (4 * nthPrime T) := by simp
    have hsplit_le : splitSize (T + 1) ≤ 5 + 4 * (nthPrime T) ^ 2 := by
      unfold splitSize
      have hmul : (T + 1) * (4 * nthPrime T) ≤ 4 * (nthPrime T) ^ 2 := by
        rw [sq]
        nlinarith
      omega
    have hpT2 : 2 ≤ nthPrime T := (nthPrime_prime T).two_le
    nlinarith
  -- Bound main sum via squarefree harmonic + Bertrand + Legendre-Mertens
  have hmain : (1 / 4 : ℝ) * ∑ t ∈ Finset.range T,
      Real.log (nthPrime (t + 1) : ℝ) / (nthPrime (t + 1) : ℝ) ≤
      ∑ t ∈ Finset.range T, (nthPrime (t + 2) : ℝ)⁻¹ *
        ∑ d ∈ (Finset.Icc 1 (nthPrime (t + 1))).filter Squarefree, (d : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hp1 := nthPrime_prime (t + 1)
    have hp2 := nthPrime_prime (t + 2)
    have hsf := half_log_le_sum_inv_squarefree (nthPrime (t + 1)) hp1.one_le
    have hbert : (nthPrime (t + 2) : ℝ) ≤ 2 * (nthPrime (t + 1) : ℝ) := by
      exact_mod_cast nthPrime_succ_le_two_mul (t + 1)
    have hinv : (2 * (nthPrime (t + 1) : ℝ))⁻¹ ≤ (nthPrime (t + 2) : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast hp2.pos) hbert
    have hlog_nn : 0 ≤ Real.log (nthPrime (t + 1) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp1.one_le)
    calc (1 / 4 : ℝ) * (Real.log (nthPrime (t + 1) : ℝ) / (nthPrime (t + 1) : ℝ))
        = (2 * (nthPrime (t + 1) : ℝ))⁻¹ * ((1 / 2 : ℝ) * Real.log (nthPrime (t + 1) : ℝ)) := by
          field_simp
          ring
      _ ≤ (nthPrime (t + 2) : ℝ)⁻¹ * ((1 / 2 : ℝ) * Real.log (nthPrime (t + 1) : ℝ)) := by
          gcongr
      _ ≤ (nthPrime (t + 2) : ℝ)⁻¹ *
            ∑ d ∈ (Finset.Icc 1 (nthPrime (t + 1))).filter Squarefree, (d : ℝ)⁻¹ := by
          gcongr
  -- Relate ∑_{t < T} log(p(t+1))/p(t+1) to ∑_{q ≤ p(T) prime} log(q)/q - log(2)/2
  have hprimes_eq : (Finset.Icc 1 (nthPrime T)).filter Nat.Prime =
      (Finset.range (T + 1)).image nthPrime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hq_le⟩, hq_prime⟩
      refine ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hq_prime⟩
      by_contra hge
      have : nthPrime T < nthPrime (Nat.count Nat.Prime q) := nthPrime_strictMono (by omega)
      rw [show nthPrime (Nat.count Nat.Prime q) = q from Nat.nth_count hq_prime] at this
      omega
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨(nthPrime_prime i).one_le, nthPrime_strictMono.monotone (by omega)⟩,
        nthPrime_prime i⟩
  have hprime_sum :
      ∑ q ∈ (Finset.Icc 1 (nthPrime T)).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) =
      Real.log 2 / 2 +
        ∑ t ∈ Finset.range T, Real.log (nthPrime (t + 1) : ℝ) / (nthPrime (t + 1) : ℝ) := by
    rw [hprimes_eq, Finset.sum_image (fun _ _ _ _ h => nthPrime_strictMono.injective h),
      Finset.sum_range_succ']
    simp [nthPrime, Nat.nth_prime_zero_eq_two, add_comm]
  have hmertens := legendre_mertens_lower (nthPrime T) (nthPrime_prime T).one_le
  have herr := sum_inv_stageMod_le r T hr
  have hlog_pT : (1 / 2 : ℝ) * Real.log (k : ℝ) - (1 / 2 : ℝ) * Real.log 9 ≤
      Real.log (nthPrime T : ℝ) := by
    have hk_le : (k : ℝ) ≤ (9 : ℝ) * (nthPrime T : ℝ) ^ 2 := by exact_mod_cast hk_lt_9sq.le
    have hpT_pos : (0 : ℝ) < (nthPrime T : ℝ) := by exact_mod_cast (nthPrime_prime T).pos
    have h := Real.log_le_log (by positivity) hk_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h
    linarith
  have hsum_lower : (1 / 32 : ℝ) * Real.log (k : ℝ) - (1 / 32 : ℝ) * Real.log 9 -
      Real.log 2 / 8 ≤ ∑ m ∈ M, (m : ℝ)⁻¹ := by
    rw [Finset.sum_sub_distrib] at hM_sum
    linarith
  have hlog2_lt : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog9_lt : Real.log 9 < (2.8 : ℝ) := by
    have h9 : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have h := Real.log_le_log (by norm_num) h9
    rw [Real.log_pow, Nat.cast_ofNat] at h
    linarith
  have hlogk_ge : (12 : ℝ) ≤ Real.log (k : ℝ) := by
    have h218 : (2 : ℝ) ^ (18 : ℕ) ≤ (k : ℝ) := by
      have : 2 ^ 18 ≤ k := by omega
      exact_mod_cast this
    have h := Real.log_le_log (by positivity) h218
    rw [Real.log_pow, Nat.cast_ofNat] at h
    have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    linarith
  linarith


end Erdos1189
