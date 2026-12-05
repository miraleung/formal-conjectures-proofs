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

public import Mathlib

/-!
# Orthogonal Cosine Kernel Certificate for Green's Open Problem 35

This file defines a smooth, even, bounded 17-harmonic orthogonal cosine dual kernel `K` on
`[-1, 1]` and certifies its exact $L^2([-1, 1])$ energy together with sharp rational bounds.
-/

@[expose] public section

namespace Green35.Ws55

open MeasureTheory

/-- Number of orthogonal cosine harmonics in the dual kernel. -/
def M : ℕ := 17

/-- Orthogonal frequencies `ω_k = (4k + 3)π / 2`. -/
noncomputable def omega (k : ℕ) : ℝ := (4 * (k : ℝ) + 3) * Real.pi / 2

/-- Positive cosine coefficients `a_k = 4 / ((4k + 3)π)`. -/
noncomputable def coeff (k : ℕ) : ℝ := 4 / ((4 * (k : ℝ) + 3) * Real.pi)

/-- Smooth even dual kernel `K(u) = 1 + ∑_{k < M} a_k cos(ω_k u)`. -/
noncomputable def kernel (u : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range M, coeff k * Real.cos (omega k * u)

/-- Every cosine coefficient `coeff k` is strictly positive. -/
lemma coeff_pos (k : ℕ) : 0 < coeff k := by
  unfold coeff
  positivity

/-- The dual kernel `kernel` is continuous on `ℝ`. -/
lemma kernel_continuous : Continuous kernel := by
  unfold kernel
  fun_prop

/-- The dual kernel `kernel` is an even function. -/
lemma kernel_even (u : ℝ) : kernel (-u) = kernel u := by
  simp [kernel, mul_neg, Real.cos_neg]

/-- The dual kernel `kernel` is globally bounded on `ℝ`. -/
lemma kernel_bounded : ∃ C : ℝ, ∀ u : ℝ, |kernel u| ≤ C := by
  refine ⟨1 + ∑ k ∈ Finset.range M, coeff k, fun u => ?_⟩
  unfold kernel
  calc
    |1 + ∑ k ∈ Finset.range M, coeff k * Real.cos (omega k * u)|
      ≤ |1| + |∑ k ∈ Finset.range M, coeff k * Real.cos (omega k * u)| := abs_add_le _ _
    _ ≤ 1 + ∑ k ∈ Finset.range M, |coeff k * Real.cos (omega k * u)| := by
      rw [abs_one]
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 + ∑ k ∈ Finset.range M, coeff k := by
      gcongr with k _
      rw [abs_mul, abs_of_pos (coeff_pos k)]
      calc
        coeff k * |Real.cos (omega k * u)| ≤ coeff k * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (coeff_pos k).le
        _ = coeff k := mul_one _

/-- Exact integral of `cos (c * u)` over `[0, 1]` for nonzero `c`. -/
lemma integral_cos_mul_unit (c : ℝ) (hc : c ≠ 0) :
    ∫ u in (0 : ℝ)..1, Real.cos (c * u) = Real.sin c / c := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hc]
  simp [integral_cos, div_eq_inv_mul]

/-- Exact integral of `cos (omega k * u)` over `[0, 1]`. -/
lemma integral_cos_omega (k : ℕ) :
    ∫ u in (0 : ℝ)..1, Real.cos (omega k * u) = -2 / ((4 * (k : ℝ) + 3) * Real.pi) := by
  have hω : omega k ≠ 0 := by
    unfold omega
    positivity
  rw [integral_cos_mul_unit (omega k) hω]
  have hsin : Real.sin (omega k) = -1 := by
    have hsplit : omega k = 3 * Real.pi / 2 + (k : ℕ) * (2 * Real.pi) := by
      unfold omega
      ring
    rw [hsplit, Real.sin_add_nat_mul_two_pi]
    have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h3, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hsin]
  unfold omega
  field_simp

/-- Distinct cosine harmonics `cos (omega j * u)` and `cos (omega k * u)` are orthogonal on
`[0, 1]`. -/
lemma integral_cos_omega_mul_of_ne {j k : ℕ} (hjk : j ≠ k) :
    ∫ u in (0 : ℝ)..1, Real.cos (omega j * u) * Real.cos (omega k * u) = 0 := by
  have hrew : ∀ u : ℝ, Real.cos (omega j * u) * Real.cos (omega k * u) =
      (Real.cos ((omega j - omega k) * u) + Real.cos ((omega j + omega k) * u)) / 2 := by
    intro u
    rw [show (omega j - omega k) * u = omega j * u - omega k * u by ring,
        show (omega j + omega k) * u = omega j * u + omega k * u by ring,
        Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hrew]
  have hc1 : Continuous fun u : ℝ => Real.cos ((omega j - omega k) * u) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hc2 : Continuous fun u : ℝ => Real.cos ((omega j + omega k) * u) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hdiff_eq : omega j - omega k = ((2 * ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi := by
    unfold omega
    push_cast
    ring
  have hdiff_ne : omega j - omega k ≠ 0 := by
    rw [hdiff_eq]
    have hjk_int : (j : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
    have h1 : ((2 * ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hjk_int
    exact mul_ne_zero h1 Real.pi_ne_zero
  have hsum_eq : omega j + omega k = (((2 * j + 2 * k + 3 : ℕ) : ℝ)) * Real.pi := by
    unfold omega
    push_cast
    ring
  have hsum_ne : omega j + omega k ≠ 0 := by
    rw [hsum_eq]
    positivity
  rw [integral_cos_mul_unit _ hdiff_ne, integral_cos_mul_unit _ hsum_ne]
  rw [hdiff_eq, Real.sin_int_mul_pi, hsum_eq, Real.sin_nat_mul_pi]
  simp

/-- Exact integral of `cos (omega k * u) ^ 2` over `[0, 1]`. -/
lemma integral_cos_omega_sq (k : ℕ) :
    ∫ u in (0 : ℝ)..1, Real.cos (omega k * u) ^ 2 = 1 / 2 := by
  have hrew : ∀ u : ℝ, Real.cos (omega k * u) ^ 2 =
      (1 + Real.cos ((2 * omega k) * u)) / 2 := by
    intro u
    have h := Real.cos_sq (omega k * u)
    have hmul : 2 * (omega k * u) = 2 * omega k * u := by ring
    rw [h, hmul]
    ring
  simp_rw [hrew]
  have hc : Continuous fun u : ℝ => Real.cos (2 * omega k * u) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
  have h2ω_eq : 2 * omega k = ((4 * k + 3 : ℕ) : ℝ) * Real.pi := by
    unfold omega
    push_cast
    ring
  have h2ω_ne : 2 * omega k ≠ 0 := by
    rw [h2ω_eq]
    positivity
  rw [integral_cos_mul_unit _ h2ω_ne, h2ω_eq, Real.sin_nat_mul_pi]
  simp

/-- Exact $L^2([-1, 1])$ norm squared of the dual kernel `kernel`. -/
theorem integral_kernel_sq_Icc :
    ∫ u in Set.Icc (-1 : ℝ) 1, kernel u ^ 2 =
      2 * (1 - (8 / Real.pi ^ 2) * ∑ k ∈ Finset.range M, 1 / ((4 * (k : ℝ) + 3) ^ 2)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont_sq : Continuous fun u => kernel u ^ 2 := kernel_continuous.pow 2
  have hsplit :
      ∫ u in (-1 : ℝ)..1, kernel u ^ 2 =
        (∫ u in (-1 : ℝ)..0, kernel u ^ 2) + ∫ u in (0 : ℝ)..1, kernel u ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (-1) 0) (hcont_sq.intervalIntegrable 0 1)).symm
  have hneg : ∫ u in (-1 : ℝ)..0, kernel u ^ 2 = ∫ u in (0 : ℝ)..1, kernel u ^ 2 := by
    have hcomp :=
      intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := fun u => kernel u ^ 2)
    simp only [neg_zero] at hcomp
    have heven : (fun u => kernel (-u) ^ 2) = fun u => kernel u ^ 2 := by
      ext u
      rw [kernel_even]
    rw [heven] at hcomp
    exact hcomp.symm
  rw [hsplit, hneg]
  have hunit :
      ∫ u in (0 : ℝ)..1, kernel u ^ 2 =
        1 - (8 / Real.pi ^ 2) * ∑ k ∈ Finset.range M, 1 / ((4 * (k : ℝ) + 3) ^ 2) := by
    have hexpand : ∀ u : ℝ, kernel u ^ 2 =
        1 + 2 * (∑ k ∈ Finset.range M, coeff k * Real.cos (omega k * u)) +
          ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            (coeff j * coeff k) * (Real.cos (omega j * u) * Real.cos (omega k * u)) := by
      intro u
      unfold kernel
      rw [add_sq, one_pow, mul_one, sq, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hexpand]
    have hcos_cont : ∀ k : ℕ, Continuous fun u : ℝ => Real.cos (omega k * u) := fun k =>
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun u : ℝ => 2 * ∑ k ∈ Finset.range M, coeff k * Real.cos (omega k * u)) volume 0 1 :=
      (continuous_const.mul (continuous_finsetSum _ fun k _ =>
        continuous_const.mul (hcos_cont k))).intervalIntegrable _ _
    have hint3 : IntervalIntegrable
        (fun u : ℝ => ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
          (coeff j * coeff k) * (Real.cos (omega j * u) * Real.cos (omega k * u))) volume 0 1 :=
      (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((hcos_cont j).mul (hcos_cont k))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
        intervalIntegral.integral_add hint1 hint2]
    have hI1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
    have hI2 :
        ∫ u in (0 : ℝ)..1, (2 * ∑ k ∈ Finset.range M, coeff k * Real.cos (omega k * u)) =
          2 * ∑ k ∈ Finset.range M, coeff k * (-2 / ((4 * (k : ℝ) + 3) * Real.pi)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_cos_omega]
      · intro k _
        exact (continuous_const.mul (hcos_cont k)).intervalIntegrable _ _
    have hI3 :
        ∫ u in (0 : ℝ)..1,
          (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            (coeff j * coeff k) * (Real.cos (omega j * u) * Real.cos (omega k * u))) =
          ∑ k ∈ Finset.range M, coeff k ^ 2 * (1 / 2) := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.sum_eq_single j]
          · rw [intervalIntegral.integral_const_mul]
            have hsq : ∀ u : ℝ, Real.cos (omega j * u) * Real.cos (omega j * u) =
                Real.cos (omega j * u) ^ 2 := fun u => (sq _).symm
            simp_rw [hsq]
            rw [integral_cos_omega_sq, sq]
          · intro k _ hkj
            rw [intervalIntegral.integral_const_mul,
                integral_cos_omega_mul_of_ne hkj.symm, mul_zero]
          · intro hj_not
            exact (hj_not hj).elim
        · intro k _
          exact (continuous_const.mul ((hcos_cont j).mul (hcos_cont k))).intervalIntegrable _ _
      · intro j _
        exact (continuous_finsetSum _ fun k _ =>
          continuous_const.mul ((hcos_cont j).mul (hcos_cont k))).intervalIntegrable _ _
    rw [hI1, hI2, hI3, Finset.mul_sum, Finset.mul_sum]
    have hcomb :
        (∑ k ∈ Finset.range M, 2 * (coeff k * (-2 / ((4 * (k : ℝ) + 3) * Real.pi)))) +
          ∑ k ∈ Finset.range M, coeff k ^ 2 * (1 / 2) =
        -(∑ k ∈ Finset.range M, (8 / Real.pi ^ 2) * (1 / ((4 * (k : ℝ) + 3) ^ 2))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold coeff
      have hden : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    linarith [hcomb]
  linarith [hunit]

/-- Sharp rational lower bound on the truncated harmonic square sum `∑_{k < 17} 1 / (4k + 3)^2`. -/
lemma sum_inv_sq_ge :
    (15519 : ℝ) / 100000 ≤ ∑ k ∈ Finset.range M, 1 / ((4 * (k : ℝ) + 3) ^ 2) := by
  let b : Array ℕ :=
    #[11111, 2040, 826, 444, 277, 189, 137, 104, 81, 65, 54, 45, 38, 33, 28, 25, 22]
  have hterm : ∀ k : ℕ, k ∈ Finset.range 17 →
      ((b.getD k 0 : ℕ) : ℝ) / 100000 ≤ 1 / ((4 * (k : ℝ) + 3) ^ 2) := by
    intro k hk
    rw [Finset.mem_range] at hk
    interval_cases k <;> norm_num [b]
  have hsum :
      (∑ k ∈ Finset.range 17, ((b.getD k 0 : ℕ) : ℝ) / 100000) = (15519 : ℝ) / 100000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [b]
  rw [← hsum]
  exact Finset.sum_le_sum hterm

/-- The $L^2([-1, 1])$ norm squared of the dual kernel `kernel` is strictly positive. -/
theorem integral_kernel_sq_pos : 0 < ∫ u in Set.Icc (-1 : ℝ) 1, kernel u ^ 2 := by
  rw [integral_kernel_sq_Icc]
  have hsum_le : ∑ k ∈ Finset.range M, 1 / ((4 * (k : ℝ) + 3) ^ 2) ≤ 1 := by
    have hsplit : ∑ k ∈ Finset.range 17, 1 / ((4 * (k : ℝ) + 3) ^ 2) =
        1 / ((4 * (0 : ℝ) + 3) ^ 2) +
          ∑ k ∈ Finset.range 16, 1 / ((4 * ((k + 1 : ℕ) : ℝ) + 3) ^ 2) := by
      rw [Finset.sum_range_succ']
      ring_nf
    have htail : ∑ k ∈ Finset.range 16, 1 / ((4 * ((k + 1 : ℕ) : ℝ) + 3) ^ 2) ≤ 16 / 49 := by
      calc
        ∑ k ∈ Finset.range 16, 1 / ((4 * ((k + 1 : ℕ) : ℝ) + 3) ^ 2)
          ≤ ∑ _k ∈ Finset.range 16, (1 : ℝ) / 49 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hge : (7 : ℝ) ≤ 4 * ((k + 1 : ℕ) : ℝ) + 3 := by
              push_cast
              linarith
            have hsq : (49 : ℝ) ≤ (4 * ((k + 1 : ℕ) : ℝ) + 3) ^ 2 := by nlinarith
            exact one_div_le_one_div_of_le (by norm_num) hsq
        _ = 16 / 49 := by
            simp
            ring
    have hM : M = 17 := rfl
    have h0 : 1 / ((4 * (0 : ℝ) + 3) ^ 2) = 1 / 9 := by norm_num
    rw [hM, hsplit, h0]
    linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have h8 : 8 / Real.pi ^ 2 < 8 / 9 := by
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi2
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range M, 1 / ((4 * (k : ℝ) + 3) ^ 2) :=
    Finset.sum_nonneg fun k _ => by positivity
  nlinarith

/-- Sharp rational upper bound on the $L^2([-1, 1])$ norm squared of `kernel`. -/
theorem integral_kernel_sq_le :
    ∫ u in Set.Icc (-1 : ℝ) 1, kernel u ^ 2 ≤ 10000 / 5719 := by
  rw [integral_kernel_sq_Icc]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi2_lt : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
  have hfrac : 8 / (3.1416 : ℝ) ^ 2 < 8 / Real.pi ^ 2 := by
    exact div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos hpi_pos) hpi2_lt
  have hS := sum_inv_sq_ge
  have hprod : (8 / (3.1416 : ℝ) ^ 2) * (15519 / 100000) ≤
      (8 / Real.pi ^ 2) * ∑ k ∈ Finset.range M, 1 / ((4 * (k : ℝ) + 3) ^ 2) := by
    nlinarith
  have hnum : 2 * (1 - (8 / (3.1416 : ℝ) ^ 2) * (15519 / 100000)) ≤ 10000 / 5719 := by
    norm_num
  linarith

end Green35.Ws55
