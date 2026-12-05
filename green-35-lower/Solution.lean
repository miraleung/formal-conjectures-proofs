/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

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
import Green35Lower.Ws55Tonelli
import Green35Lower.Ws55Kernel
import Green35Lower.Ws55Bridge

@[expose] public section

namespace Green35

open MeasureTheory
open scoped Convolution ENNReal

/-- A nonnegative integrable function on $[0,1]$ with total integral $1$. -/
def IsUnitIntervalDensity (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ Function.support f ⊆ .Icc (0 : ℝ) 1 ∧ ∫ x, f x = 1

/-- The infimum of $\|f \ast f\|_p$ over unit-interval densities. -/
noncomputable def c (p : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r | ∃ f, IsUnitIntervalDensity f ∧ r = eLpNorm (f ⋆ f) p }

noncomputable def green_35.lower.answer : ℝ≥0∞ → ℝ≥0∞ :=
  fun p ↦ if p = 2 then ENNReal.ofReal (Real.sqrt (5719 / 10000)) else 0

/-- Lower bound for $c(p)$ for $1 < p \le \infty$, improving the known value $\sqrt{4/7}$ at
$p = 2$ or the known value $0.64$ at $p = \infty$. -/
theorem green_35.lower :
    (∀ p, 1 < p → green_35.lower.answer p ≤ c p) ∧
      (ENNReal.ofReal (Real.sqrt (4 / 7)) < green_35.lower.answer 2 ∨
        0.64 < green_35.lower.answer ∞) := by
  constructor
  · intro p _hp
    by_cases h2 : p = 2
    · subst h2
      simp only [green_35.lower.answer, ↓reduceIte, c]
      refine le_sInf ?_
      rintro r ⟨f, ⟨hf_int, hf_nn, hf_supp, hf_one⟩, rfl⟩
      rw [Ws55.eLpNorm_two_eq_autocorr hf_int hf_nn]
      have hg_int : Integrable (Ws55.autocorr f) := Ws55.autocorr_integrable hf_int
      have hg_one : ∫ u, Ws55.autocorr f u = 1 := Ws55.autocorr_integral hf_int hf_one
      have hg_supp : Function.support (Ws55.autocorr f) ⊆ Set.Icc (-1 : ℝ) 1 :=
        Ws55.autocorr_support_subset hf_supp
      have h_pairing : 1 ≤ ∫ u in Set.Icc (-1 : ℝ) 1, Ws55.autocorr f u * Ws55.kernel u := by
        rw [Ws55.setIntegral_mul_eq_integral_of_support_subset measurableSet_Icc hg_supp]
        have h_term_int : ∀ k ∈ Finset.range Ws55.M,
            Integrable (fun u ↦ Ws55.autocorr f u * (Ws55.coeff k * Real.cos (Ws55.omega k * u))) := by
          intro k _
          refine (hg_int.norm.const_mul (Ws55.coeff k)).mono'
            (hg_int.aestronglyMeasurable.mul
              ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable))
            (Filter.Eventually.of_forall fun u ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Ws55.coeff_pos k)]
          have hcos : |Real.cos (Ws55.omega k * u)| ≤ 1 := Real.abs_cos_le_one _
          have hmul : Ws55.coeff k * |Real.cos (Ws55.omega k * u)| ≤ Ws55.coeff k := by
            nlinarith [Ws55.coeff_pos k]
          have hbound : |Ws55.autocorr f u| * (Ws55.coeff k * |Real.cos (Ws55.omega k * u)|) ≤
              |Ws55.autocorr f u| * Ws55.coeff k :=
            mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
          simpa [Real.norm_eq_abs, mul_comm] using hbound
        have h_sum_int :
            Integrable (fun u ↦ ∑ k ∈ Finset.range Ws55.M,
              Ws55.autocorr f u * (Ws55.coeff k * Real.cos (Ws55.omega k * u))) :=
          integrable_finsetSum _ h_term_int
        have h_expand :
            (fun u ↦ Ws55.autocorr f u * Ws55.kernel u) =
            (fun u ↦ Ws55.autocorr f u + ∑ k ∈ Finset.range Ws55.M,
              Ws55.autocorr f u * (Ws55.coeff k * Real.cos (Ws55.omega k * u))) := by
          funext u
          simp only [Ws55.kernel, mul_add, mul_one, Finset.mul_sum]
        rw [h_expand, integral_add hg_int h_sum_int, integral_finsetSum _ h_term_int, hg_one]
        have h_sum_nonneg : 0 ≤ ∑ k ∈ Finset.range Ws55.M,
            ∫ u, Ws55.autocorr f u * (Ws55.coeff k * Real.cos (Ws55.omega k * u)) := by
          refine Finset.sum_nonneg fun k _ ↦ ?_
          have hrew : (fun u ↦ Ws55.autocorr f u * (Ws55.coeff k * Real.cos (Ws55.omega k * u))) =
              fun u ↦ Ws55.coeff k * (Ws55.autocorr f u * Real.cos (Ws55.omega k * u)) := by
            funext u; ring
          rw [hrew, integral_const_mul]
          exact mul_nonneg (le_of_lt (Ws55.coeff_pos k)) (Ws55.autocorr_cos_integral_nonneg hf_int _)
        linarith
      exact Ws55.eLpNorm_two_lower_of_kernel_bound
        hg_int Ws55.kernel_continuous Ws55.kernel_bounded
        Ws55.integral_kernel_sq_pos Ws55.integral_kernel_sq_le
        (by norm_num) (by norm_num) (by norm_num) h_pairing
    · simp only [green_35.lower.answer, h2, ↓reduceIte, zero_le]
  · left
    simp only [green_35.lower.answer, ↓reduceIte]
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Green35
