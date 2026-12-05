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
# Cauchy-Schwarz L² Lower Bound Bridge for Green's Open Problem 35

This file provides a self-contained Cauchy-Schwarz inequality for set integrals and a bridge
converting lower bounds on linear kernel pairings into lower bounds on `eLpNorm g 2`.
-/

@[expose] public section

namespace Green35.Ws55

open MeasureTheory
open scoped ENNReal

/-- Cauchy-Schwarz inequality for set integrals of real-valued functions, proved via the
nonnegativity of the quadratic form $\int_s (g(u) - t K(u))^2 \, du$. -/
theorem cauchy_schwarz_setIntegral {s : Set ℝ} {g K : ℝ → ℝ}
    (hg2 : IntegrableOn (fun u ↦ g u ^ 2) s)
    (hK2 : IntegrableOn (fun u ↦ K u ^ 2) s)
    (hgK : IntegrableOn (fun u ↦ g u * K u) s)
    (hKpos : 0 < ∫ u in s, K u ^ 2) :
    (∫ u in s, g u * K u) ^ 2 ≤ (∫ u in s, g u ^ 2) * (∫ u in s, K u ^ 2) := by
  set t : ℝ := (∫ u in s, g u * K u) / (∫ u in s, K u ^ 2)
  have h0 : 0 ≤ ∫ u in s, (g u - t * K u) ^ 2 :=
    integral_nonneg fun u ↦ sq_nonneg (g u - t * K u)
  have hexp :
      (fun u ↦ (g u - t * K u) ^ 2) =
        fun u ↦ (g u ^ 2 - (2 * t) * (g u * K u)) + t ^ 2 * K u ^ 2 := by
    ext u
    ring
  have hsub : IntegrableOn (fun u ↦ g u ^ 2 - (2 * t) * (g u * K u)) s :=
    hg2.sub (hgK.const_mul (2 * t))
  rw [hexp, integral_add hsub (hK2.const_mul (t ^ 2)),
    integral_sub hg2 (hgK.const_mul (2 * t)), integral_const_mul, integral_const_mul] at h0
  have h1 :
      0 ≤ ((∫ u in s, g u ^ 2) - 2 * t * (∫ u in s, g u * K u) +
        t ^ 2 * (∫ u in s, K u ^ 2)) * (∫ u in s, K u ^ 2) :=
    mul_nonneg h0 hKpos.le
  have h2 :
      ((∫ u in s, g u ^ 2) - 2 * t * (∫ u in s, g u * K u) +
        t ^ 2 * (∫ u in s, K u ^ 2)) * (∫ u in s, K u ^ 2) =
        (∫ u in s, g u ^ 2) * (∫ u in s, K u ^ 2) - (∫ u in s, g u * K u) ^ 2 := by
    simp only [t]
    field_simp [hKpos.ne']
    ring
  linarith

/-- Lower bound on `eLpNorm g 2` obtained from pairing `g` against a bounded continuous kernel `K`
on `[-1, 1]` whose squared integral is bounded above by `B`. -/
theorem eLpNorm_two_lower_of_kernel_bound {g K : ℝ → ℝ} {B C : ℝ}
    (hg_int : Integrable g)
    (hK_cont : Continuous K)
    (hK_bdd : ∃ M, ∀ u, |K u| ≤ M)
    (hK_pos : 0 < ∫ u in Set.Icc (-1 : ℝ) 1, K u ^ 2)
    (hK_le : ∫ u in Set.Icc (-1 : ℝ) 1, K u ^ 2 ≤ B)
    (hB_pos : 0 < B)
    (hC_pos : 0 < C)
    (hCB : C * B ≤ 1)
    (h_pairing : 1 ≤ ∫ u in Set.Icc (-1 : ℝ) 1, g u * K u) :
    ENNReal.ofReal (Real.sqrt C) ≤ eLpNorm g 2 := by
  by_cases htop : eLpNorm g 2 = ⊤
  · rw [htop]
    exact le_top
  have h_lt_top : eLpNorm g 2 < ⊤ := lt_top_iff_ne_top.mpr htop
  have hMemLp : MemLp g 2 volume := h_lt_top
  have hg2_int : Integrable (fun u ↦ g u ^ 2) := hMemLp.integrable_sq
  have hg2_on : IntegrableOn (fun u ↦ g u ^ 2) (Set.Icc (-1 : ℝ) 1) := hg2_int.integrableOn
  have hK2_on : IntegrableOn (fun u ↦ K u ^ 2) (Set.Icc (-1 : ℝ) 1) :=
    (hK_cont.pow 2).continuousOn.integrableOn_Icc
  have hgK_on : IntegrableOn (fun u ↦ g u * K u) (Set.Icc (-1 : ℝ) 1) := by
    rcases hK_bdd with ⟨M, hM⟩
    have hgK : Integrable (fun u ↦ g u * K u) :=
      (hg_int.norm.const_mul M).mono'
        (hg_int.aestronglyMeasurable.mul hK_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM u) (abs_nonneg (g u)))
    exact hgK.integrableOn
  have hCS := cauchy_schwarz_setIntegral hg2_on hK2_on hgK_on hK_pos
  have h_set_le : ∫ u in Set.Icc (-1 : ℝ) 1, g u ^ 2 ≤ ∫ u, g u ^ 2 :=
    setIntegral_le_integral hg2_int (Filter.Eventually.of_forall fun u ↦ sq_nonneg (g u))
  have h_int_nonneg : 0 ≤ ∫ u, g u ^ 2 := integral_nonneg fun u ↦ sq_nonneg (g u)
  have h_prod_le :
      (∫ u in Set.Icc (-1 : ℝ) 1, g u ^ 2) * (∫ u in Set.Icc (-1 : ℝ) 1, K u ^ 2) ≤
        (∫ u, g u ^ 2) * B :=
    mul_le_mul h_set_le hK_le hK_pos.le h_int_nonneg
  have h_one_le : (1 : ℝ) ≤ (∫ u in Set.Icc (-1 : ℝ) 1, g u * K u) ^ 2 := by
    nlinarith
  have hC_le : C ≤ ∫ u, g u ^ 2 := by
    have hCB_le : C * B ≤ (∫ u, g u ^ 2) * B :=
      hCB.trans (h_one_le.trans (hCS.trans h_prod_le))
    exact le_of_mul_le_mul_right hCB_le hB_pos
  have h_eLp_sq : (eLpNorm g 2) ^ (2 : ℝ) = ENNReal.ofReal (∫ u, g u ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg_int.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    rw [ofReal_integral_eq_lintegral_ofReal hg2_int
      (Filter.Eventually.of_forall fun u ↦ sq_nonneg (g u))]
    refine lintegral_congr fun u ↦ ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have h_lhs_sq : (ENNReal.ofReal (Real.sqrt C)) ^ (2 : ℝ) = ENNReal.ofReal C := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg C), Real.sq_sqrt hC_pos.le]
  have h_pow_le : (ENNReal.ofReal (Real.sqrt C)) ^ (2 : ℝ) ≤ (eLpNorm g 2) ^ (2 : ℝ) := by
    rw [h_lhs_sq, h_eLp_sq]
    exact ENNReal.ofReal_le_ofReal hC_le
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp h_pow_le

/-- If the support of `g` is contained in `s`, then the set integral of `g * K` over `s` equals
its full integral over `ℝ`. -/
theorem setIntegral_mul_eq_integral_of_support_subset {g K : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s)
    (hsupp : Function.support g ⊆ s) :
    ∫ u in s, g u * K u = ∫ u, g u * K u := by
  have _ := hs
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
  have hg0 : g u = 0 := by
    by_contra h
    exact hu (hsupp h)
  simp [hg0]

end Green35.Ws55
