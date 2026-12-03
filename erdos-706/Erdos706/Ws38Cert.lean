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
public import Erdos706.Defs

/-!
# Certificate estimates for Erdős Problem 706

Elementary bounds on the Bessel function $J_0(t) = \frac{1}{2\pi}\int_0^{2\pi} \cos(t \cos \theta)\,d\theta$,
Lemma 12.1 (two-range estimate) for $b = 2, c = 1$, and the asymptotic closing lemma.
-/

@[expose] public section


open Filter Real MeasureTheory intervalIntegral
open scoped EuclideanGeometry

namespace Erdos706

noncomputable def J0 (t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (t * Real.cos θ)

lemma J0_zero : J0 0 = 1 := by
  simp only [J0, zero_mul, Real.cos_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

lemma abs_J0_le_one (t : ℝ) : |J0 t| ≤ 1 := by
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rw [J0, abs_mul, abs_of_pos (inv_pos.mpr h2pi)]
  have hle : |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (t * Real.cos θ)| ≤
      1 * |(2 * Real.pi) - 0| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ => Real.cos (t * Real.cos θ)) (C := 1)
        (fun θ _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  rw [sub_zero, one_mul, abs_of_pos h2pi] at hle
  calc (2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (t * Real.cos θ)|
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) := by gcongr
    _ = 1 := inv_mul_cancel₀ h2pi.ne'

private lemma neg_le_sin_of_nonneg {x : ℝ} (hx : 0 ≤ x) : -x ≤ Real.sin x := by
  rcases le_total x 1 with h1 | h1
  · have hs : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three])
    linarith
  · linarith [Real.neg_one_le_sin x]

private lemma abs_sin_le_abs' (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_le]
    exact ⟨neg_le_sin_of_nonneg hx, Real.sin_le hx⟩
  · rw [abs_of_nonpos hx, abs_le]
    have h1 := Real.sin_le (neg_nonneg.mpr hx)
    have h2 := neg_le_sin_of_nonneg (neg_nonneg.mpr hx)
    rw [Real.sin_neg] at h1 h2
    exact ⟨by linarith, by linarith⟩

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsin : Real.sin (x / 2) ^ 2 ≤ x ^ 2 / 4 := by
    have h1 := abs_sin_le_abs' (x / 2)
    have h2 : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, sq_abs] at h2
    linarith
  linarith

private lemma integral_cos_sq_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  let F : ℝ → ℝ := fun θ => θ / 2 + Real.sin (2 * θ) / 4
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (Real.cos θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) ((Real.cos (2 * θ) * 2) / 4) θ := by
      have hs := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
      simp only [mul_one] at hs
      exact hs.div_const 4
    exact (h1.add h2).congr_deriv (by rw [Real.cos_two_mul]; ring)
  have hint : IntervalIntegrable (fun θ => Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero]
  have h4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  rw [h4]
  ring

lemma J0_ge_quadratic (t : ℝ) : 1 - t ^ 2 / 4 ≤ J0 t := by
  rw [J0]
  have hint1 : IntervalIntegrable (fun θ => 1 - t ^ 2 / 2 * Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
    ((continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2))).intervalIntegrable
      0 (2 * Real.pi))
  have hint2 : IntervalIntegrable (fun θ => Real.cos (t * Real.cos θ)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable
      0 (2 * Real.pi)
  have hle : ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - t ^ 2 / 2 * Real.cos θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (t * Real.cos θ) := by
    apply intervalIntegral.integral_mono_on (by positivity) hint1 hint2
    intro θ _
    have h := one_sub_sq_div_two_le_cos (t * Real.cos θ)
    linarith
  have heval : ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - t ^ 2 / 2 * Real.cos θ ^ 2) =
      2 * Real.pi - t ^ 2 / 2 * Real.pi := by
    have hsub := intervalIntegral.integral_sub (μ := volume)
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun θ => t ^ 2 / 2 * Real.cos θ ^ 2)
      (continuous_const.intervalIntegrable 0 (2 * Real.pi))
      ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable 0 (2 * Real.pi))
    rw [hsub, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi]
  rw [heval] at hle
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  calc 1 - t ^ 2 / 4
      = (2 * Real.pi)⁻¹ * (2 * Real.pi - t ^ 2 / 2 * Real.pi) := by
          field_simp [Real.pi_ne_zero]; ring
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (t * Real.cos θ) :=
          mul_le_mul_of_nonneg_left hle hpi.le

lemma J0_eq_pi_inv_integral (t : ℝ) :
    J0 t = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ) := by
  have hint : IntervalIntegrable (fun θ => Real.cos (t * Real.cos θ)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable
      0 (2 * Real.pi)
  have hpi_mem : Real.pi ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) := by
    rw [Set.uIcc_of_le (by positivity)]
    exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := Real.pi) (c := 2 * Real.pi)
    (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hpi_mem))
    (hint.mono_set (Set.uIcc_subset_uIcc hpi_mem Set.right_mem_uIcc))
  have htwo : 2 * Real.pi = Real.pi + Real.pi := by ring
  have hshift : ∫ θ in Real.pi..(2 * Real.pi), Real.cos (t * Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ) := by
    have h1 := intervalIntegral.integral_comp_add_right
      (fun θ => Real.cos (t * Real.cos θ)) Real.pi (a := 0) (b := Real.pi)
    simp only [zero_add, ← htwo] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.cos_add_pi, mul_neg, Real.cos_neg]
  rw [J0, ← hsplit, hshift]
  field_simp [Real.pi_ne_zero]
  ring

private lemma abs_integral_mid_le (t δ : ℝ) (ht : 0 < t) (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    |∫ θ in δ..(Real.pi - δ), Real.cos (t * Real.cos θ)| ≤ 4 / (t * Real.sin δ) := by
  have hδ_le : δ ≤ Real.pi - δ := by linarith
  have hsin_pos : ∀ θ ∈ Set.uIcc δ (Real.pi - δ), 0 < Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hδ_le] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hδ0 hθ.1) (lt_of_le_of_lt hθ.2 (by linarith))
  have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  let u : ℝ → ℝ := fun θ => -(t * Real.sin θ)⁻¹
  let u' : ℝ → ℝ := fun θ => Real.cos θ / (t * Real.sin θ ^ 2)
  let v : ℝ → ℝ := fun θ => Real.sin (t * Real.cos θ)
  let v' : ℝ → ℝ := fun θ => -t * Real.sin θ * Real.cos (t * Real.cos θ)
  have hu : ∀ θ ∈ Set.uIcc δ (Real.pi - δ), HasDerivAt u (u' θ) θ := by
    intro θ hθ
    have hsp := (hsin_pos θ hθ).ne'
    have hdenom : HasDerivAt (fun x => t * Real.sin x) (t * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul t
    have hinv := hdenom.inv (mul_ne_zero ht.ne' hsp)
    have hneg := hinv.neg
    exact hneg.congr_deriv (by simp only [u']; field_simp)
  have hv : ∀ θ ∈ Set.uIcc δ (Real.pi - δ), HasDerivAt v (v' θ) θ := by
    intro θ _
    have hc := (Real.hasDerivAt_cos θ).const_mul t
    have hs := (Real.hasDerivAt_sin (t * Real.cos θ)).comp θ hc
    exact hs.congr_deriv (by simp only [v']; ring)
  have hcont_u' : ContinuousOn u' (Set.uIcc δ (Real.pi - δ)) := by
    apply ContinuousOn.div Real.continuous_cos.continuousOn
    · exact (continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn
    · intro θ hθ; exact mul_ne_zero ht.ne' (pow_ne_zero 2 (hsin_pos θ hθ).ne')
  have hu' : IntervalIntegrable u' volume δ (Real.pi - δ) := hcont_u'.intervalIntegrable
  have hv' : IntervalIntegrable v' volume δ (Real.pi - δ) :=
    ((continuous_const.mul Real.continuous_sin).mul
      (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos))).intervalIntegrable
      δ (Real.pi - δ)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have huv' : ∫ θ in δ..(Real.pi - δ), u θ * v' θ =
      ∫ θ in δ..(Real.pi - δ), Real.cos (t * Real.cos θ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have hsp := (hsin_pos θ hθ).ne'
    simp only [u, v']
    field_simp [ht.ne', hsp]
  rw [huv'] at hibp
  rw [hibp]
  have htsin_pos : 0 < t * Real.sin δ := mul_pos ht hsinδ_pos
  have hbd1 : |u (Real.pi - δ) * v (Real.pi - δ)| ≤ 1 / (t * Real.sin δ) := by
    simp only [u, v, Real.sin_pi_sub, abs_mul, abs_neg, abs_inv]
    rw [abs_of_pos ht, abs_of_pos hsinδ_pos, one_div]
    exact mul_le_of_le_one_right (inv_nonneg.mpr htsin_pos.le) (Real.abs_sin_le_one _)
  have hbd2 : |u δ * v δ| ≤ 1 / (t * Real.sin δ) := by
    simp only [u, v, abs_mul, abs_neg, abs_inv]
    rw [abs_of_pos ht, abs_of_pos hsinδ_pos, one_div]
    exact mul_le_of_le_one_right (inv_nonneg.mpr htsin_pos.le) (Real.abs_sin_le_one _)
  have hint_abs : |∫ θ in δ..(Real.pi - δ), u' θ * v θ| ≤
      ∫ θ in δ..(Real.pi - δ), |u' θ| := by
    have hcont_uv : ContinuousOn (fun θ => |u' θ * v θ|) (Set.uIcc δ (Real.pi - δ)) :=
      (hcont_u'.mul (Real.continuous_sin.comp (continuous_const.mul Real.continuous_cos)).continuousOn).abs
    calc |∫ θ in δ..(Real.pi - δ), u' θ * v θ|
        ≤ ∫ θ in δ..(Real.pi - δ), |u' θ * v θ| :=
          intervalIntegral.abs_integral_le_integral_abs hδ_le
      _ ≤ ∫ θ in δ..(Real.pi - δ), |u' θ| := by
          apply intervalIntegral.integral_mono_on hδ_le
          · exact hcont_uv.intervalIntegrable
          · exact hcont_u'.abs.intervalIntegrable
          · intro θ _
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hpi2_mem : Real.pi / 2 ∈ Set.uIcc δ (Real.pi - δ) := by
    rw [Set.uIcc_of_le hδ_le]
    exact ⟨by linarith, by linarith⟩
  have hsplit : ∫ θ in δ..(Real.pi - δ), |u' θ| =
      (∫ θ in δ..(Real.pi / 2), |u' θ|) + (∫ θ in (Real.pi / 2)..(Real.pi - δ), |u' θ|) := by
    have h1 : IntervalIntegrable (fun θ => |u' θ|) volume δ (Real.pi / 2) :=
      (hcont_u'.abs.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc hpi2_mem)).intervalIntegrable
    have h2 : IntervalIntegrable (fun θ => |u' θ|) volume (Real.pi / 2) (Real.pi - δ) :=
      (hcont_u'.abs.mono (Set.uIcc_subset_uIcc hpi2_mem Set.right_mem_uIcc)).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hintL : ∫ θ in δ..(Real.pi / 2), |u' θ| ≤ 1 / (t * Real.sin δ) := by
    have heq : ∫ θ in δ..(Real.pi / 2), |u' θ| = ∫ θ in δ..(Real.pi / 2), u' θ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith)] at hθ
      have hc : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
      have hd : 0 ≤ t * Real.sin θ ^ 2 := mul_nonneg ht.le (sq_nonneg _)
      exact abs_of_nonneg (div_nonneg hc hd)
    rw [heq]
    have huL : ∀ θ ∈ Set.uIcc δ (Real.pi / 2), HasDerivAt u (u' θ) θ := fun θ hθ =>
      hu θ (Set.uIcc_subset_uIcc Set.left_mem_uIcc hpi2_mem hθ)
    have hu'L : IntervalIntegrable u' volume δ (Real.pi / 2) :=
      (hcont_u'.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc hpi2_mem)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt huL hu'L]
    simp only [u, Real.sin_pi_div_two, mul_one, one_div]
    have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht
    linarith
  have hintR : ∫ θ in (Real.pi / 2)..(Real.pi - δ), |u' θ| ≤ 1 / (t * Real.sin δ) := by
    have heq : ∫ θ in (Real.pi / 2)..(Real.pi - δ), |u' θ| =
        ∫ θ in (Real.pi / 2)..(Real.pi - δ), (-u' θ) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith)] at hθ
      have hc : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
      have hd : 0 ≤ t * Real.sin θ ^ 2 := mul_nonneg ht.le (sq_nonneg _)
      exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hc hd)
    rw [heq]
    have huR : ∀ θ ∈ Set.uIcc (Real.pi / 2) (Real.pi - δ), HasDerivAt (fun x => -u x) (-u' θ) θ :=
      fun θ hθ => (hu θ (Set.uIcc_subset_uIcc hpi2_mem Set.right_mem_uIcc hθ)).neg
    have hu'R : IntervalIntegrable (fun θ => -u' θ) volume (Real.pi / 2) (Real.pi - δ) :=
      (hcont_u'.neg.mono (Set.uIcc_subset_uIcc hpi2_mem Set.right_mem_uIcc)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt huR hu'R]
    simp only [u, Real.sin_pi_sub, Real.sin_pi_div_two, mul_one, neg_neg, one_div]
    have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht
    linarith
  calc |u (Real.pi - δ) * v (Real.pi - δ) - u δ * v δ - ∫ θ in δ..(Real.pi - δ), u' θ * v θ|
      ≤ |u (Real.pi - δ) * v (Real.pi - δ)| + |u δ * v δ| + |∫ θ in δ..(Real.pi - δ), u' θ * v θ| := by
          have h1 := abs_sub (u (Real.pi - δ) * v (Real.pi - δ) - u δ * v δ)
            (∫ θ in δ..(Real.pi - δ), u' θ * v θ)
          have h2 := abs_sub (u (Real.pi - δ) * v (Real.pi - δ)) (u δ * v δ)
          linarith
    _ ≤ 1 / (t * Real.sin δ) + 1 / (t * Real.sin δ) +
        (1 / (t * Real.sin δ) + 1 / (t * Real.sin δ)) := by linarith
    _ = 4 / (t * Real.sin δ) := by ring

lemma abs_J0_le_three_mul_rpow (t : ℝ) (ht : 0 < t) :
    |J0 t| ≤ 3 * t ^ (-(1 / 2 : ℝ)) := by
  rcases le_total t 1 with ht1 | ht1
  · have hrpow : 1 ≤ t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg ht.le, one_le_inv₀ (Real.rpow_pos_of_pos ht _)]
      exact Real.rpow_le_one ht.le ht1 (by norm_num)
    calc |J0 t| ≤ 1 := abs_J0_le_one t
      _ ≤ 3 * t ^ (-(1 / 2 : ℝ)) := by linarith
  · let δ : ℝ := t ^ (-(1 / 2 : ℝ))
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos ht _
    have hδ1 : δ ≤ 1 := by
      rw [show δ = t ^ (-(1 / 2 : ℝ)) from rfl, Real.rpow_neg ht.le,
        inv_le_one_iff₀]
      right
      exact Real.one_le_rpow ht1 (by norm_num)
    have hδpi : δ < Real.pi / 2 := lt_of_le_of_lt hδ1 (by linarith [Real.pi_gt_three])
    have hint_all : IntervalIntegrable (fun θ => Real.cos (t * Real.cos θ)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable 0 Real.pi
    have hδ_mem : δ ∈ Set.uIcc (0 : ℝ) Real.pi := by
      rw [Set.uIcc_of_le Real.pi_pos.le]; exact ⟨hδ0.le, by linarith⟩
    have hpiδ_mem : Real.pi - δ ∈ Set.uIcc (0 : ℝ) Real.pi := by
      rw [Set.uIcc_of_le Real.pi_pos.le]; exact ⟨by linarith, by linarith⟩
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := δ) (c := Real.pi)
      (hint_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hδ_mem))
      (hint_all.mono_set (Set.uIcc_subset_uIcc hδ_mem Set.right_mem_uIcc))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (a := δ) (b := Real.pi - δ) (c := Real.pi)
      (hint_all.mono_set (Set.uIcc_subset_uIcc hδ_mem hpiδ_mem))
      (hint_all.mono_set (Set.uIcc_subset_uIcc hpiδ_mem Set.right_mem_uIcc))
    have hb1 : |∫ θ in (0 : ℝ)..δ, Real.cos (t * Real.cos θ)| ≤ δ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
        (f := fun θ => Real.cos (t * Real.cos θ)) (C := 1)
        (fun θ _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      simpa [Real.norm_eq_abs, abs_of_pos hδ0] using h
    have hb3 : |∫ θ in (Real.pi - δ)..Real.pi, Real.cos (t * Real.cos θ)| ≤ δ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.pi - δ) (b := Real.pi)
        (f := fun θ => Real.cos (t * Real.cos θ)) (C := 1)
        (fun θ _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      simpa [Real.norm_eq_abs, abs_of_pos hδ0] using h
    have hb2 := abs_integral_mid_le t δ ht hδ0 hδpi
    have hsin_lb : 2 / Real.pi * δ ≤ Real.sin δ := by
      have h := Real.le_sin_mul (x := 2 / Real.pi * δ) (by positivity)
        (by rw [div_mul_eq_mul_div, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three])
      have heq : Real.pi / 2 * (2 / Real.pi * δ) = δ := by field_simp [Real.pi_ne_zero]
      rwa [heq] at h
    have hb2' : 4 / (t * Real.sin δ) ≤ 2 * Real.pi * δ := by
      have htsin : 0 < t * Real.sin δ := mul_pos ht (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith))
      have htd : t * δ = δ⁻¹ := by
        calc t * δ = t ^ (1 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by simp [δ]
          _ = t ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add ht 1 (-(1 / 2 : ℝ))).symm
          _ = δ⁻¹ := by simp only [δ, Real.rpow_neg ht.le]; norm_num
      have h2 : 4 / (t * Real.sin δ) ≤ 4 / (t * (2 / Real.pi * δ)) := by gcongr
      calc 4 / (t * Real.sin δ)
          ≤ 4 / (t * (2 / Real.pi * δ)) := h2
        _ = 2 * Real.pi / (t * δ) := by field_simp [Real.pi_ne_zero]; ring
        _ = 2 * Real.pi * δ := by rw [htd, div_inv_eq_mul]
    have htot : |∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ)| ≤
        (2 + 2 * Real.pi) * δ := by
      rw [← hsplit1, ← hsplit2]
      have ha1 := abs_add_le (∫ θ in (0 : ℝ)..δ, Real.cos (t * Real.cos θ))
        ((∫ θ in δ..(Real.pi - δ), Real.cos (t * Real.cos θ)) +
          ∫ θ in (Real.pi - δ)..Real.pi, Real.cos (t * Real.cos θ))
      have ha2 := abs_add_le (∫ θ in δ..(Real.pi - δ), Real.cos (t * Real.cos θ))
        (∫ θ in (Real.pi - δ)..Real.pi, Real.cos (t * Real.cos θ))
      linarith
    rw [J0_eq_pi_inv_integral, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    calc Real.pi⁻¹ * |∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ)|
        ≤ Real.pi⁻¹ * ((2 + 2 * Real.pi) * δ) := by gcongr
      _ = (2 / Real.pi + 2) * δ := by field_simp [Real.pi_ne_zero]
      _ ≤ 3 * δ := by
          have hpi2 : 2 / Real.pi ≤ 1 := by
            rw [div_le_one Real.pi_pos]
            linarith [Real.pi_gt_three]
          gcongr
          linarith

lemma J0_ge_neg_fifteen_sixteenths (t : ℝ) (ht : 0 ≤ t) :
    -(15 / 16 : ℝ) ≤ J0 t := by
  rcases le_total t 1 with ht1 | ht1
  · have hq := J0_ge_quadratic t
    have hsq : t ^ 2 ≤ 1 := by nlinarith
    linarith
  rcases le_total 16 t with ht16 | ht16
  · have hb := abs_J0_le_three_mul_rpow t (by linarith)
    have hrpow : t ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg (by linarith), inv_le_comm₀ (Real.rpow_pos_of_pos (by linarith) _) (by norm_num)]
      have h4 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, h4]
      exact Real.rpow_le_rpow (by norm_num) ht16 (by norm_num)
    have h1 : |J0 t| ≤ 3 / 4 := by linarith
    linarith [(abs_le.mp h1).1]
  · let η : ℝ := Real.pi / 48
    let a : ℝ := Real.pi / 2 - η
    let b : ℝ := Real.pi / 2 + η
    have hη_pos : 0 < η := by positivity
    have h0a : 0 ≤ a := by simp only [a, η]; linarith [Real.pi_pos]
    have hab : a ≤ b := by simp only [a, b]; linarith
    have hbpi : b ≤ Real.pi := by simp only [b, η]; linarith [Real.pi_pos]
    have hint : IntervalIntegrable (fun θ => Real.cos (t * Real.cos θ)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable 0 Real.pi
    have ha_mem : a ∈ Set.uIcc (0 : ℝ) Real.pi := by
      rw [Set.uIcc_of_le Real.pi_pos.le]; exact ⟨h0a, le_trans hab hbpi⟩
    have hb_mem : b ∈ Set.uIcc (0 : ℝ) Real.pi := by
      rw [Set.uIcc_of_le Real.pi_pos.le]; exact ⟨le_trans h0a hab, hbpi⟩
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := a) (c := Real.pi)
      (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ha_mem))
      (hint.mono_set (Set.uIcc_subset_uIcc ha_mem Set.right_mem_uIcc))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (a := a) (b := b) (c := Real.pi)
      (hint.mono_set (Set.uIcc_subset_uIcc ha_mem hb_mem))
      (hint.mono_set (Set.uIcc_subset_uIcc hb_mem Set.right_mem_uIcc))
    have h1 : -a ≤ ∫ θ in (0 : ℝ)..a, Real.cos (t * Real.cos θ) := by
      have h := intervalIntegral.integral_mono_on h0a
        (continuous_const.intervalIntegrable 0 a)
        (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ha_mem))
        (fun θ _ => Real.neg_one_le_cos _)
      simpa using h
    have h3 : -(Real.pi - b) ≤ ∫ θ in b..Real.pi, Real.cos (t * Real.cos θ) := by
      have h := intervalIntegral.integral_mono_on hbpi
        (continuous_const.intervalIntegrable b Real.pi)
        (hint.mono_set (Set.uIcc_subset_uIcc hb_mem Set.right_mem_uIcc))
        (fun θ _ => Real.neg_one_le_cos _)
      simpa using h
    have h2 : η ≤ ∫ θ in a..b, Real.cos (t * Real.cos θ) := by
      have hmono := intervalIntegral.integral_mono_on hab
        (continuous_const.intervalIntegrable a b)
        (hint.mono_set (Set.uIcc_subset_uIcc ha_mem hb_mem))
        (fun θ hθ => by
          rw [Set.mem_Icc] at hθ
          have hθ' : Real.pi / 2 - η ≤ θ ∧ θ ≤ Real.pi / 2 + η := by
            simpa only [a, b] using hθ
          have hcos : |Real.cos θ| ≤ η := by
            rw [← Real.sin_pi_div_two_sub θ]
            exact (abs_sin_le_abs' _).trans (abs_le.mpr ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩)
          have htcos : |t * Real.cos θ| ≤ Real.pi / 3 := by
            rw [abs_mul, abs_of_pos (by linarith)]
            calc t * |Real.cos θ| ≤ 16 * η := by gcongr
              _ = Real.pi / 3 := by simp only [η]; ring
          have hle := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (by linarith [Real.pi_pos]) htcos
          rw [Real.cos_abs, Real.cos_pi_div_three] at hle
          exact hle)
      have heval : ∫ _ in a..b, (1 / 2 : ℝ) = η := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        simp only [a, b]; ring
      linarith
    have htot : -(15 / 16 : ℝ) * Real.pi ≤ ∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ) := by
      rw [← hsplit1, ← hsplit2]
      have : -a + (η + -(Real.pi - b)) = -(15 / 16 : ℝ) * Real.pi := by
        simp only [a, b, η]; ring
      linarith
    rw [J0_eq_pi_inv_integral]
    calc -(15 / 16 : ℝ)
        = Real.pi⁻¹ * (-(15 / 16 : ℝ) * Real.pi) := by field_simp [Real.pi_ne_zero]
      _ ≤ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ) :=
          mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr Real.pi_pos.le)

/-- The two-range sum $H_r(t) = 1 + \sum_{i=0}^{r-1} 2^i J_0(Q^i t)$ for $b = 2, c = 1$. -/
noncomputable def Hr (r Q : ℕ) (t : ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.range r, (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t)

lemma Hr_zero (r Q : ℕ) : Hr r Q 0 = (2 : ℝ) ^ r := by
  simp only [Hr, mul_zero, J0_zero, mul_one]
  have h : ∑ i ∈ Finset.range r, (2 : ℝ) ^ i = (2 : ℝ) ^ r - 1 := by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  linarith

private lemma geometric_sum_inv_two (j : ℕ) :
    (2 : ℝ) ^ (-(j : ℤ)) + ∑ i ∈ Finset.range j, (2 : ℝ) ^ ((i : ℤ) - j) = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range j, (2 : ℝ) ^ ((i : ℤ) - (j + 1 : ℕ)) =
        (2 : ℝ)⁻¹ * ∑ i ∈ Finset.range j, (2 : ℝ) ^ ((i : ℤ) - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (i : ℤ) - (j + 1 : ℕ) = -1 + ((i : ℤ) - j) by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_neg_one]
    have hlast : (2 : ℝ) ^ (((j : ℕ) : ℤ) - (j + 1 : ℕ)) = (2 : ℝ)⁻¹ := by
      rw [show ((j : ℕ) : ℤ) - (j + 1 : ℕ) = -1 by push_cast; ring, zpow_neg_one]
    have hfront : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℤ)) := by
      rw [show -((j + 1 : ℕ) : ℤ) = -1 + -(j : ℤ) by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_neg_one]
    rw [hsplit, hlast, hfront]
    linarith

lemma Hr_ge_one_64 (r : ℕ) (_hr : 1 ≤ r) (t : ℝ) (ht : 0 ≤ t) :
    (1 / 64 : ℝ) ≤ Hr r 160000 t := by
  let Q : ℕ := 160000
  let u : ℝ := 1 / 2
  by_cases hall : ∀ i ∈ Finset.range r, (Q : ℝ) ^ i * t < u
  · have hsum : 0 ≤ ∑ i ∈ Finset.range r, (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t) := by
      apply Finset.sum_nonneg
      intro i hi
      set y := (Q : ℝ) ^ i * t
      have hlt : y < 1 / 2 := hall i hi
      have hnn : 0 ≤ y := mul_nonneg (by positivity) ht
      have hq := J0_ge_quadratic y
      have hsq : y ^ 2 ≤ 1 / 4 := by nlinarith
      have hJ : 0 ≤ J0 y := by linarith
      exact mul_nonneg (by positivity) hJ
    have : Hr r Q t = 1 + ∑ i ∈ Finset.range r, (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t) := rfl
    linarith
  · push Not at hall
    have hj_ex : ∃ j ∈ Finset.range r, u ≤ (Q : ℝ) ^ j * t := hall
    let j := Nat.find hj_ex
    have hj_spec : j ∈ Finset.range r ∧ u ≤ (Q : ℝ) ^ j * t := Nat.find_spec hj_ex
    have hj_lt : j < r := Finset.mem_range.mp hj_spec.1
    have hj_min : ∀ i < j, (Q : ℝ) ^ i * t < u := by
      intro i hi
      by_contra hge
      push Not at hge
      exact Nat.find_min hj_ex hi ⟨Finset.mem_range.mpr (lt_trans hi hj_lt), hge⟩
    let x : ℝ := (Q : ℝ) ^ j * t
    have hx_ge : (1 / 2 : ℝ) ≤ x := hj_spec.2
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_ge
    have hsplit_sum : ∑ i ∈ Finset.range r, (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t) =
        (∑ i ∈ Finset.range j, (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t)) +
          (2 : ℝ) ^ j * J0 x +
          ∑ i ∈ Finset.Ico (j + 1) r, (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t) := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hj_lt)]
      rw [Finset.sum_eq_sum_Ico_succ_bot hj_lt]
      ring
    have h_early : ∑ i ∈ Finset.range j, (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t) ≥
        ∑ i ∈ Finset.range j, (2 : ℝ) ^ i -
          (2 : ℝ) ^ j * ((1 / 4 : ℝ) * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / (2 * (Q : ℝ) ^ 2 - 1)) := by
      have hterm : ∀ i ∈ Finset.range j,
          (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t) ≥
            (2 : ℝ) ^ i - (2 : ℝ) ^ i * (((Q : ℝ) ^ i * t) ^ 2 / 4) := by
        intro i _
        have hq := J0_ge_quadratic ((Q : ℝ) ^ i * t)
        have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ i := by positivity
        nlinarith
      have hsum1 := Finset.sum_le_sum hterm
      simp only [Finset.sum_sub_distrib] at hsum1
      have hdef : ∑ i ∈ Finset.range j, (2 : ℝ) ^ i * (((Q : ℝ) ^ i * t) ^ 2 / 4) ≤
          (2 : ℝ) ^ j * ((1 / 4 : ℝ) * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / (2 * (Q : ℝ) ^ 2 - 1)) := by
        have hterm2 : ∀ i ∈ Finset.range j,
            (2 : ℝ) ^ i * (((Q : ℝ) ^ i * t) ^ 2 / 4) ≤
              (2 : ℝ) ^ j * (1 / 4 * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2)) *
                ((2 * (Q : ℝ) ^ 2)⁻¹) ^ (j - i) := by
          intro i hi
          have hij : i < j := Finset.mem_range.mp hi
          have h1 : (Q : ℝ) ^ i * t ≤ x / (Q : ℝ) ^ (j - i) := by
            rw [le_div_iff₀ (by positivity)]
            simp only [x]
            rw [mul_assoc, mul_comm t, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hij.le]
          have h2 : (Q : ℝ) ^ i * t ≤ u * (Q : ℝ) / (Q : ℝ) ^ (j - i) := by
            have hlt := hj_min (j - 1) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hij) one_pos)
            rw [le_div_iff₀ (by positivity)]
            have hj1 : j = (j - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hij)).symm
            calc (Q : ℝ) ^ i * t * (Q : ℝ) ^ (j - i)
                = ((Q : ℝ) ^ i * (Q : ℝ) ^ (j - i)) * t := by ring
              _ = (Q : ℝ) ^ j * t := by rw [← pow_add, Nat.add_sub_cancel' hij.le]
              _ = ((Q : ℝ) ^ (j - 1) * t) * (Q : ℝ) := by
                  conv_lhs => rw [hj1, pow_succ]
                  ring
              _ ≤ u * (Q : ℝ) := by gcongr
          have hsq_min : ((Q : ℝ) ^ i * t) ^ 2 ≤
              min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / ((Q : ℝ) ^ (j - i)) ^ 2 := by
            rw [le_div_iff₀ (by positivity), le_min_iff]
            constructor
            · rw [← le_div_iff₀ (by positivity)]
              calc ((Q : ℝ) ^ i * t) ^ 2 ≤ (x / (Q : ℝ) ^ (j - i)) ^ 2 := by gcongr
                _ = x ^ 2 / ((Q : ℝ) ^ (j - i)) ^ 2 := by ring
            · rw [← le_div_iff₀ (by positivity)]
              calc ((Q : ℝ) ^ i * t) ^ 2 ≤ (u * (Q : ℝ) / (Q : ℝ) ^ (j - i)) ^ 2 := by gcongr
                _ = (Q : ℝ) ^ 2 * u ^ 2 / ((Q : ℝ) ^ (j - i)) ^ 2 := by ring
          have h2pow : (2 : ℝ) ^ i = (2 : ℝ) ^ j / (2 : ℝ) ^ (j - i) := by
            rw [eq_div_iff (by positivity), ← pow_add, Nat.add_sub_cancel' hij.le]
          calc (2 : ℝ) ^ i * (((Q : ℝ) ^ i * t) ^ 2 / 4)
              ≤ (2 : ℝ) ^ i * ((min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / ((Q : ℝ) ^ (j - i)) ^ 2) / 4) := by
                gcongr
            _ = (2 : ℝ) ^ j * (1 / 4 * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2)) *
                  ((2 * (Q : ℝ) ^ 2)⁻¹) ^ (j - i) := by
                rw [h2pow]
                have hqpow : ((Q : ℝ) ^ (j - i)) ^ 2 = ((Q : ℝ) ^ 2) ^ (j - i) := by ring
                rw [hqpow, inv_pow, mul_pow]
                ring
        have hsum2 := Finset.sum_le_sum hterm2
        rw [← Finset.mul_sum] at hsum2
        let ρ : ℝ := (2 * (Q : ℝ) ^ 2)⁻¹
        have hρ_pos : 0 < ρ := by positivity
        have hgeom : ∑ i ∈ Finset.range j, ρ ^ (j - i) ≤ 1 / (2 * (Q : ℝ) ^ 2 - 1) := by
          have hsum_eq : ∑ i ∈ Finset.range j, ρ ^ (j - i) =
              ∑ k ∈ Finset.range j, ρ ^ (k + 1) := by
            rw [← Finset.sum_range_reflect (fun k => ρ ^ (k + 1)) j]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i < j := Finset.mem_range.mp hi
            congr 1; omega
          rw [hsum_eq]
          have hgs : ∑ k ∈ Finset.range j, ρ ^ (k + 1) = ρ * (1 - ρ ^ j) / (1 - ρ) := by
            have hmul : ∑ k ∈ Finset.range j, ρ ^ (k + 1) = ρ * ∑ k ∈ Finset.range j, ρ ^ k := by
              simp only [pow_succ', Finset.mul_sum]
            rw [hmul]
            have := geom_sum_mul ρ j
            have h1ρ : 1 - ρ ≠ 0 := by norm_num [ρ, Q]
            calc ρ * ∑ k ∈ Finset.range j, ρ ^ k
                = ρ * ((1 - ρ ^ j) / (1 - ρ)) := by
                  congr 1; rw [eq_div_iff h1ρ]; linarith
              _ = ρ * (1 - ρ ^ j) / (1 - ρ) := by ring
          rw [hgs]
          have hle1 : 1 - ρ ^ j ≤ 1 := by linarith [pow_nonneg hρ_pos.le j]
          have h1ρ_pos : 0 < 1 - ρ := by norm_num [ρ, Q]
          calc ρ * (1 - ρ ^ j) / (1 - ρ)
              ≤ ρ * 1 / (1 - ρ) := by gcongr
            _ = 1 / (2 * (Q : ℝ) ^ 2 - 1) := by simp only [ρ]; field_simp; ring
        calc ∑ i ∈ Finset.range j, (2 : ℝ) ^ i * (((Q : ℝ) ^ i * t) ^ 2 / 4)
            ≤ (2 : ℝ) ^ j * (1 / 4 * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2)) *
                ∑ i ∈ Finset.range j, ρ ^ (j - i) := hsum2
          _ ≤ (2 : ℝ) ^ j * (1 / 4 * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2)) *
                (1 / (2 * (Q : ℝ) ^ 2 - 1)) := by gcongr
          _ = (2 : ℝ) ^ j * ((1 / 4 : ℝ) * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / (2 * (Q : ℝ) ^ 2 - 1)) := by ring
      linarith
    have h_late : ∑ i ∈ Finset.Ico (j + 1) r, (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t) ≥
        -((2 : ℝ) ^ j * (6 * x ^ (-(1 / 2 : ℝ)) / 398)) := by
      have hterm : ∀ i ∈ Finset.Ico (j + 1) r,
          (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t) ≥
            -((2 : ℝ) ^ j * (3 * x ^ (-(1 / 2 : ℝ))) * ((2 / 400 : ℝ) ^ (i - j))) := by
        intro i hi
        have hij : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hqpos : 0 < (Q : ℝ) ^ i * t := mul_pos (by positivity) (by
          by_contra h0; push Not at h0
          have : t = 0 := le_antisymm h0 ht
          simp [this, x] at hx_pos)
        have hb := abs_J0_le_three_mul_rpow ((Q : ℝ) ^ i * t) hqpos
        have hqpow : (Q : ℝ) ^ i * t = x * (Q : ℝ) ^ (i - j) := by
          simp only [x]
          rw [mul_comm ((Q : ℝ) ^ j * t), ← mul_assoc, ← pow_add, show i - j + j = i by omega]
        rw [hqpow, Real.mul_rpow hx_pos.le (by positivity)] at hb
        have hqr : ((Q : ℝ) ^ (i - j)) ^ (-(1 / 2 : ℝ)) = (1 / 400 : ℝ) ^ (i - j) := by
          have hq400 : (Q : ℝ) = (400 : ℝ) ^ 2 := by norm_num [Q]
          rw [hq400, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          rw [show ((2 * (i - j) : ℕ) : ℝ) * -(1 / 2 : ℝ) = -((i - j : ℕ) : ℝ) by push_cast; ring]
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, one_div]
        rw [hqr] at hb
        have h2pow : (2 : ℝ) ^ i = (2 : ℝ) ^ j * (2 : ℝ) ^ (i - j) := by
          rw [← pow_add]; congr 1; omega
        have hJ_lb : -(3 * (x ^ (-(1 / 2 : ℝ)) * (1 / 400 : ℝ) ^ (i - j))) ≤
            J0 ((Q : ℝ) ^ i * t) := by
          rw [hqpow]
          exact (abs_le.mp hb).1
        calc (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t)
            ≥ (2 : ℝ) ^ i * -(3 * (x ^ (-(1 / 2 : ℝ)) * (1 / 400 : ℝ) ^ (i - j))) := by gcongr
          _ = -((2 : ℝ) ^ j * (3 * x ^ (-(1 / 2 : ℝ))) * ((2 / 400 : ℝ) ^ (i - j))) := by
              rw [h2pow, show (2 / 400 : ℝ) = 2 * (1 / 400) by norm_num, mul_pow]
              ring
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
      let ρ : ℝ := 2 / 400
      have hgeom : ∑ i ∈ Finset.Ico (j + 1) r, ρ ^ (i - j) ≤ 2 / 398 := by
        have hsub : ∑ i ∈ Finset.Ico (j + 1) r, ρ ^ (i - j) =
            ∑ k ∈ Finset.range (r - (j + 1)), ρ ^ (k + 1) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; omega
        have hmul : ∑ k ∈ Finset.range (r - (j + 1)), ρ ^ (k + 1) =
            ρ * ∑ k ∈ Finset.range (r - (j + 1)), ρ ^ k := by
          simp only [pow_succ', Finset.mul_sum]
        rw [hsub, hmul]
        have hgs : ∑ k ∈ Finset.range (r - (j + 1)), ρ ^ k ≤ 1 / (1 - ρ) := by
          have hmul2 := geom_sum_mul ρ (r - (j + 1))
          have h1ρ : 0 < 1 - ρ := by norm_num [ρ]
          have hle1 : 1 - ρ ^ (r - (j + 1)) ≤ 1 := by linarith [pow_nonneg (by norm_num [ρ] : 0 ≤ ρ) (r - (j + 1))]
          rw [le_div_iff₀ h1ρ]
          linarith
        calc ρ * ∑ k ∈ Finset.range (r - (j + 1)), ρ ^ k
            ≤ ρ * (1 / (1 - ρ)) := by gcongr
          _ = 2 / 398 := by norm_num [ρ]
      have h3x : 0 ≤ (2 : ℝ) ^ j * (3 * x ^ (-(1 / 2 : ℝ))) := by positivity
      calc ∑ i ∈ Finset.Ico (j + 1) r, (2 : ℝ) ^ i * J0 ((Q : ℝ) ^ i * t)
          ≥ -((2 : ℝ) ^ j * (3 * x ^ (-(1 / 2 : ℝ))) * ∑ i ∈ Finset.Ico (j + 1) r, ρ ^ (i - j)) := hsum
        _ ≥ -((2 : ℝ) ^ j * (3 * x ^ (-(1 / 2 : ℝ))) * (2 / 398)) := by gcongr
        _ = -((2 : ℝ) ^ j * (6 * x ^ (-(1 / 2 : ℝ)) / 398)) := by ring
    have h_base : 1 + ∑ i ∈ Finset.range j, (2 : ℝ) ^ i = (2 : ℝ) ^ j := by
      have := geometric_sum_inv_two j
      have hmul : (2 : ℝ) ^ j * ((2 : ℝ) ^ (-(j : ℤ)) + ∑ i ∈ Finset.range j, (2 : ℝ) ^ ((i : ℤ) - j)) =
          (2 : ℝ) ^ j * 1 := by rw [this]
      rw [mul_add, Finset.mul_sum] at hmul
      have h1 : (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        simp
      have h2 : ∀ i ∈ Finset.range j, (2 : ℝ) ^ j * (2 : ℝ) ^ ((i : ℤ) - j) = (2 : ℝ) ^ i := by
        intro i _
        rw [← zpow_natCast (2 : ℝ) j, ← zpow_add₀ (by norm_num),
          show (j : ℤ) + ((i : ℤ) - j) = (i : ℤ) by ring, zpow_natCast]
      rw [h1, Finset.sum_congr rfl h2] at hmul
      linarith
    have h_main : Hr r Q t ≥ (2 : ℝ) ^ j *
        (1 + J0 x - (1 / 4 : ℝ) * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / (2 * (Q : ℝ) ^ 2 - 1) -
          6 * x ^ (-(1 / 2 : ℝ)) / 398) := by
      rw [Hr, hsplit_sum]
      linarith
    have h_inner : (1 / 64 : ℝ) ≤
        1 + J0 x - (1 / 4 : ℝ) * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / (2 * (Q : ℝ) ^ 2 - 1) -
          6 * x ^ (-(1 / 2 : ℝ)) / 398 := by
      have hL : 6 * x ^ (-(1 / 2 : ℝ)) / 398 ≤ 1 / 32 := by
        have hx_rpow : x ^ (-(1 / 2 : ℝ)) ≤ 2 := by
          rw [Real.rpow_neg hx_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hx_pos _) (by norm_num)]
          rw [show (2 : ℝ)⁻¹ = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        linarith
      rcases le_total x 144 with hx144 | hx144
      · have hJ := J0_ge_neg_fifteen_sixteenths x hx_pos.le
        have hmin : min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) ≤ 144 ^ 2 :=
          (min_le_left _ _).trans (by nlinarith [hx_pos.le])
        have hA : (1 / 4 : ℝ) * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / (2 * (Q : ℝ) ^ 2 - 1) ≤ 1 / 64 := by
          have hqpos : (0 : ℝ) < 2 * (Q : ℝ) ^ 2 - 1 := by norm_num [Q]
          calc (1 / 4 : ℝ) * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / (2 * (Q : ℝ) ^ 2 - 1)
              ≤ (1 / 4 : ℝ) * 144 ^ 2 / (2 * (Q : ℝ) ^ 2 - 1) := by gcongr
            _ ≤ 1 / 64 := by norm_num [Q]
        linarith
      · have hJ : -(1 / 4 : ℝ) ≤ J0 x := by
          have hb := abs_J0_le_three_mul_rpow x hx_pos
          have hrpow : x ^ (-(1 / 2 : ℝ)) ≤ 1 / 12 := by
            rw [Real.rpow_neg hx_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hx_pos _) (by norm_num)]
            rw [show (1 / 12 : ℝ)⁻¹ = (144 : ℝ) ^ (1 / 2 : ℝ) by norm_num]
            exact Real.rpow_le_rpow (by norm_num) hx144 (by norm_num)
          have h1 : |J0 x| ≤ 1 / 4 := by linarith
          linarith [(abs_le.mp h1).1]
        have hmin : min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) ≤ (Q : ℝ) ^ 2 * u ^ 2 := min_le_right _ _
        have hA : (1 / 4 : ℝ) * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / (2 * (Q : ℝ) ^ 2 - 1) ≤ 1 / 8 := by
          have hqpos : (0 : ℝ) < 2 * (Q : ℝ) ^ 2 - 1 := by norm_num [Q]
          calc (1 / 4 : ℝ) * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) / (2 * (Q : ℝ) ^ 2 - 1)
              ≤ (1 / 4 : ℝ) * ((Q : ℝ) ^ 2 * u ^ 2) / (2 * (Q : ℝ) ^ 2 - 1) := by gcongr
            _ ≤ 1 / 8 := by norm_num [Q, u]
        linarith
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := by
      exact_mod_cast Nat.one_le_pow j 2 (by norm_num)
    calc (1 / 64 : ℝ) ≤ (2 : ℝ) ^ j * (1 / 64 : ℝ) := by linarith
      _ ≤ (2 : ℝ) ^ j * (1 + J0 x - (1 / 4 : ℝ) * min (x ^ 2) ((Q : ℝ) ^ 2 * u ^ 2) /
            (2 * (Q : ℝ) ^ 2 - 1) - 6 * x ^ (-(1 / 2 : ℝ)) / 398) := by gcongr
      _ ≤ Hr r Q t := h_main

lemma lemma_12_1 :
    ∃ (Q : ℕ) (κ : ℝ), 2 ≤ Q ∧ 0 < κ ∧
      (∀ r : ℕ, Hr r Q 0 = (2 : ℝ) ^ r) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ t : ℝ, 0 ≤ t → κ ≤ Hr r Q t) :=
  ⟨160000, 1 / 64, by norm_num, by norm_num, fun r => Hr_zero r 160000, Hr_ge_one_64⟩

private lemma pow_lt_two_pow_eventually (C : ℕ) : ∀ᶠ r : ℕ in atTop, r ^ C < 2 ^ r := by
  have htend : Tendsto (fun r : ℕ => ((r : ℝ) ^ C) / (2 : ℝ) ^ r) atTop (nhds 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr
  have hr' : ((r : ℝ) ^ C) < (2 : ℝ) ^ r := (div_lt_one (by positivity)).mp hr
  exact_mod_cast hr'

theorem asymptotic_closing
    (h : ∀ r : ℕ, 1 ≤ r → ∃ (P : Finset ℝ²) (A : Finset ℝ),
      A.card = r ∧ (∀ a ∈ A, 0 < a) ∧
      ¬ (SimpleGraph.DistancePlaneGraph (A : Set ℝ) (P : Set ℝ²)).Colorable (2 ^ r - 1)) :
    ¬ (∃ C : ℕ, ∀ᶠ r : ℕ in atTop, ∀ (P : Finset ℝ²) (A : Finset ℝ), A.card = r →
      (∀ a ∈ A, 0 < a) →
      (SimpleGraph.DistancePlaneGraph (A : Set ℝ) (P : Set ℝ²)).chromaticNumber ≤
        (r ^ C : ℕ)) := by
  rintro ⟨C, hC⟩
  have h1 : ∀ᶠ r : ℕ in atTop, 1 ≤ r := eventually_ge_atTop 1
  have h2 := pow_lt_two_pow_eventually C
  obtain ⟨r, hr_bound, hr1, hr_lt⟩ := (hC.and (h1.and h2)).exists
  obtain ⟨P, A, hcard, hpos, hncol⟩ := h r hr1
  have hle := hr_bound P A hcard hpos
  have hcol : (SimpleGraph.DistancePlaneGraph (A : Set ℝ) (P : Set ℝ²)).Colorable (2 ^ r - 1) := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
    exact hle.trans (Nat.cast_le.mpr (Nat.le_sub_one_of_lt hr_lt))
  exact hncol hcol

end Erdos706
