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

public import Erdos643PartsI.Defs
public import Mathlib

/-!
# Prime Number Theorem Short-Interval Prime Gap Lemma
-/

@[expose] public section

namespace Erdos643

open Filter Asymptotics

/- === Module: PrimeGap === -/
section Mod_PrimeGap
open Complex Real MeasureTheory Filter Topology Set
open scoped Interval

namespace PrimeGapProof

/- ## Section 0: Small Calculus Helper -/

private lemma integral_real_exp_mul_left {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.exp (c * t) / c) (Real.exp (c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (Real.exp (c * x) * c) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (c * x)).comp x h1
    have h3 := h2.div_const c
    simpa [mul_div_cancel_right₀ _ hc] using h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b),
    sub_div]

/- ## Section 1: Cauchy Integral Formula on a Rectangle -/

/-- Counter-clockwise boundary integral of `F` around the rectangle `[a, b] × [c, d]`. -/
noncomputable def rectIntegral (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F (x + c * I)) - (∫ x : ℝ in a..b, F (x + d * I)) +
  I * (∫ y : ℝ in c..d, F (b + y * I)) - I * (∫ y : ℝ in c..d, F (a + y * I))

private lemma rectIntegral_eq_zero_of_differentiableOn {F : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hF : DifferentiableOn ℂ F (Icc a b ×ℂ Icc c d)) :
    rectIntegral F a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (a + c * I) (b + d * I)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul, uIcc_of_le hab, uIcc_of_le hcd] at h
  exact h hF

/-- On `[a, b] × [c, d]` with `a < 0 < b` and `c < 0 < d`, `∮ (1/z) dz = 2πi`. -/
private lemma rectIntegral_inv_eq_two_pi_I {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectIntegral (fun z ↦ 1 / z) a b c d = 2 * π * I := by
  unfold rectIntegral
  have hlog_horiz : ∀ y : ℝ, y ≠ 0 →
      ∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * I) =
        Complex.log (b + y * I) - Complex.log (a + y * I) := by
    intro y hy
    have hderiv : ∀ x ∈ uIcc a b,
        HasDerivAt (fun t : ℝ ↦ Complex.log ((t : ℂ) + (y : ℂ) * I))
          ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * I)) x := by
      intro x _
      have hslit : ((x : ℂ) + (y : ℂ) * I) ∈ slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        right
        simpa using hy
      have h1 : HasDerivAt (fun z : ℂ ↦ z + (y : ℂ) * I) 1 (x : ℂ) :=
        (hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * I)
      have hC : HasDerivAt (fun z : ℂ ↦ Complex.log (z + (y : ℂ) * I))
          (((x : ℂ) + (y : ℂ) * I)⁻¹ * 1) (x : ℂ) := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp (x : ℂ) h1
      simpa [one_div] using hC.comp_ofReal
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (y : ℂ) * I)) (uIcc a b) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun x _ h0 ↦ ?_
      have := congr_arg Complex.im h0
      simp at this
      exact hy this
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hlog_right :
      I * (∫ y : ℝ in c..d, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I)) =
        Complex.log (b + d * I) - Complex.log (b + c * I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hderiv : ∀ y ∈ uIcc c d,
        HasDerivAt (fun t : ℝ ↦ Complex.log ((b : ℂ) + (t : ℂ) * I))
          (I * ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I))) y := by
      intro y _
      have hslit : ((b : ℂ) + (y : ℂ) * I) ∈ slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        left
        simpa using hb
      have h1 : HasDerivAt (fun z : ℂ ↦ (b : ℂ) + z * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (b : ℂ)
      have hC : HasDerivAt (fun z : ℂ ↦ Complex.log ((b : ℂ) + z * I))
          (((b : ℂ) + (y : ℂ) * I)⁻¹ * I) (y : ℂ) := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp (y : ℂ) h1
      exact (hC.congr_deriv (by rw [one_div, mul_comm])).comp_ofReal
    have hcont : ContinuousOn (fun y : ℝ ↦ I * ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I))) (uIcc c d) := by
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const (by fun_prop) fun y _ h0 ↦ ?_)
      have := congr_arg Complex.re h0
      simp at this
      linarith
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hlog_left :
      I * (∫ y : ℝ in c..d, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)) =
        Complex.log (-(a + d * I)) - Complex.log (-(a + c * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hderiv : ∀ y ∈ uIcc c d,
        HasDerivAt (fun t : ℝ ↦ Complex.log (-((a : ℂ) + (t : ℂ) * I)))
          (I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I))) y := by
      intro y _
      have hslit : -((a : ℂ) + (y : ℂ) * I) ∈ slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        left
        simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        linarith
      have h1 : HasDerivAt (fun z : ℂ ↦ -((a : ℂ) + z * I)) (-I) (y : ℂ) := by
        have h0 : HasDerivAt (fun z : ℂ ↦ (a : ℂ) + z * I) I (y : ℂ) := by
          simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (a : ℂ)
        exact h0.neg
      have hC : HasDerivAt (fun z : ℂ ↦ Complex.log (-((a : ℂ) + z * I)))
          ((-((a : ℂ) + (y : ℂ) * I))⁻¹ * (-I)) (y : ℂ) := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp (y : ℂ) h1
      have hdeq : (-((a : ℂ) + (y : ℂ) * I))⁻¹ * (-I) = I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I)) := by
        have hne : (a : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦ by
          have := congr_arg Complex.re h0; simp at this; linarith
        rw [inv_neg, neg_mul_neg, one_div, mul_comm]
      exact (hC.congr_deriv hdeq).comp_ofReal
    have hcont : ContinuousOn (fun y : ℝ ↦ I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I))) (uIcc c d) := by
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const (by fun_prop) fun y _ h0 ↦ ?_)
      have := congr_arg Complex.re h0
      simp at this
      linarith
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  dsimp only
  rw [hlog_horiz c hc.ne, hlog_horiz d hd.ne', hlog_right, hlog_left]
  have hneg_d : Complex.log (-((a : ℂ) + (d : ℂ) * I)) =
      Complex.log ((a : ℂ) + (d : ℂ) * I) - π * I := by
    have hpos : 0 < ((a : ℂ) + (d : ℂ) * I).im := by simpa using hd
    apply Complex.ext
    · rw [Complex.log_re, sub_re, Complex.log_re, norm_neg]
      simp
    · simp only [Complex.log_im, sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero]
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hpos]
  have hneg_c : Complex.log (-((a : ℂ) + (c : ℂ) * I)) =
      Complex.log ((a : ℂ) + (c : ℂ) * I) + π * I := by
    have hneg : ((a : ℂ) + (c : ℂ) * I).im < 0 := by simpa using hc
    apply Complex.ext
    · rw [Complex.log_re, add_re, Complex.log_re, norm_neg]
      simp
    · simp only [Complex.log_im, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero]
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hneg]
  rw [hneg_d, hneg_c]
  ring

/-- Cauchy integral formula at `0` on a rectangle `[a, b] × [c, d]` containing `0` in its interior. -/
private lemma rectIntegral_div_eq_two_pi_I_mul {F : ℂ → ℂ} {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d)
    (hF : DifferentiableOn ℂ F (Icc a b ×ℂ Icc c d)) :
    rectIntegral (fun z ↦ F z / z) a b c d = 2 * π * I * F 0 := by
  have hnhds : (Icc a b ×ℂ Icc c d) ∈ 𝓝 (0 : ℂ) := by
    have h1 : Ioo a b ×ℂ Ioo c d ⊆ Icc a b ×ℂ Icc c d :=
      inter_subset_inter (preimage_mono Ioo_subset_Icc_self) (preimage_mono Ioo_subset_Icc_self)
    refine Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ?_) h1
    simp [mem_reProdIm, ha, hb, hc, hd]
  have hdslope : DifferentiableOn ℂ (dslope F 0) (Icc a b ×ℂ Icc c d) :=
    (Complex.differentiableOn_dslope hnhds).mpr hF
  have h0 : rectIntegral (dslope F 0) a b c d = 0 :=
    rectIntegral_eq_zero_of_differentiableOn (ha.trans hb).le (hc.trans hd).le hdslope
  have hinv : rectIntegral (fun z ↦ 1 / z) a b c d = 2 * π * I :=
    rectIntegral_inv_eq_two_pi_I ha hb hc hd
  have hdecomp : ∀ z : ℂ, z ≠ 0 → F z / z = dslope F 0 z + F 0 * (1 / z) := by
    intro z hz
    rw [dslope_of_ne F hz, slope_def_field, sub_zero]
    field_simp
    ring
  have hcont_dslope : ContinuousOn (dslope F 0) (Icc a b ×ℂ Icc c d) := hdslope.continuousOn
  have hseg_horiz : ∀ y : ℝ, y ∈ Icc c d → y ≠ 0 →
      ∫ x : ℝ in a..b, F (x + y * I) / (x + y * I) =
        (∫ x : ℝ in a..b, dslope F 0 (x + y * I)) +
        F 0 * (∫ x : ℝ in a..b, (1 : ℂ) / (x + y * I)) := by
    intro y hy hy0
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h ↦ by
      have := congr_arg Complex.im h; simp at this; exact hy0 this
    have h1 : IntervalIntegrable (fun x : ℝ ↦ dslope F 0 (x + y * I)) volume a b := by
      refine (hcont_dslope.comp (by fun_prop) fun x hx ↦ ?_).intervalIntegrable
      rw [uIcc_of_le (ha.trans hb).le] at hx
      exact ⟨by simpa using hx, by simpa using hy⟩
    have h2 : IntervalIntegrable (fun x : ℝ ↦ F 0 * ((1 : ℂ) / (x + y * I))) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
      intro x _; exact hne x
    calc ∫ x : ℝ in a..b, F (x + y * I) / (x + y * I)
        = ∫ x : ℝ in a..b, (dslope F 0 (x + y * I) + F 0 * ((1 : ℂ) / (x + y * I))) :=
          intervalIntegral.integral_congr fun x _ ↦ hdecomp _ (hne x)
      _ = (∫ x : ℝ in a..b, dslope F 0 (x + y * I)) +
          ∫ x : ℝ in a..b, F 0 * ((1 : ℂ) / (x + y * I)) :=
          intervalIntegral.integral_add h1 h2
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hseg_vert : ∀ x : ℝ, x ∈ Icc a b → x ≠ 0 →
      ∫ y : ℝ in c..d, F (x + y * I) / (x + y * I) =
        (∫ y : ℝ in c..d, dslope F 0 (x + y * I)) +
        F 0 * (∫ y : ℝ in c..d, (1 : ℂ) / (x + y * I)) := by
    intro x hx hx0
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h ↦ by
      have := congr_arg Complex.re h; simp at this; exact hx0 this
    have h1 : IntervalIntegrable (fun y : ℝ ↦ dslope F 0 (x + y * I)) volume c d := by
      refine (hcont_dslope.comp (by fun_prop) fun y hy ↦ ?_).intervalIntegrable
      rw [uIcc_of_le (hc.trans hd).le] at hy
      exact ⟨by simpa using hx, by simpa using hy⟩
    have h2 : IntervalIntegrable (fun y : ℝ ↦ F 0 * ((1 : ℂ) / (x + y * I))) volume c d := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
      intro y _; exact hne y
    calc ∫ y : ℝ in c..d, F (x + y * I) / (x + y * I)
        = ∫ y : ℝ in c..d, (dslope F 0 (x + y * I) + F 0 * ((1 : ℂ) / (x + y * I))) :=
          intervalIntegral.integral_congr fun y _ ↦ hdecomp _ (hne y)
      _ = (∫ y : ℝ in c..d, dslope F 0 (x + y * I)) +
          ∫ y : ℝ in c..d, F 0 * ((1 : ℂ) / (x + y * I)) :=
          intervalIntegral.integral_add h1 h2
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  unfold rectIntegral at h0 hinv ⊢
  dsimp only at hinv ⊢
  rw [hseg_horiz c ⟨le_rfl, (hc.trans hd).le⟩ hc.ne,
      hseg_horiz d ⟨(hc.trans hd).le, le_rfl⟩ hd.ne',
      hseg_vert b ⟨(ha.trans hb).le, le_rfl⟩ hb.ne',
      hseg_vert a ⟨le_rfl, (ha.trans hb).le⟩ ha.ne]
  linear_combination h0 + F 0 * hinv

/- ## Section 2: Rectangular Newman's Analytic Theorem -/

/-- The truncated Laplace transform `g_T(z) = ∫_0^T f(t) e^{-zt} dt`. -/
noncomputable def laplaceTrunc (f : ℝ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * t)

/-- The Newman weight kernel `K_{T, R}(z) = e^{Tz} (1 + z^2 / R^2) / z`. -/
noncomputable def newmanKernel (T R : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) / z

/-- `laplaceTrunc f T` is entire for measurable bounded `f` and `T ≥ 0`. -/
private lemma differentiable_laplaceTrunc {f : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (laplaceTrunc f T) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t ↦ f t * Complex.exp (-z * t)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ f t * (-(t : ℂ) * Complex.exp (-z * t))
  let M : ℝ := B * T * Real.exp ((‖z₀‖ + 1) * T)
  have h_res : HasDerivAt (fun z ↦ ∫ t in (0 : ℝ)..T, F z t) (∫ t in (0 : ℝ)..T, F' z₀ t) z₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ M)
      (Metric.ball_mem_nhds z₀ zero_lt_one) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      exact (hf_meas.mul (by fun_prop)).aestronglyMeasurable
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine Integrable.mono'
        (integrableOn_const (C := B * Real.exp (‖z₀‖ * T)) (hs := measure_Ioc_lt_top.ne))
        (hf_meas.mul (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
        calc (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
          _ ≤ |z₀.re| * t := by nlinarith [neg_le_abs z₀.re, ht.1]
          _ ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z₀) ht.1.le
          _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg z₀)
      exact mul_le_mul (hf_bdd t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hB
    · exact (hf_meas.mul (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t ht z hz ↦ ?_
      rw [uIoc_of_le hT] at ht
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = ‖z₀‖ + 1 := add_comm _ _
      simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
        Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
        calc (-z * (t : ℂ)).re = -z.re * t := by simp
          _ ≤ |z.re| * t := by nlinarith [neg_le_abs z.re, ht.1]
          _ ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) ht.1.le
          _ ≤ (‖z₀‖ + 1) * T := mul_le_mul hz_norm ht.2 ht.1.le (by positivity)
      calc ‖f t‖ * (t * Real.exp (-z * (t : ℂ)).re)
          ≤ B * (T * Real.exp ((‖z₀‖ + 1) * T)) :=
            mul_le_mul (hf_bdd t ht.1.le)
              (mul_le_mul ht.2 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hT)
              (mul_nonneg ht.1.le (Real.exp_nonneg _)) hB
        _ = M := by ring
    · refine Filter.Eventually.of_forall fun t _ z _ ↦ ?_
      have h1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
      have h2 := (Complex.hasDerivAt_exp (-z * (t : ℂ))).comp z h1
      simpa [F, F', Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (f t)
  exact h_res.differentiableAt

/-- Tail bound for `g(z) - g_T(z)` when `Re z > 0`. -/
private lemma norm_sub_laplaceTrunc_le {f : ℝ → ℂ} {g : ℂ → ℂ} {B : ℝ} (_hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ B)
    (h_lap : ∀ z : ℂ, 0 < z.re → ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * t) = g z)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖g z - laplaceTrunc f T z‖ ≤ B * Real.exp (-T * z.re) / z.re := by
  have hint_all : IntegrableOn (fun t : ℝ ↦ f t * Complex.exp (-z * t)) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul B)
      (hf_meas.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hf_bdd t ht.le) (Real.exp_nonneg _)
  have hsplit : ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * t) =
      (∫ t in Ioc (0 : ℝ) T, f t * Complex.exp (-z * t)) +
      (∫ t in Ioi T, f t * Complex.exp (-z * t)) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self)
      (hint_all.mono_set (Ioi_subset_Ioi hT)), Ioc_union_Ioi_eq_Ioi hT]
  have hdiff : g z - laplaceTrunc f T z = ∫ t in Ioi T, f t * Complex.exp (-z * t) := by
    rw [← h_lap z hz, hsplit, laplaceTrunc, intervalIntegral.integral_of_le hT]
    ring
  rw [hdiff]
  calc ‖∫ t in Ioi T, f t * Complex.exp (-z * t)‖
      ≤ ∫ t in Ioi T, ‖f t * Complex.exp (-z * t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi T, B * Real.exp (-z.re * t) := by
        refine setIntegral_mono_on (hint_all.mono_set (Ioi_subset_Ioi hT)).norm
          ((integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) T).const_mul B)
          measurableSet_Ioi fun t ht ↦ ?_
        rw [norm_mul, Complex.norm_exp]
        have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hf_bdd t (hT.trans ht.le)) (Real.exp_nonneg _)
    _ = B * ∫ t in Ioi T, Real.exp (-z.re * t) := integral_const_mul _ _
    _ = B * (-Real.exp (-z.re * T) / (-z.re)) := by
        rw [integral_exp_mul_Ioi (a := -z.re) (by linarith) T]
    _ = B * Real.exp (-T * z.re) / z.re := by
        rw [neg_div_neg_eq, mul_div_assoc]; ring_nf

/-- Bound for `g_T(z)` when `Re z < 0`. -/
private lemma norm_laplaceTrunc_le_of_re_neg {f : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ B)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖laplaceTrunc f T z‖ ≤ B * Real.exp (-T * z.re) / (-z.re) := by
  unfold laplaceTrunc
  calc ‖∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * t)‖
      ≤ ∫ t in (0 : ℝ)..T, ‖f t * Complex.exp (-z * t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t) := by
        refine intervalIntegral.integral_mono_on hT ?_ ?_ fun t ht ↦ ?_
        · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
          refine (Integrable.mono' (integrableOn_const (C := B * Real.exp (-z.re * T))
              (hs := measure_Ioc_lt_top.ne))
            (hf_meas.mul (by fun_prop)).aestronglyMeasurable ?_).norm
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simp only [Pi.mul_apply, norm_mul, Complex.norm_exp]
          have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
          rw [hre]
          exact mul_le_mul (hf_bdd t ht.1.le)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
            (Real.exp_nonneg _) hB
        · exact (continuous_const.mul (by fun_prop)).intervalIntegrable 0 T
        · rw [norm_mul, Complex.norm_exp]
          have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1) (Real.exp_nonneg _)
    _ = B * ∫ t in (0 : ℝ)..T, Real.exp (-z.re * t) := intervalIntegral.integral_const_mul _ _
    _ = B * ((Real.exp (-z.re * T) - 1) / (-z.re)) := by
        have hne : -z.re ≠ 0 := by linarith
        rw [integral_real_exp_mul_left hne]
        simp
    _ ≤ B * (Real.exp (-T * z.re) / (-z.re)) := by
        have hpos : 0 < -z.re := by linarith
        rw [show -z.re * T = -T * z.re by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hpos.le) hB
    _ = B * Real.exp (-T * z.re) / (-z.re) := by ring

/-- Pointwise bound on `|(1 + z^2 / R^2) / z|` along horizontal edges `Im z = ± R`, `|Re z| ≤ R`. -/
private lemma norm_kernel_factor_horiz {R x sgn : ℝ} (hR : 0 < R) (hsgn : sgn = 1 ∨ sgn = -1)
    (hx : |x| ≤ R) :
    ‖(1 + ((x : ℂ) + (sgn * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2) /
        ((x : ℂ) + (sgn * R : ℝ) * I)‖ ≤ 3 * |x| / R ^ 2 := by
  set z : ℂ := (x : ℂ) + (sgn * R : ℝ) * I
  have hsgn2 : (sgn : ℂ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum : 1 + z ^ 2 / (R : ℂ) ^ 2 = (x : ℂ) * ((x : ℂ) + 2 * (sgn * R : ℝ) * I) / (R : ℂ) ^ 2 := by
    have hz2 : z ^ 2 = (x : ℂ) ^ 2 - (R : ℂ) ^ 2 + 2 * (x : ℂ) * (sgn * R : ℝ) * I := by
      simp only [z, ofReal_mul]
      have hI : I ^ 2 = -1 := Complex.I_sq
      calc ((x : ℂ) + (sgn : ℂ) * (R : ℂ) * I) ^ 2
          = (x : ℂ) ^ 2 + 2 * (x : ℂ) * ((sgn : ℂ) * (R : ℂ)) * I +
              (sgn : ℂ) ^ 2 * (R : ℂ) ^ 2 * I ^ 2 := by ring
        _ = (x : ℂ) ^ 2 - (R : ℂ) ^ 2 + 2 * (x : ℂ) * ((sgn : ℂ) * (R : ℂ)) * I := by
            rw [hsgn2, hI]; ring
    rw [hz2]
    field_simp
    ring
  have hz_ge : R ≤ ‖z‖ := by
    have him : |z.im| = R := by
      simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
    exact him ▸ Complex.abs_im_le_norm z
  have hfac_le : ‖(x : ℂ) + 2 * (sgn * R : ℝ) * I‖ ≤ 3 * R := by
    have h1 : ‖(x : ℂ) + 2 * (sgn * R : ℝ) * I‖ ≤ ‖(x : ℂ)‖ + ‖(2 : ℂ) * (sgn * R : ℝ) * I‖ :=
      norm_add_le _ _
    have h2 : ‖(2 : ℂ) * (sgn * R : ℝ) * I‖ = 2 * R := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
    rw [Complex.norm_real, Real.norm_eq_abs, h2] at h1
    linarith
  rw [hnum, norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have h1 : |x| * ‖(x : ℂ) + 2 * (sgn * R : ℝ) * I‖ / R ^ 2 / ‖z‖ ≤
      |x| * (3 * R) / R ^ 2 / R := by
    refine div_le_div₀ (by positivity) ?_ hR hz_ge
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_le (abs_nonneg x)) (by positivity)
  calc |x| * ‖(x : ℂ) + 2 * (sgn * R : ℝ) * I‖ / R ^ 2 / ‖z‖
      ≤ |x| * (3 * R) / R ^ 2 / R := h1
    _ = 3 * |x| / R ^ 2 := by field_simp

/-- Pointwise bound on `|(1 + z^2 / R^2) / z|` whenever `‖z‖ ≤ 2 * R` and `0 < r ≤ ‖z‖`. -/
private lemma norm_kernel_factor_general {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {z : ℂ}
    (hz_lo : r ≤ ‖z‖) (hz_hi : ‖z‖ ≤ 2 * R) :
    ‖(1 + z ^ 2 / (R : ℂ) ^ 2) / z‖ ≤ 5 / r := by
  rw [norm_div]
  have hnum : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
    calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖
        ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
          rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hR]
      _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
          gcongr
      _ = 5 := by field_simp; ring
  exact div_le_div₀ (by norm_num) hnum hr hz_lo

/-- **Newman's Analytic Theorem** (proved via a rectangular contour). -/
theorem newman_analytic_theorem {f : ℝ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} {B : ℝ}
    (hB : 0 < B) (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ B)
    (hU_open : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (h_lap : ∀ z : ℂ, 0 < z.re → ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * t) = g z) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := 64 * B / (π * ε) + 1
  have hR : 0 < R := by positivity
  -- Choose δ ∈ (0, R] such that [-δ, R] × [-R, R] ⊆ U
  have hcompact : IsCompact ({0} ×ℂ Icc (-R) R) := by
    have : ({0} ×ℂ Icc (-R) R) = (fun y : ℝ ↦ (y : ℂ) * I) '' Icc (-R) R := by
      ext z
      simp only [mem_reProdIm, mem_singleton_iff, mem_image, mem_Icc]
      constructor
      · rintro ⟨hre, him⟩
        refine ⟨z.im, him, ?_⟩
        apply Complex.ext <;> simp [hre]
      · rintro ⟨y, hy, rfl⟩
        simp [hy]
    rw [this]
    exact isCompact_Icc.image (by fun_prop)
  have hsub_seg : ({0} ×ℂ Icc (-R) R) ⊆ U := fun z hz ↦
    hU_sub (show (0 : ℝ) ≤ z.re by rw [Set.mem_singleton_iff.mp hz.1])
  obtain ⟨η, hη_pos, hthick⟩ := hcompact.exists_thickening_subset_open hU_open hsub_seg
  set δ : ℝ := min (η / 2) R
  have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) hR
  have hδ_le_R : δ ≤ R := min_le_right _ _
  have hδ_lt_η : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  have hrect_sub : Icc (-δ) R ×ℂ Icc (-R) R ⊆ U := by
    intro z ⟨hre, him⟩
    by_cases h0 : 0 ≤ z.re
    · exact hU_sub h0
    · apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨(z.im : ℂ) * I, ⟨by simp, by simpa using him⟩, ?_⟩
      rw [Complex.dist_eq]
      have hdiff : z - (z.im : ℂ) * I = (z.re : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge h0)]
      linarith [hre.1]
  -- Bound g on the compact left rectangle [-δ, 0] × [-R, R]
  have hcompact_left : IsCompact (Icc (-δ) 0 ×ℂ Icc (-R) R) := by
    have : Icc (-δ) 0 ×ℂ Icc (-R) R =
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc (-δ) 0 ×ˢ Icc (-R) R) := by
      ext z
      simp only [mem_reProdIm, mem_image, mem_prod, Prod.exists]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨z.re, z.im, ⟨h1, h2⟩, Complex.re_add_im z⟩
      · rintro ⟨x, y, ⟨h1, h2⟩, rfl⟩
        simpa using ⟨h1, h2⟩
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hg_cont_rect : ContinuousOn g (Icc (-δ) R ×ℂ Icc (-R) R) :=
    (hg_diff.mono hrect_sub).continuousOn
  have hg_cont_left : ContinuousOn g (Icc (-δ) 0 ×ℂ Icc (-R) R) :=
    hg_cont_rect.mono (inter_subset_inter (preimage_mono (Icc_subset_Icc_right hR.le)) subset_rfl)
  obtain ⟨M₀, hM₀⟩ := hcompact_left.exists_bound_of_continuousOn hg_cont_left
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hg_bdd_left : ∀ z ∈ Icc (-δ) 0 ×ℂ Icc (-R) R, ‖g z‖ ≤ M := fun z hz ↦
    (hM₀ z hz).trans (le_trans (le_max_left _ _) (by linarith))
  -- Choose T₁ large enough that the left-boundary g-terms are < π * ε
  have hlim_left : Tendsto (fun T : ℝ ↦ (10 * M / R) / T + (10 * R * M / δ) * Real.exp (-T * δ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ (10 * M / R) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun T : ℝ ↦ (10 * R * M / δ) * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun T : ℝ ↦ -T * δ) atTop atBot := by
        have hmul : Tendsto (fun T : ℝ ↦ T * δ) atTop atTop :=
          tendsto_id.atTop_mul_const hδ_pos
        have hcomp : Tendsto (fun T : ℝ ↦ -(T * δ)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hmul
        simpa only [neg_mul] using hcomp
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (10 * R * M / δ)
    simpa using h1.add h2
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim_left) (π * ε) (by positivity)
  refine ⟨max T₁ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT)
  have hT_ge : T₁ ≤ T := (le_max_left _ _).trans hT
  have h_gt0 : laplaceTrunc f T 0 = ∫ t in (0 : ℝ)..T, f t := by
    simp [laplaceTrunc]
  rw [dist_eq_norm, norm_sub_rev, ← h_gt0]
  let gT : ℂ → ℂ := laplaceTrunc f T
  let F_K : ℂ → ℂ := fun z ↦ Complex.exp (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hFK_diff : Differentiable ℂ F_K := by fun_prop
  have hgT_diff : Differentiable ℂ gT :=
    differentiable_laplaceTrunc hB.le hf_meas hf_bdd hT_pos.le
  have hFK0 : F_K 0 = 1 := by simp [F_K]
  have hrect_g : rectIntegral (fun z ↦ g z * newmanKernel T R z) (-δ) R (-R) R = 2 * π * I * g 0 := by
    have h1 := rectIntegral_div_eq_two_pi_I_mul (F := fun z ↦ g z * F_K z)
      (a := -δ) (b := R) (c := -R) (d := R)
      (by linarith) hR (by linarith) hR ((hg_diff.mono hrect_sub).mul hFK_diff.differentiableOn)
    simpa [newmanKernel, F_K, hFK0, mul_div_assoc] using h1
  have hrect_gT : rectIntegral (fun z ↦ gT z * newmanKernel T R z) (-R) R (-R) R = 2 * π * I * gT 0 := by
    have h1 := rectIntegral_div_eq_two_pi_I_mul (F := fun z ↦ gT z * F_K z)
      (a := -R) (b := R) (c := -R) (d := R)
      (by linarith) hR (by linarith) hR (hgT_diff.mul hFK_diff).differentiableOn
    simpa [newmanKernel, F_K, hFK0, mul_div_assoc] using h1
  -- Split horizontal integrals at x = 0
  have hK_cont_horiz : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Continuous (fun x : ℝ ↦ newmanKernel T R ((x : ℂ) + (sgn * R : ℝ) * I)) := by
    intro sgn hsgn
    refine Continuous.div (by fun_prop) (by fun_prop) fun x h0 ↦ ?_
    have := congr_arg Complex.im h0
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, zero_im] at this
    rcases hsgn with rfl | rfl <;> linarith
  have hsplit_g : ∀ y ∈ ({-R, R} : Set ℝ),
      ∫ x : ℝ in (-δ)..R, g (x + y * I) * newmanKernel T R (x + y * I) =
        (∫ x : ℝ in (-δ)..0, g (x + y * I) * newmanKernel T R (x + y * I)) +
        (∫ x : ℝ in (0 : ℝ)..R, g (x + y * I) * newmanKernel T R (x + y * I)) := by
    intro y hy
    have hKcont : Continuous (fun x : ℝ ↦ newmanKernel T R (x + y * I)) := by
      rcases hy with rfl | rfl
      · simpa using hK_cont_horiz (-1) (Or.inr rfl)
      · simpa using hK_cont_horiz 1 (Or.inl rfl)
    have hyIcc : y ∈ Icc (-R) R := by rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ g (x + y * I) * newmanKernel T R (x + y * I)) volume (-δ) 0 := by
      refine ((hg_cont_rect.comp (by fun_prop) fun x hx ↦ ?_).mul hKcont.continuousOn).intervalIntegrable
      rw [uIcc_of_le (by linarith)] at hx
      exact ⟨by simpa using ⟨hx.1, hx.2.trans hR.le⟩, by simpa using hyIcc⟩
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ g (x + y * I) * newmanKernel T R (x + y * I)) volume 0 R := by
      refine ((hg_cont_rect.comp (by fun_prop) fun x hx ↦ ?_).mul hKcont.continuousOn).intervalIntegrable
      rw [uIcc_of_le hR.le] at hx
      exact ⟨by simpa using ⟨(by linarith : -δ ≤ 0).trans hx.1, hx.2⟩, by simpa using hyIcc⟩
    exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hsplit_gT : ∀ y ∈ ({-R, R} : Set ℝ),
      ∫ x : ℝ in (-R)..R, gT (x + y * I) * newmanKernel T R (x + y * I) =
        (∫ x : ℝ in (-R)..0, gT (x + y * I) * newmanKernel T R (x + y * I)) +
        (∫ x : ℝ in (0 : ℝ)..R, gT (x + y * I) * newmanKernel T R (x + y * I)) := by
    intro y hy
    have hKcont : Continuous (fun x : ℝ ↦ newmanKernel T R (x + y * I)) := by
      rcases hy with rfl | rfl
      · simpa using hK_cont_horiz (-1) (Or.inr rfl)
      · simpa using hK_cont_horiz 1 (Or.inl rfl)
    have hcont : Continuous (fun x : ℝ ↦ gT (x + y * I) * newmanKernel T R (x + y * I)) :=
      (hgT_diff.continuous.comp (by fun_prop)).mul hKcont
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)).symm
  have hsub_right_horiz : ∀ y ∈ ({-R, R} : Set ℝ),
      (∫ x : ℝ in (0 : ℝ)..R, g (x + y * I) * newmanKernel T R (x + y * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, gT (x + y * I) * newmanKernel T R (x + y * I)) =
      ∫ x : ℝ in (0 : ℝ)..R, (g (x + y * I) - gT (x + y * I)) * newmanKernel T R (x + y * I) := by
    intro y hy
    have hKcont : Continuous (fun x : ℝ ↦ newmanKernel T R (x + y * I)) := by
      rcases hy with rfl | rfl
      · simpa using hK_cont_horiz (-1) (Or.inr rfl)
      · simpa using hK_cont_horiz 1 (Or.inl rfl)
    have hyIcc : y ∈ Icc (-R) R := by rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ g (x + y * I) * newmanKernel T R (x + y * I)) volume 0 R := by
      refine ((hg_cont_rect.comp (by fun_prop) fun x hx ↦ ?_).mul hKcont.continuousOn).intervalIntegrable
      rw [uIcc_of_le hR.le] at hx
      exact ⟨by simpa using ⟨(by linarith : -δ ≤ 0).trans hx.1, hx.2⟩, by simpa using hyIcc⟩
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ gT (x + y * I) * newmanKernel T R (x + y * I)) volume 0 R :=
      ((hgT_diff.continuous.comp (by fun_prop)).mul hKcont).intervalIntegrable 0 R
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hsub_right_vert :
      (∫ y : ℝ in (-R)..R, g (R + y * I) * newmanKernel T R (R + y * I)) -
      (∫ y : ℝ in (-R)..R, gT (R + y * I) * newmanKernel T R (R + y * I)) =
      ∫ y : ℝ in (-R)..R, (g (R + y * I) - gT (R + y * I)) * newmanKernel T R (R + y * I) := by
    have hKcont : Continuous (fun y : ℝ ↦ newmanKernel T R (R + y * I)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun y h0 ↦ ?_
      have := congr_arg Complex.re h0; simp at this; linarith
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ g (R + y * I) * newmanKernel T R (R + y * I)) volume (-R) R := by
      refine ((hg_cont_rect.comp (by fun_prop) fun y hy ↦ ?_).mul hKcont.continuousOn).intervalIntegrable
      rw [uIcc_of_le (by linarith)] at hy
      exact ⟨by simpa using (by linarith : -δ ≤ R), by simpa using hy⟩
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ gT (R + y * I) * newmanKernel T R (R + y * I)) volume (-R) R :=
      ((hgT_diff.continuous.comp (by fun_prop)).mul hKcont).intervalIntegrable (-R) R
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun y _ ↦ by ring
  -- Combine into the 9-term identity
  have h9 : 2 * π * I * (g 0 - gT 0) =
      (∫ x : ℝ in (0 : ℝ)..R, (g (x + (-R : ℝ) * I) - gT (x + (-R : ℝ) * I)) * newmanKernel T R (x + (-R : ℝ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, (g (x + (R : ℝ) * I) - gT (x + (R : ℝ) * I)) * newmanKernel T R (x + (R : ℝ) * I)) +
      I * (∫ y : ℝ in (-R)..R, (g (R + y * I) - gT (R + y * I)) * newmanKernel T R (R + y * I)) +
      (∫ x : ℝ in (-δ)..0, g (x + (-R : ℝ) * I) * newmanKernel T R (x + (-R : ℝ) * I)) -
      (∫ x : ℝ in (-δ)..0, g (x + (R : ℝ) * I) * newmanKernel T R (x + (R : ℝ) * I)) -
      I * (∫ y : ℝ in (-R)..R, g ((-δ : ℝ) + y * I) * newmanKernel T R ((-δ : ℝ) + y * I)) -
      (∫ x : ℝ in (-R)..0, gT (x + (-R : ℝ) * I) * newmanKernel T R (x + (-R : ℝ) * I)) +
      (∫ x : ℝ in (-R)..0, gT (x + (R : ℝ) * I) * newmanKernel T R (x + (R : ℝ) * I)) +
      I * (∫ y : ℝ in (-R)..R, gT ((-R : ℝ) + y * I) * newmanKernel T R ((-R : ℝ) + y * I)) := by
    have hdiff : 2 * π * I * (g 0 - gT 0) =
        rectIntegral (fun z ↦ g z * newmanKernel T R z) (-δ) R (-R) R -
        rectIntegral (fun z ↦ gT z * newmanKernel T R z) (-R) R (-R) R := by
      rw [hrect_g, hrect_gT]; ring
    rw [hdiff]
    unfold rectIntegral
    dsimp only
    rw [hsplit_g (-R) (Or.inl rfl), hsplit_g R (Or.inr rfl),
        hsplit_gT (-R) (Or.inl rfl), hsplit_gT R (Or.inr rfl),
        ← hsub_right_horiz (-R) (Or.inl rfl), ← hsub_right_horiz R (Or.inr rfl),
        ← hsub_right_vert]
    ring
  -- Bound each of the 9 terms
  have hbound_right_horiz : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖∫ x : ℝ in (0 : ℝ)..R,
        (g (x + (sgn * R : ℝ) * I) - gT (x + (sgn * R : ℝ) * I)) *
          newmanKernel T R (x + (sgn * R : ℝ) * I)‖ ≤ 3 * B / R := by
    intro sgn hsgn
    have hle : ∀ x ∈ Ι (0 : ℝ) R,
        ‖(g (x + (sgn * R : ℝ) * I) - gT (x + (sgn * R : ℝ) * I)) *
          newmanKernel T R (x + (sgn * R : ℝ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro x hx
      rw [uIoc_of_le hR.le] at hx
      have hxpos : 0 < x := hx.1
      set z : ℂ := (x : ℂ) + (sgn * R : ℝ) * I
      have hz_re : z.re = x := by simp [z]
      have h1 : ‖g z - gT z‖ ≤ B * Real.exp (-T * x) / x := by
        have h := norm_sub_laplaceTrunc_le hB.le hf_meas hf_bdd h_lap hT_pos.le (z := z) (by rw [hz_re]; exact hxpos)
        rw [hz_re] at h
        exact h
      have h2 : ‖newmanKernel T R z‖ ≤ Real.exp (T * x) * (3 * x / R ^ 2) := by
        rw [newmanKernel, mul_div_assoc, norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * z).re = T * x := by simp [z]
        rw [hre]
        have hfac := norm_kernel_factor_horiz hR hsgn (by rw [abs_of_pos hxpos]; exact hx.2)
        rw [abs_of_pos hxpos] at hfac
        exact mul_le_mul_of_nonneg_left hfac (Real.exp_nonneg _)
      calc ‖(g z - gT z) * newmanKernel T R z‖
          = ‖g z - gT z‖ * ‖newmanKernel T R z‖ := norm_mul _ _
        _ ≤ (B * Real.exp (-T * x) / x) * (Real.exp (T * x) * (3 * x / R ^ 2)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 3 * B / R ^ 2 := by
            have hxne : x ≠ 0 := hxpos.ne'
            have hexp : Real.exp (-T * x) * Real.exp (T * x) = 1 := by
              rw [← Real.exp_add]; simp
            calc (B * Real.exp (-T * x) / x) * (Real.exp (T * x) * (3 * x / R ^ 2))
                = (3 * B / R ^ 2) * (Real.exp (-T * x) * Real.exp (T * x)) * (x / x) := by ring
              _ = 3 * B / R ^ 2 := by rw [hexp, div_self hxne]; ring
    calc ‖∫ x : ℝ in (0 : ℝ)..R,
          (g (x + (sgn * R : ℝ) * I) - gT (x + (sgn * R : ℝ) * I)) *
            newmanKernel T R (x + (sgn * R : ℝ) * I)‖
        ≤ (3 * B / R ^ 2) * |R - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = 3 * B / R := by rw [sub_zero, abs_of_pos hR]; field_simp
  have hbound_right_vert :
      ‖I * (∫ y : ℝ in (-R)..R, (g (R + y * I) - gT (R + y * I)) * newmanKernel T R (R + y * I))‖ ≤
        10 * B / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle : ∀ y ∈ Ι (-R) R,
        ‖(g (R + y * I) - gT (R + y * I)) * newmanKernel T R (R + y * I)‖ ≤ 5 * B / R ^ 2 := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      set z : ℂ := (R : ℂ) + (y : ℂ) * I
      have hz_re : z.re = R := by simp [z]
      have h1 : ‖g z - gT z‖ ≤ B * Real.exp (-T * R) / R := by
        have h := norm_sub_laplaceTrunc_le hB.le hf_meas hf_bdd h_lap hT_pos.le (z := z) (by rw [hz_re]; exact hR)
        rw [hz_re] at h
        exact h
      have hz_lo : R ≤ ‖z‖ := by
        simpa [hz_re, abs_of_pos hR] using Complex.abs_re_le_norm z
      have hz_hi : ‖z‖ ≤ 2 * R := by
        calc ‖z‖ ≤ ‖(R : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
          _ = R + |y| := by simp [abs_of_pos hR]
          _ ≤ 2 * R := by linarith [abs_le.mpr ⟨hy.1.le, hy.2⟩]
      have h2 : ‖newmanKernel T R z‖ ≤ Real.exp (T * R) * (5 / R) := by
        rw [newmanKernel, mul_div_assoc, norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * z).re = T * R := by simp [z]
        rw [hre]
        exact mul_le_mul_of_nonneg_left (norm_kernel_factor_general hR hR hz_lo hz_hi) (Real.exp_nonneg _)
      calc ‖(g z - gT z) * newmanKernel T R z‖
          = ‖g z - gT z‖ * ‖newmanKernel T R z‖ := norm_mul _ _
        _ ≤ (B * Real.exp (-T * R) / R) * (Real.exp (T * R) * (5 / R)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 5 * B / R ^ 2 := by
            have hexp : Real.exp (-T * R) * Real.exp (T * R) = 1 := by
              rw [← Real.exp_add]; simp
            calc (B * Real.exp (-T * R) / R) * (Real.exp (T * R) * (5 / R))
                = (5 * B / R ^ 2) * (Real.exp (-T * R) * Real.exp (T * R)) := by ring_nf
              _ = 5 * B / R ^ 2 := by rw [hexp, mul_one]
    calc ‖∫ y : ℝ in (-R)..R, (g (R + y * I) - gT (R + y * I)) * newmanKernel T R (R + y * I)‖
        ≤ (5 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = 10 * B / R := by
          rw [show R - (-R) = 2 * R by ring, abs_of_pos (by positivity)]
          field_simp; ring
  have hbound_left_gT_horiz : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖∫ x : ℝ in (-R)..0,
        gT (x + (sgn * R : ℝ) * I) * newmanKernel T R (x + (sgn * R : ℝ) * I)‖ ≤ 3 * B / R := by
    intro sgn hsgn
    have hle : ∀ x ∈ Ι (-R) 0,
        ‖gT (x + (sgn * R : ℝ) * I) * newmanKernel T R (x + (sgn * R : ℝ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      set z : ℂ := (x : ℂ) + (sgn * R : ℝ) * I
      rcases eq_or_lt_of_le hx.2 with rfl | hxneg
      · have hz0 : 1 + z ^ 2 / (R : ℂ) ^ 2 = 0 := by
          have hsgn2 : (sgn : ℂ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          simp only [z, ofReal_zero, zero_add, ofReal_mul]
          rw [mul_pow, mul_pow, hsgn2, Complex.I_sq]
          field_simp; ring
        simp [newmanKernel, hz0]; positivity
      · have hxpos : 0 < -x := by linarith
        have hz_re : z.re = x := by simp [z]
        have h1 : ‖gT z‖ ≤ B * Real.exp (-T * x) / (-x) := by
          have h := norm_laplaceTrunc_le_of_re_neg hB.le hf_meas hf_bdd hT_pos.le (z := z) (by rw [hz_re]; exact hxneg)
          rw [hz_re] at h
          exact h
        have h2 : ‖newmanKernel T R z‖ ≤ Real.exp (T * x) * (3 * (-x) / R ^ 2) := by
          rw [newmanKernel, mul_div_assoc, norm_mul, Complex.norm_exp]
          have hre : ((T : ℂ) * z).re = T * x := by simp [z]
          rw [hre]
          have hfac := norm_kernel_factor_horiz hR hsgn (by rw [abs_of_neg hxneg]; linarith [hx.1])
          rw [abs_of_neg hxneg] at hfac
          exact mul_le_mul_of_nonneg_left hfac (Real.exp_nonneg _)
        calc ‖gT z * newmanKernel T R z‖
            = ‖gT z‖ * ‖newmanKernel T R z‖ := norm_mul _ _
          _ ≤ (B * Real.exp (-T * x) / (-x)) * (Real.exp (T * x) * (3 * (-x) / R ^ 2)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 3 * B / R ^ 2 := by
              have hxne : -x ≠ 0 := hxpos.ne'
              have hexp : Real.exp (-T * x) * Real.exp (T * x) = 1 := by
                rw [← Real.exp_add]; simp
              calc (B * Real.exp (-T * x) / (-x)) * (Real.exp (T * x) * (3 * (-x) / R ^ 2))
                  = (3 * B / R ^ 2) * (Real.exp (-T * x) * Real.exp (T * x)) * ((-x) / (-x)) := by ring
                _ = 3 * B / R ^ 2 := by rw [hexp, div_self hxne]; ring
    calc ‖∫ x : ℝ in (-R)..0,
          gT (x + (sgn * R : ℝ) * I) * newmanKernel T R (x + (sgn * R : ℝ) * I)‖
        ≤ (3 * B / R ^ 2) * |0 - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = 3 * B / R := by rw [zero_sub, neg_neg, abs_of_pos hR]; field_simp
  have hbound_left_gT_vert :
      ‖I * (∫ y : ℝ in (-R)..R, gT ((-R : ℝ) + y * I) * newmanKernel T R ((-R : ℝ) + y * I))‖ ≤
        10 * B / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle : ∀ y ∈ Ι (-R) R,
        ‖gT ((-R : ℝ) + y * I) * newmanKernel T R ((-R : ℝ) + y * I)‖ ≤ 5 * B / R ^ 2 := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      set z : ℂ := (-R : ℝ) + (y : ℂ) * I
      have hz_re : z.re = -R := by simp [z]
      have h1 : ‖gT z‖ ≤ B * Real.exp (T * R) / R := by
        have h := norm_laplaceTrunc_le_of_re_neg hB.le hf_meas hf_bdd hT_pos.le (z := z) (by simp [hz_re, hR])
        simpa [gT, hz_re] using h
      have hz_lo : R ≤ ‖z‖ := by
        simpa [hz_re, abs_of_pos hR] using Complex.abs_re_le_norm z
      have hz_hi : ‖z‖ ≤ 2 * R := by
        calc ‖z‖ ≤ ‖((-R : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
          _ = R + |y| := by simp [abs_of_pos hR]
          _ ≤ 2 * R := by linarith [abs_le.mpr ⟨hy.1.le, hy.2⟩]
      have h2 : ‖newmanKernel T R z‖ ≤ Real.exp (-T * R) * (5 / R) := by
        rw [newmanKernel, mul_div_assoc, norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * z).re = -T * R := by simp [z]
        rw [hre]
        exact mul_le_mul_of_nonneg_left (norm_kernel_factor_general hR hR hz_lo hz_hi) (Real.exp_nonneg _)
      calc ‖gT z * newmanKernel T R z‖
          = ‖gT z‖ * ‖newmanKernel T R z‖ := norm_mul _ _
        _ ≤ (B * Real.exp (T * R) / R) * (Real.exp (-T * R) * (5 / R)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 5 * B / R ^ 2 := by
            have hexp : Real.exp (T * R) * Real.exp (-T * R) = 1 := by
              rw [← Real.exp_add]; simp
            calc (B * Real.exp (T * R) / R) * (Real.exp (-T * R) * (5 / R))
                = (5 * B / R ^ 2) * (Real.exp (T * R) * Real.exp (-T * R)) := by ring_nf
              _ = 5 * B / R ^ 2 := by rw [hexp, mul_one]
    calc ‖∫ y : ℝ in (-R)..R, gT ((-R : ℝ) + y * I) * newmanKernel T R ((-R : ℝ) + y * I)‖
        ≤ (5 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = 10 * B / R := by
          rw [show R - (-R) = 2 * R by ring, abs_of_pos (by positivity)]
          field_simp; ring
  have hbound_left_g_horiz : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖∫ x : ℝ in (-δ)..0,
        g (x + (sgn * R : ℝ) * I) * newmanKernel T R (x + (sgn * R : ℝ) * I)‖ ≤
        (5 * M / R) / T := by
    intro sgn hsgn
    have hyIcc : sgn * R ∈ Icc (-R) R := by rcases hsgn with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hcont : ContinuousOn (fun x : ℝ ↦
        g (x + (sgn * R : ℝ) * I) * newmanKernel T R (x + (sgn * R : ℝ) * I)) (Icc (-δ) 0) := by
      refine (hg_cont_left.comp (by fun_prop) fun x hx ↦ ⟨by simpa using hx, by simpa using hyIcc⟩).mul ?_
      exact (hK_cont_horiz sgn hsgn).continuousOn
    calc ‖∫ x : ℝ in (-δ)..0,
          g (x + (sgn * R : ℝ) * I) * newmanKernel T R (x + (sgn * R : ℝ) * I)‖
        ≤ ∫ x : ℝ in (-δ)..0,
          ‖g (x + (sgn * R : ℝ) * I) * newmanKernel T R (x + (sgn * R : ℝ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ x : ℝ in (-δ)..0, (5 * M / R) * Real.exp (T * x) := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun x hx ↦ ?_
          · exact (hcont.norm.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
          · exact (continuous_const.mul (by fun_prop)).intervalIntegrable (-δ) 0
          · set z : ℂ := (x : ℂ) + (sgn * R : ℝ) * I
            have hgz : ‖g z‖ ≤ M := hg_bdd_left z ⟨by simpa [z] using hx, by simpa [z] using hyIcc⟩
            have hz_lo : R ≤ ‖z‖ := by
              have him : |z.im| = R := by
                simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
                  add_zero, zero_add]
                rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
              exact him ▸ Complex.abs_im_le_norm z
            have hz_hi : ‖z‖ ≤ 2 * R := by
              calc ‖z‖ ≤ ‖(x : ℂ)‖ + ‖((sgn * R : ℝ) : ℂ) * I‖ := norm_add_le _ _
                _ = |x| + R := by
                    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                      Complex.norm_real, Real.norm_eq_abs]
                    rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
                _ ≤ 2 * R := by
                    have : |x| ≤ δ := abs_le.mpr ⟨hx.1, hx.2.trans hδ_pos.le⟩
                    linarith
            have hK : ‖newmanKernel T R z‖ ≤ Real.exp (T * x) * (5 / R) := by
              rw [newmanKernel, mul_div_assoc, norm_mul, Complex.norm_exp]
              have hre : ((T : ℂ) * z).re = T * x := by simp [z]
              rw [hre]
              exact mul_le_mul_of_nonneg_left (norm_kernel_factor_general hR hR hz_lo hz_hi) (Real.exp_nonneg _)
            calc ‖g z * newmanKernel T R z‖
                = ‖g z‖ * ‖newmanKernel T R z‖ := norm_mul _ _
              _ ≤ M * (Real.exp (T * x) * (5 / R)) := mul_le_mul hgz hK (norm_nonneg _) hM_pos.le
              _ = (5 * M / R) * Real.exp (T * x) := by ring
      _ = (5 * M / R) * ∫ x : ℝ in (-δ)..0, Real.exp (T * x) := intervalIntegral.integral_const_mul _ _
      _ = (5 * M / R) * ((1 - Real.exp (T * (-δ))) / T) := by
          rw [integral_real_exp_mul_left hT_pos.ne']
          simp
      _ ≤ (5 * M / R) * (1 / T) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (T * (-δ))]) hT_pos.le
      _ = (5 * M / R) / T := by ring
  have hbound_left_g_vert :
      ‖I * (∫ y : ℝ in (-R)..R, g ((-δ : ℝ) + y * I) * newmanKernel T R ((-δ : ℝ) + y * I))‖ ≤
        (10 * R * M / δ) * Real.exp (-T * δ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hle : ∀ y ∈ Ι (-R) R,
        ‖g ((-δ : ℝ) + y * I) * newmanKernel T R ((-δ : ℝ) + y * I)‖ ≤
          (5 * M / δ) * Real.exp (-T * δ) := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      set z : ℂ := (-δ : ℝ) + (y : ℂ) * I
      have hz_re : z.re = -δ := by simp [z]
      have hgz : ‖g z‖ ≤ M := hg_bdd_left z
        ⟨by simpa [hz_re] using hδ_pos.le,
         by simpa [z] using ⟨hy.1.le, hy.2⟩⟩
      have hz_lo : δ ≤ ‖z‖ := by
        simpa [hz_re, abs_of_pos hδ_pos] using Complex.abs_re_le_norm z
      have hz_hi : ‖z‖ ≤ 2 * R := by
        calc ‖z‖ ≤ ‖((-δ : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
          _ = δ + |y| := by simp [abs_of_pos hδ_pos]
          _ ≤ 2 * R := by linarith [abs_le.mpr ⟨hy.1.le, hy.2⟩]
      have hK : ‖newmanKernel T R z‖ ≤ Real.exp (-T * δ) * (5 / δ) := by
        rw [newmanKernel, mul_div_assoc, norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * z).re = -T * δ := by simp [z]
        rw [hre]
        exact mul_le_mul_of_nonneg_left (norm_kernel_factor_general hR hδ_pos hz_lo hz_hi) (Real.exp_nonneg _)
      calc ‖g z * newmanKernel T R z‖
          = ‖g z‖ * ‖newmanKernel T R z‖ := norm_mul _ _
        _ ≤ M * (Real.exp (-T * δ) * (5 / δ)) := mul_le_mul hgz hK (norm_nonneg _) hM_pos.le
        _ = (5 * M / δ) * Real.exp (-T * δ) := by ring
    calc ‖∫ y : ℝ in (-R)..R, g ((-δ : ℝ) + y * I) * newmanKernel T R ((-δ : ℝ) + y * I)‖
        ≤ ((5 * M / δ) * Real.exp (-T * δ)) * |R - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = (10 * R * M / δ) * Real.exp (-T * δ) := by
          rw [show R - (-R) = 2 * R by ring, abs_of_pos (by positivity)]
          ring
  -- Put all 9 bounds together
  have htotal : 2 * π * ‖g 0 - gT 0‖ ≤
      32 * B / R + ((10 * M / R) / T + (10 * R * M / δ) * Real.exp (-T * δ)) := by
    have hnorm_lhs : ‖2 * π * I * (g 0 - gT 0)‖ = 2 * π * ‖g 0 - gT 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [← hnorm_lhs, h9]
    have h1 := hbound_right_horiz (-1) (Or.inr rfl)
    have h2 := hbound_right_horiz 1 (Or.inl rfl)
    have h4 := hbound_left_g_horiz (-1) (Or.inr rfl)
    have h5 := hbound_left_g_horiz 1 (Or.inl rfl)
    have h7 := hbound_left_gT_horiz (-1) (Or.inr rfl)
    have h8 := hbound_left_gT_horiz 1 (Or.inl rfl)
    simp only [neg_one_mul, one_mul] at h1 h2 h4 h5 h7 h8
    set A1 := ∫ x : ℝ in (0 : ℝ)..R, (g (x + (-R : ℝ) * I) - gT (x + (-R : ℝ) * I)) * newmanKernel T R (x + (-R : ℝ) * I)
    set A2 := ∫ x : ℝ in (0 : ℝ)..R, (g (x + (R : ℝ) * I) - gT (x + (R : ℝ) * I)) * newmanKernel T R (x + (R : ℝ) * I)
    set A3 := I * (∫ y : ℝ in (-R)..R, (g (R + y * I) - gT (R + y * I)) * newmanKernel T R (R + y * I))
    set A4 := ∫ x : ℝ in (-δ)..0, g (x + (-R : ℝ) * I) * newmanKernel T R (x + (-R : ℝ) * I)
    set A5 := ∫ x : ℝ in (-δ)..0, g (x + (R : ℝ) * I) * newmanKernel T R (x + (R : ℝ) * I)
    set A6 := I * (∫ y : ℝ in (-R)..R, g ((-δ : ℝ) + y * I) * newmanKernel T R ((-δ : ℝ) + y * I))
    set A7 := ∫ x : ℝ in (-R)..0, gT (x + (-R : ℝ) * I) * newmanKernel T R (x + (-R : ℝ) * I)
    set A8 := ∫ x : ℝ in (-R)..0, gT (x + (R : ℝ) * I) * newmanKernel T R (x + (R : ℝ) * I)
    set A9 := I * (∫ y : ℝ in (-R)..R, gT ((-R : ℝ) + y * I) * newmanKernel T R ((-R : ℝ) + y * I))
    have htri : ‖A1 - A2 + A3 + A4 - A5 - A6 - A7 + A8 + A9‖ ≤
        ‖A1‖ + ‖A2‖ + ‖A3‖ + ‖A4‖ + ‖A5‖ + ‖A6‖ + ‖A7‖ + ‖A8‖ + ‖A9‖ := by
      calc ‖A1 - A2 + A3 + A4 - A5 - A6 - A7 + A8 + A9‖
          ≤ ‖A1 - A2 + A3 + A4 - A5 - A6 - A7 + A8‖ + ‖A9‖ := norm_add_le _ _
        _ ≤ ‖A1 - A2 + A3 + A4 - A5 - A6 - A7‖ + ‖A8‖ + ‖A9‖ := by linarith [norm_add_le (A1 - A2 + A3 + A4 - A5 - A6 - A7) A8]
        _ ≤ ‖A1 - A2 + A3 + A4 - A5 - A6‖ + ‖A7‖ + ‖A8‖ + ‖A9‖ := by linarith [norm_sub_le (A1 - A2 + A3 + A4 - A5 - A6) A7]
        _ ≤ ‖A1 - A2 + A3 + A4 - A5‖ + ‖A6‖ + ‖A7‖ + ‖A8‖ + ‖A9‖ := by linarith [norm_sub_le (A1 - A2 + A3 + A4 - A5) A6]
        _ ≤ ‖A1 - A2 + A3 + A4‖ + ‖A5‖ + ‖A6‖ + ‖A7‖ + ‖A8‖ + ‖A9‖ := by linarith [norm_sub_le (A1 - A2 + A3 + A4) A5]
        _ ≤ ‖A1 - A2 + A3‖ + ‖A4‖ + ‖A5‖ + ‖A6‖ + ‖A7‖ + ‖A8‖ + ‖A9‖ := by linarith [norm_add_le (A1 - A2 + A3) A4]
        _ ≤ ‖A1 - A2‖ + ‖A3‖ + ‖A4‖ + ‖A5‖ + ‖A6‖ + ‖A7‖ + ‖A8‖ + ‖A9‖ := by linarith [norm_add_le (A1 - A2) A3]
        _ ≤ ‖A1‖ + ‖A2‖ + ‖A3‖ + ‖A4‖ + ‖A5‖ + ‖A6‖ + ‖A7‖ + ‖A8‖ + ‖A9‖ := by linarith [norm_sub_le A1 A2]
    have hsum_eq : 3 * B / R + 3 * B / R + 10 * B / R + (5 * M / R) / T + (5 * M / R) / T +
        (10 * R * M / δ) * Real.exp (-T * δ) + 3 * B / R + 3 * B / R + 10 * B / R =
        32 * B / R + ((10 * M / R) / T + (10 * R * M / δ) * Real.exp (-T * δ)) := by ring
    linarith [htri, h1, h2, hbound_right_vert, h4, h5, hbound_left_g_vert, h7, h8, hbound_left_gT_vert, hsum_eq]
  have hpart1 : 32 * B / R < π * ε := by
    rw [div_lt_iff₀ hR]
    have hRgt : 64 * B / (π * ε) < R := by linarith
    have hmul := mul_lt_mul_of_pos_left hRgt (by positivity : 0 < π * ε)
    have : π * ε * (64 * B / (π * ε)) = 64 * B := by field_simp
    linarith
  have hpart2 : (10 * M / R) / T + (10 * R * M / δ) * Real.exp (-T * δ) < π * ε := by
    have h := hT₁ T hT_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have h2pi : 0 < 2 * π := by positivity
  nlinarith

/- ## Section 3: Analytic Continuation of `g` and Laplace Transform of `ψ(e^t) e^{-t} - 1` -/

/-- `psiAux t = ψ(e^t) e^{-t} - 1`. -/
noncomputable def psiAux (t : ℝ) : ℝ :=
  Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1

/-- `-ζ₁'(s) / ζ₁(s)` where `ζ₁(s) = (s - 1) ζ(s)` is the regularized Riemann zeta function. -/
noncomputable def zetaLogDerivReg (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s /
    DirichletCharacter.LFunctionTrivChar₁ 1 s

/-- The analytic continuation of the Laplace transform of `psiAux`. -/
noncomputable def newmanG (z : ℂ) : ℂ :=
  (zetaLogDerivReg (z + 1) - 1) / (z + 1)

private lemma psiAux_measurable : Measurable (fun t : ℝ ↦ (psiAux t : ℂ)) := by
  have h1 : Measurable (fun t : ℝ ↦ Chebyshev.psi (Real.exp t)) :=
    Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable
  exact Complex.continuous_ofReal.measurable.comp
    ((h1.mul (Real.continuous_exp.comp continuous_neg).measurable).sub measurable_const)

private lemma psiAux_bounded : ∀ t ≥ (0 : ℝ), ‖(psiAux t : ℂ)‖ ≤ Real.log 4 + 4 := by
  intro t _
  rw [Complex.norm_real, Real.norm_eq_abs, psiAux]
  have h0 : 0 ≤ Chebyshev.psi (Real.exp t) * Real.exp (-t) :=
    mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_nonneg _)
  have hle : Chebyshev.psi (Real.exp t) * Real.exp (-t) ≤ Real.log 4 + 4 := by
    calc Chebyshev.psi (Real.exp t) * Real.exp (-t)
        ≤ ((Real.log 4 + 4) * Real.exp t) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t))
            (Real.exp_nonneg _)
      _ = (Real.log 4 + 4) * (Real.exp t * Real.exp (-t)) := by ring
      _ = Real.log 4 + 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private lemma LFunctionTrivChar₁_one_ne_zero {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hne
  · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re hs)

private lemma newmanG_differentiableOn :
    ∃ U : Set ℂ, IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧ DifferentiableOn ℂ newmanG U := by
  let ζ₁ : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
  let U : Set ℂ := {z : ℂ | z + 1 ≠ 0 ∧ ζ₁ (z + 1) ≠ 0}
  have hζ₁_diff : Differentiable ℂ ζ₁ := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage (continuous_id.add continuous_const)).inter
      (isOpen_ne.preimage (hζ₁_diff.continuous.comp (continuous_id.add continuous_const)))
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    have hz' : 0 ≤ z.re := hz
    have hre : 1 ≤ (z + 1).re := by simpa using hz'
    refine ⟨?_, LFunctionTrivChar₁_one_ne_zero hre⟩
    intro h0
    have := congr_arg Complex.re h0
    simp at this
    linarith
  have hdiff : DifferentiableOn ℂ newmanG U := by
    intro z hz
    have hderiv_diff : Differentiable ℂ (deriv ζ₁) :=
      differentiableOn_univ.mp (hζ₁_diff.differentiableOn.deriv isOpen_univ)
    have hA : DifferentiableAt ℂ zetaLogDerivReg (z + 1) := by
      unfold zetaLogDerivReg
      exact ((hderiv_diff (z + 1)).neg).div (hζ₁_diff (z + 1)) hz.2
    have hG : DifferentiableAt ℂ newmanG z := by
      unfold newmanG
      refine ((hA.comp z ((differentiableAt_id).add_const 1)).sub_const 1).div
        ((differentiableAt_id).add_const 1) hz.1
    exact hG.differentiableWithinAt
  exact ⟨U, hU_open, hU_sub, hdiff⟩

private lemma LSeries_vonMangoldt_eq_zetaLogDerivReg_add {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      zetaLogDerivReg s + 1 / (s - 1) := by
  have hsne : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hsne
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  unfold zetaLogDerivReg
  rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hsne,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hsne,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  field_simp
  ring

/-- For `Re z > 0`, the Laplace transform of `psiAux` equals `newmanG z`. -/
private lemma laplace_psiAux_eq_newmanG {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (psiAux t : ℂ) * Complex.exp (-z * t) = newmanG z := by
  set s : ℂ := z + 1
  have hs : 1 < s.re := by simpa [s] using hz
  have hsne : s ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this; linarith
  have hzne : z ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this; linarith
  -- Step 1: Abel summation for LSeries Λ s
  let c : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)
  let f_ab : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s)
  have hc0 : c 0 = 0 := by simp [c]
  have hf_hasDeriv : ∀ t ∈ Ici (1 : ℝ),
      HasDerivAt f_ab (-s * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
    have hslit : (t : ℂ) ∈ slitPlane := Or.inl (by simpa using htpos)
    have hC : HasDerivAt (fun w : ℂ ↦ w ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).cpow_const hslit (c := -s)
    exact hC.comp_ofReal
  have hf_diff : ∀ t ∈ Ici (1 : ℝ), DifferentiableAt ℝ f_ab t := fun t ht ↦
    (hf_hasDeriv t ht).differentiableAt
  have hf_deriv_eq : ∀ t ∈ Ici (1 : ℝ), deriv f_ab t = -s * (t : ℂ) ^ (-s - 1) := fun t ht ↦
    (hf_hasDeriv t ht).deriv
  have hf_int : LocallyIntegrableOn (deriv f_ab) (Ici 1) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ -s * (t : ℂ) ^ (-s - 1)) (Ici 1) := by
      refine continuousOn_const.mul (ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t ht ↦ ?_)
      exact Or.inl (by simpa using lt_of_lt_of_le zero_lt_one ht)
    exact (hcont.congr fun t ht ↦ hf_deriv_eq t ht).locallyIntegrableOn measurableSet_Ici
  have hsum_psi : ∀ x : ℝ, ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k = (Chebyshev.psi x : ℂ) := by
    intro x
    rw [Chebyshev.psi_eq_sum_Icc, Complex.ofReal_sum]
  have hlim_bdry : Tendsto (fun n : ℕ ↦ f_ab n * ∑ k ∈ Finset.Icc 0 n, c k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ n : ℕ, 1 ≤ n →
        ‖f_ab n * ∑ k ∈ Finset.Icc 0 n, c k‖ ≤ (Real.log 4 + 4) * (n : ℝ) ^ (1 - s.re) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
      have hsum_eq : ∑ k ∈ Finset.Icc 0 n, c k = (Chebyshev.psi n : ℂ) := by
        simpa [Nat.floor_natCast] using hsum_psi (n : ℝ)
      rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Chebyshev.psi_nonneg _)]
      have hpow : ‖f_ab n‖ = (n : ℝ) ^ (-s.re) := by
        simp only [f_ab, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
      rw [hpow]
      calc (n : ℝ) ^ (-s.re) * Chebyshev.psi n
          ≤ (n : ℝ) ^ (-s.re) * ((Real.log 4 + 4) * n) :=
            mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hn_pos.le) (by positivity)
        _ = (Real.log 4 + 4) * ((n : ℝ) ^ (-s.re) * (n : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (Real.log 4 + 4) * (n : ℝ) ^ (1 - s.re) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ (Real.log 4 + 4) * (n : ℝ) ^ (1 - s.re)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simpa using hle n hn
    · have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 - s.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).congr fun x ↦ by
          congr 1; ring
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (Real.log 4 + 4)
  have hg_dom : (fun t : ℝ ↦ deriv f_ab t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =O[atTop]
      (fun t : ℝ ↦ t ^ (-s.re)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖s‖ * (Real.log 4 + 4), eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
    rw [hf_deriv_eq t ht, hsum_psi t, norm_mul, norm_mul, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Chebyshev.psi_nonneg t), Real.norm_of_nonneg (by positivity)]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc ‖s‖ * t ^ (-s.re - 1) * Chebyshev.psi t
        ≤ ‖s‖ * t ^ (-s.re - 1) * ((Real.log 4 + 4) * t) :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self ht_pos.le) (by positivity)
      _ = ‖s‖ * (Real.log 4 + 4) * (t ^ (-s.re - 1) * t ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = ‖s‖ * (Real.log 4 + 4) * t ^ (-s.re) := by
          rw [← Real.rpow_add ht_pos]; ring_nf
  have hg_int : IntegrableAtFilter (fun t : ℝ ↦ t ^ (-s.re)) atTop :=
    ⟨Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one⟩
  have habel := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ c hc0 hf_diff hf_int hlim_bdry hg_dom hg_int
  have hL_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 0 n, f_ab k * c k) atTop
      (𝓝 (LSeries c s)) := by
    have hsum : HasSum (LSeries.term c s) (LSeries c s) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum
    have h1 := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.range_succ_eq_Icc_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [LSeries.term, c]
    · simp only [LSeries.term_of_ne_zero hk, f_ab, c, Complex.ofReal_natCast, Complex.cpow_neg,
        div_eq_inv_mul]
  have hL_eq_int : LSeries c s =
      s * ∫ t in Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    have huniq := tendsto_nhds_unique hL_lim habel
    rw [zero_sub] at huniq
    have hcongr : ∫ t in Ioi (1 : ℝ), deriv f_ab t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        -s * ∫ t in Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hf_deriv_eq t (le_of_lt (show (1 : ℝ) < t from ht)), hsum_psi t]
      ring
    rw [hcongr] at huniq
    simpa using huniq
  -- Step 2: Change variables x = exp t on Ioi 0
  have hcomp : ∫ t in Ioi (0 : ℝ), ((Chebyshev.psi (Real.exp t) * Real.exp (-t) : ℝ) : ℂ) * Complex.exp (-z * t) =
      ∫ x in Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1) := by
    have h := MeasureTheory.integral_comp_exp_Ioi
      (fun x : ℝ ↦ (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1)) 0
    rw [Real.exp_zero] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Complex.real_smul]
    have hcpow : ((Real.exp t : ℝ) : ℂ) ^ (-s - 1) = Complex.exp (t * (-s - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')]
      rw [← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
    rw [hcpow, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg]
    have hexp_mul : Complex.exp (t : ℂ) * Complex.exp (t * (-s - 1)) =
        Complex.exp (-(t : ℂ)) * Complex.exp (-z * t) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [s]
      ring
    calc (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(t : ℂ)) * Complex.exp (-z * t)
        = (Chebyshev.psi (Real.exp t) : ℂ) * (Complex.exp (-(t : ℂ)) * Complex.exp (-z * t)) := by ring
      _ = (Chebyshev.psi (Real.exp t) : ℂ) * (Complex.exp (t : ℂ) * Complex.exp (t * (-s - 1))) := by rw [← hexp_mul]
      _ = Complex.exp (t : ℂ) * ((Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (t * (-s - 1))) := by ring
  -- Step 3: Subtract ∫_0^∞ e^{-zt} dt = 1/z
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  have hint_psi : IntegrableOn
      (fun t : ℝ ↦ ((Chebyshev.psi (Real.exp t) * Real.exp (-t) : ℝ) : ℂ) * Complex.exp (-z * t)) (Ioi 0) := by
    have hmeas : Measurable (fun t : ℝ ↦ ((Chebyshev.psi (Real.exp t) * Real.exp (-t) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).mul
          (Real.continuous_exp.comp continuous_neg).measurable)
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul (Real.log 4 + 4))
      (hmeas.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    have h0 : 0 ≤ Chebyshev.psi (Real.exp t) * Real.exp (-t) :=
      mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_nonneg _)
    have hle : Chebyshev.psi (Real.exp t) * Real.exp (-t) ≤ Real.log 4 + 4 := by
      calc Chebyshev.psi (Real.exp t) * Real.exp (-t)
          ≤ ((Real.log 4 + 4) * Real.exp t) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t))
              (Real.exp_nonneg _)
        _ = (Real.log 4 + 4) * (Real.exp t * Real.exp (-t)) := by ring
        _ = Real.log 4 + 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
  have hexp_val : ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) = 1 / z := by
    rw [integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0]
    simp
  have hsub : ∫ t in Ioi (0 : ℝ), (psiAux t : ℂ) * Complex.exp (-z * t) =
      (∫ t in Ioi (0 : ℝ), ((Chebyshev.psi (Real.exp t) * Real.exp (-t) : ℝ) : ℂ) * Complex.exp (-z * t)) -
      (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t)) := by
    rw [← integral_sub hint_psi hint_exp]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [psiAux, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hsub, hcomp, hexp_val]
  have hdiv : ∫ x in Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1) = LSeries c s / s := by
    rw [hL_eq_int, mul_div_cancel_left₀ _ hsne]
  rw [hdiv, LSeries_vonMangoldt_eq_zetaLogDerivReg_add hs]
  unfold newmanG
  have hsub1 : s - 1 = z := by simp [s]
  rw [hsub1]
  have hs_eq : s = z + 1 := rfl
  rw [hs_eq] at hsne ⊢
  field_simp
  ring

/-- The improper integral `∫_0^∞ (ψ(e^t) e^{-t} - 1) dt` converges. -/
private lemma exists_tendsto_integral_psiAux :
    ∃ L : ℝ, Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, psiAux t) atTop (𝓝 L) := by
  obtain ⟨U, hU_open, hU_sub, hg_diff⟩ := newmanG_differentiableOn
  have hC : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (psiAux t : ℂ)) atTop (𝓝 (newmanG 0)) :=
    newman_analytic_theorem (B := Real.log 4 + 4) (by positivity)
      psiAux_measurable psiAux_bounded hU_open hU_sub hg_diff (fun z hz ↦ laplace_psiAux_eq_newmanG hz)
  refine ⟨(newmanG 0).re, ?_⟩
  have hre := (Complex.continuous_re.tendsto (newmanG 0)).comp hC
  refine hre.congr fun T ↦ ?_
  simp only [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]

/- ## Section 4: Elementary Tauberian Deduction (`ψ(x) / x → 1`) -/

private lemma intervalIntegrable_psiAux (a b : ℝ) : IntervalIntegrable psiAux volume a b := by
  have hmono : Monotone (fun t : ℝ ↦ Chebyshev.psi (Real.exp t)) :=
    Chebyshev.psi_mono.comp Real.exp_monotone
  have hbdd : ∀ t ∈ uIcc a b, ‖psiAux t‖ ≤ Chebyshev.psi (Real.exp (max a b)) * Real.exp (-(min a b)) + 1 := by
    intro t ht
    rw [Real.norm_eq_abs, psiAux]
    have h0 : 0 ≤ Chebyshev.psi (Real.exp t) * Real.exp (-t) :=
      mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_nonneg _)
    have hle : Chebyshev.psi (Real.exp t) * Real.exp (-t) ≤
        Chebyshev.psi (Real.exp (max a b)) * Real.exp (-(min a b)) :=
      mul_le_mul (hmono ht.2) (Real.exp_le_exp.mpr (neg_le_neg ht.1)) (Real.exp_nonneg _)
        (Chebyshev.psi_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  have hmeas : AEStronglyMeasurable psiAux (volume.restrict (Ι a b)) :=
    ((hmono.measurable.mul (Real.continuous_exp.comp continuous_neg).measurable).sub
      measurable_const).aestronglyMeasurable
  rw [intervalIntegrable_iff]
  refine Integrable.mono'
    (integrableOn_const (C := Chebyshev.psi (Real.exp (max a b)) * Real.exp (-(min a b)) + 1)
      (hs := measure_Ioc_lt_top.ne)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  exact hbdd t (uIoc_subset_uIcc ht)

/-- From convergence of `∫_0^T (ψ(e^t) e^{-t} - 1) dt`, deduce `ψ(e^t) e^{-t} → 1`. -/
private lemma tendsto_psi_exp_mul_exp_neg :
    Tendsto (fun t : ℝ ↦ Chebyshev.psi (Real.exp t) * Real.exp (-t)) atTop (𝓝 1) := by
  obtain ⟨L, hL⟩ := exists_tendsto_integral_psiAux
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  set c₁ : ℝ := δ - Real.log (1 + δ)
  set c₂ : ℝ := -Real.log (1 - δ) - δ
  have hc₁_pos : 0 < c₁ := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + δ) (by linarith)
    linarith
  have hc₂_pos : 0 < c₂ := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - δ) (by linarith)
    linarith
  set c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := lt_min hc₁_pos hc₂_pos
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hL) (c / 2) (half_pos hc_pos)
  have hsmall : ∀ a b : ℝ, T₀ ≤ a → T₀ ≤ b → |∫ t in a..b, psiAux t| < c := by
    intro a b ha hb
    have hdiff : ∫ t in a..b, psiAux t = (∫ t in (0 : ℝ)..b, psiAux t) - (∫ t in (0 : ℝ)..a, psiAux t) := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_psiAux 0 a) (intervalIntegrable_psiAux a b)
      linarith
    rw [hdiff]
    have h1 := hT₀ b hb
    have h2 := hT₀ a ha
    rw [Real.dist_eq] at h1 h2
    calc |(∫ t in (0 : ℝ)..b, psiAux t) - (∫ t in (0 : ℝ)..a, psiAux t)|
        = |((∫ t in (0 : ℝ)..b, psiAux t) - L) - ((∫ t in (0 : ℝ)..a, psiAux t) - L)| := by ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..b, psiAux t) - L| + |(∫ t in (0 : ℝ)..a, psiAux t) - L| := abs_sub _ _
      _ < c / 2 + c / 2 := add_lt_add h1 h2
      _ = c := add_halves c
  set a₂ : ℝ := -Real.log (1 - δ)
  have ha₂_pos : 0 < a₂ := by
    have : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  refine ⟨max T₀ 0 + a₂, fun t ht ↦ ?_⟩
  rw [Real.dist_eq]
  have ht_ge : T₀ ≤ t := by linarith [le_max_left T₀ 0]
  have hta₂_ge : T₀ ≤ t - a₂ := by linarith [le_max_left T₀ 0]
  -- Upper bound: ψ(e^t) e^{-t} < 1 + δ
  have hupper : Chebyshev.psi (Real.exp t) * Real.exp (-t) < 1 + δ := by
    by_contra! hge
    set a₁ : ℝ := Real.log (1 + δ)
    have ha₁_pos : 0 < a₁ := Real.log_pos (by linarith)
    have hcont₁ : Continuous (fun u : ℝ ↦ (1 + δ) * Real.exp (t - u) - 1) := by fun_prop
    have hge_int : c₁ ≤ ∫ u in t..(t + a₁), psiAux u := by
      have hmono_int : ∫ u in t..(t + a₁), ((1 + δ) * Real.exp (t - u) - 1) ≤
          ∫ u in t..(t + a₁), psiAux u := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hcont₁.intervalIntegrable t (t + a₁))
          (intervalIntegrable_psiAux t (t + a₁)) fun u hu ↦ ?_
        unfold psiAux
        have hψ : Chebyshev.psi (Real.exp t) ≤ Chebyshev.psi (Real.exp u) :=
          Chebyshev.psi_mono (Real.exp_le_exp.mpr hu.1)
        have hcalc : (1 + δ) * Real.exp (t - u) ≤ Chebyshev.psi (Real.exp u) * Real.exp (-u) := by
          calc (1 + δ) * Real.exp (t - u)
              = (1 + δ) * (Real.exp t * Real.exp (-u)) := by rw [sub_eq_add_neg, Real.exp_add]
            _ = (1 + δ) * Real.exp t * Real.exp (-u) := by ring
            _ ≤ Chebyshev.psi (Real.exp t) * Real.exp (-u) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
                have := mul_le_mul_of_nonneg_right hge (Real.exp_nonneg t)
                rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
            _ ≤ Chebyshev.psi (Real.exp u) * Real.exp (-u) :=
                mul_le_mul_of_nonneg_right hψ (Real.exp_nonneg _)
        linarith
      have hval : ∫ u in t..(t + a₁), ((1 + δ) * Real.exp (t - u) - 1) = c₁ := by
        have hderiv : ∀ u ∈ uIcc t (t + a₁),
            HasDerivAt (fun x : ℝ ↦ -(1 + δ) * Real.exp (t - x) - x)
              ((1 + δ) * Real.exp (t - u) - 1) u := by
          intro u _
          have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (-1) u := by
            simpa using (hasDerivAt_id u).const_sub t
          have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (t - x)) (Real.exp (t - u) * (-1)) u :=
            (Real.hasDerivAt_exp (t - u)).comp u h1
          have h3 : HasDerivAt (fun x : ℝ ↦ -(1 + δ) * Real.exp (t - x))
              ((1 + δ) * Real.exp (t - u)) u :=
            (h2.const_mul (-(1 + δ))).congr_deriv (by ring)
          exact h3.sub (hasDerivAt_id u)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont₁.intervalIntegrable t (t + a₁))]
        have hexp : Real.exp (t - (t + a₁)) = (1 + δ)⁻¹ := by
          rw [show t - (t + a₁) = -Real.log (1 + δ) by ring, Real.exp_neg,
            Real.exp_log (by linarith)]
        rw [hexp, sub_self, Real.exp_zero]
        have hne : (1 + δ : ℝ) ≠ 0 := by linarith
        simp only [c₁, a₁]
        field_simp
        ring
      linarith
    have hlt := hsmall t (t + a₁) ht_ge (by linarith)
    have : c₁ < c := (hge_int.trans (le_abs_self _)).trans_lt hlt
    linarith [min_le_left c₁ c₂]
  -- Lower bound: 1 - δ < ψ(e^t) e^{-t}
  have hlower : 1 - δ < Chebyshev.psi (Real.exp t) * Real.exp (-t) := by
    by_contra! hle
    have hcont₂ : Continuous (fun u : ℝ ↦ 1 - (1 - δ) * Real.exp (t - u)) := by fun_prop
    have hge_int : c₂ ≤ ∫ u in (t - a₂)..t, -psiAux u := by
      have hmono_int : ∫ u in (t - a₂)..t, (1 - (1 - δ) * Real.exp (t - u)) ≤
          ∫ u in (t - a₂)..t, -psiAux u := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hcont₂.intervalIntegrable (t - a₂) t)
          (intervalIntegrable_psiAux (t - a₂) t).neg fun u hu ↦ ?_
        unfold psiAux
        have hψ : Chebyshev.psi (Real.exp u) ≤ Chebyshev.psi (Real.exp t) :=
          Chebyshev.psi_mono (Real.exp_le_exp.mpr hu.2)
        have hcalc : Chebyshev.psi (Real.exp u) * Real.exp (-u) ≤ (1 - δ) * Real.exp (t - u) := by
          calc Chebyshev.psi (Real.exp u) * Real.exp (-u)
              ≤ Chebyshev.psi (Real.exp t) * Real.exp (-u) :=
                mul_le_mul_of_nonneg_right hψ (Real.exp_nonneg _)
            _ ≤ (1 - δ) * Real.exp t * Real.exp (-u) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
                have := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg t)
                rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
            _ = (1 - δ) * Real.exp (t - u) := by
                rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
        linarith
      have hval : ∫ u in (t - a₂)..t, (1 - (1 - δ) * Real.exp (t - u)) = c₂ := by
        have hderiv : ∀ u ∈ uIcc (t - a₂) t,
            HasDerivAt (fun x : ℝ ↦ x + (1 - δ) * Real.exp (t - x))
              (1 - (1 - δ) * Real.exp (t - u)) u := by
          intro u _
          have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (-1) u := by
            simpa using (hasDerivAt_id u).const_sub t
          have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (t - x)) (Real.exp (t - u) * (-1)) u :=
            (Real.hasDerivAt_exp (t - u)).comp u h1
          have h3 : HasDerivAt (fun x : ℝ ↦ (1 - δ) * Real.exp (t - x))
              (-((1 - δ) * Real.exp (t - u))) u :=
            (h2.const_mul (1 - δ)).congr_deriv (by ring)
          exact ((hasDerivAt_id u).add h3).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont₂.intervalIntegrable (t - a₂) t)]
        have hexp : Real.exp (t - (t - a₂)) = (1 - δ)⁻¹ := by
          rw [show t - (t - a₂) = -Real.log (1 - δ) by ring, Real.exp_neg,
            Real.exp_log (by linarith)]
        rw [hexp, sub_self, Real.exp_zero]
        have hne : (1 - δ : ℝ) ≠ 0 := by linarith
        simp only [c₂, a₂]
        field_simp
        ring
      linarith
    rw [intervalIntegral.integral_neg] at hge_int
    have hlt := hsmall (t - a₂) t hta₂_ge ht_ge
    have : c₂ < c := (hge_int.trans (neg_le_abs _)).trans_lt hlt
    linarith [min_le_right c₁ c₂]
  rw [abs_lt]
  constructor <;> linarith

/-- **Prime Number Theorem (Chebyshev `ψ` form)**: `ψ(x) / x → 1` as `x → ∞`. -/
theorem tendsto_psi_div_self :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  have h := tendsto_psi_exp_mul_exp_neg.comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, Real.exp_log hx, Real.exp_neg, div_eq_mul_inv]

/- ## Section 5: Deduction of `exists_prime_in_short_interval` -/

/-- **Prime Number Theorem (Chebyshev `θ` form)**: `θ(x) / x → 1` as `x → ∞`. -/
theorem tendsto_theta_div_self :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : Tendsto (fun x : ℝ ↦ (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun x : ℝ ↦ C * Real.sqrt x / x) ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_le_div_of_nonneg_right (hC x) hx.le
    · have h1 : Tendsto (fun x : ℝ ↦ C * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub_one hx.ne']
      ring_nf
  have hsub := tendsto_psi_div_self.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun x ↦ by ring

end PrimeGapProof

/-- For every `ε > 0`, every sufficiently large interval `[(1 - ε) x, x]` contains a prime. -/
theorem exists_prime_in_short_interval :
    ∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ (1 - ε) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
  intro ε hε
  set δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have h1mδ_pos : 0 < 1 - δ := by linarith [min_le_right ε (1 / 2)]
  have h1mδ_lt : 1 - δ < 1 := by linarith
  have h1 : Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) :=
    PrimeGapProof.tendsto_theta_div_self
  have h2 : Tendsto (fun x : ℝ ↦ Chebyshev.theta ((1 - δ) * x) / x) atTop (𝓝 (1 - δ)) := by
    have hcomp := h1.comp (tendsto_id.const_mul_atTop h1mδ_pos)
    have hmul := hcomp.const_mul (1 - δ)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, id_eq]
    have hne : (1 - δ : ℝ) ≠ 0 := h1mδ_pos.ne'
    field_simp
  have hdiff : Tendsto (fun x : ℝ ↦ (Chebyshev.theta x - Chebyshev.theta ((1 - δ) * x)) / x)
      atTop (𝓝 δ) := by
    have := h1.sub h2
    rw [show (1 : ℝ) - (1 - δ) = δ by ring] at this
    refine this.congr fun x ↦ by ring
  have hev_pos : ∀ᶠ x : ℝ in atTop, 0 < (Chebyshev.theta x - Chebyshev.theta ((1 - δ) * x)) / x :=
    hdiff.eventually (Ioi_mem_nhds hδ_pos)
  filter_upwards [hev_pos, eventually_gt_atTop (0 : ℝ)] with x hpos hx
  have hθ_lt : Chebyshev.theta ((1 - δ) * x) < Chebyshev.theta x := by
    have := (div_pos_iff_of_pos_right hx).mp hpos
    linarith
  have hsub : (Finset.Ioc 0 ⌊(1 - δ) * x⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right
      (Nat.floor_mono (by nlinarith)))
  have hne_set : ((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime \
      (Finset.Ioc 0 ⌊(1 - δ) * x⌋₊).filter Nat.Prime).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have heq : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊(1 - δ) * x⌋₊).filter Nat.Prime :=
      Finset.Subset.antisymm hempty hsub
    have : Chebyshev.theta x = Chebyshev.theta ((1 - δ) * x) := by
      simp only [Chebyshev.theta, heq]
    linarith
  obtain ⟨p, hp⟩ := hne_set
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, not_and] at hp
  have hp_prime : p.Prime := hp.1.2
  have hp_le : (p : ℝ) ≤ x := (Nat.cast_le.mpr hp.1.1.2).trans (Nat.floor_le hx.le)
  have hp_gt_floor : ⌊(1 - δ) * x⌋₊ < p := by
    by_contra hle
    exact hp.2 ⟨hp.1.1.1, not_lt.mp hle⟩ hp_prime
  have hp_ge : (1 - ε) * x ≤ (p : ℝ) := by
    have h1 : (1 - δ) * x < (⌊(1 - δ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊(1 - δ) * x⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt_floor
    have h3 : (1 - ε) * x ≤ (1 - δ) * x := by nlinarith
    linarith
  exact ⟨p, hp_prime, hp_ge, hp_le⟩
end Mod_PrimeGap

end Erdos643
