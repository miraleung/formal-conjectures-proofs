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
# Autocorrelation $L^2$ Isometry for Green's Open Problem 35

This file defines the reflection `reflect f` and autocorrelation `autocorr f = f ⋆ reflect f` of a
real-valued function `f : ℝ → ℝ`, and establishes the basic properties needed for the $L^2$ lower
bound in Ben Green's Open Problem 35:

- Pointwise integral formula, nonnegativity, integrability, total integral, and support bound.
- The $L^2$ isometry `eLpNorm (f ⋆ f) 2 = eLpNorm (autocorr f) 2` for nonnegative integrable `f`,
  proved directly via Tonelli's theorem in `ℝ≥0∞` without assuming `f ∈ L²`.
- Positive-definiteness of the autocorrelation cosine transform
  `0 ≤ ∫ u, autocorr f u * Real.cos (ω * u)` via Fubini's theorem.
-/

@[expose] public section

namespace Green35.Ws55

open MeasureTheory
open scoped Convolution ENNReal

/-- Reflection `x ↦ f (-x)`. -/
def reflect (f : ℝ → ℝ) : ℝ → ℝ := fun x ↦ f (-x)

/-- Autocorrelation `f ⋆ reflect f`. -/
noncomputable def autocorr (f : ℝ → ℝ) : ℝ → ℝ := f ⋆ reflect f

/-- Pointwise integral representation of the autocorrelation. -/
theorem autocorr_eq_integral (f : ℝ → ℝ) (u : ℝ) :
    autocorr f u = ∫ x, f x * f (x - u) := by
  simp [autocorr, reflect, convolution_def, ContinuousLinearMap.lsmul_apply, neg_sub]

/-- The autocorrelation of a nonnegative function is nonnegative everywhere. -/
theorem autocorr_nonneg {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (u : ℝ) :
    0 ≤ autocorr f u := by
  rw [autocorr_eq_integral]
  exact integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (hf_nn (x - u))

/-- The autocorrelation of an integrable function is integrable. -/
theorem autocorr_integrable {f : ℝ → ℝ} (hf_int : Integrable f) :
    Integrable (autocorr f) := by
  exact hf_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf_int.comp_neg

/-- The total integral of the autocorrelation of a unit-integral integrable function is `1`. -/
theorem autocorr_integral {f : ℝ → ℝ} (hf_int : Integrable f) (hf_one : ∫ x, f x = 1) :
    ∫ u, autocorr f u = 1 := by
  have href : Integrable (reflect f) := hf_int.comp_neg
  have hconv := integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf_int href
  have hneg : ∫ x, f (-x) = ∫ x, f x := by
    simpa using integral_sub_left_eq_self f volume 0
  rw [autocorr, hconv]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, reflect, hneg, hf_one, mul_one]

/-- If `f` is supported in `[0, 1]`, then `autocorr f` is supported in `[-1, 1]`. -/
theorem autocorr_support_subset {f : ℝ → ℝ}
    (hf_supp : Function.support f ⊆ Set.Icc (0 : ℝ) 1) :
    Function.support (autocorr f) ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro u hu
  by_contra hnot
  apply hu
  rw [autocorr_eq_integral]
  have hzero : ∀ x : ℝ, f x * f (x - u) = 0 := by
    intro x
    by_cases hx : f x = 0
    · simp [hx]
    · have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := hf_supp hx
      have hxu_not : x - u ∉ Set.Icc (0 : ℝ) 1 := by
        intro hxu_mem
        apply hnot
        exact ⟨by linarith [hx_mem.1, hxu_mem.2], by linarith [hx_mem.2, hxu_mem.1]⟩
      have hfxu : f (x - u) = 0 := by
        by_contra hne
        exact hxu_not (hf_supp hne)
      simp [hfxu]
  simp [hzero]

/-- Tonelli rearrangement in `ℝ≥0∞` equating the $L^2$ mass of the self-convolution and the
autocorrelation for any measurable `G : ℝ → ℝ≥0∞`. -/
private lemma lintegral_self_conv_sq_eq_autocorr_sq {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t, (∫⁻ x, G x * G (t - x)) ^ 2 = ∫⁻ u, (∫⁻ x, G x * G (x - u)) ^ 2 := by
  have h_expand : ∀ t : ℝ,
      (∫⁻ x, G x * G (t - x)) ^ 2 =
        ∫⁻ x, ∫⁻ y, G x * G (t - x) * (G y * G (t - y)) := by
    intro t
    have hmt : Measurable fun x : ℝ ↦ G x * G (t - x) := by fun_prop
    rw [sq, ← lintegral_mul_const _ hmt]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_const_mul _ hmt]
  simp_rw [h_expand]
  have h_meas1 : Measurable fun p : ℝ × ℝ ↦
      ∫⁻ y, G p.2 * G (p.1 - p.2) * (G y * G (p.1 - y)) :=
    Measurable.lintegral_prod_right'
      (f := fun q : (ℝ × ℝ) × ℝ ↦ G q.1.2 * G (q.1.1 - q.1.2) * (G q.2 * G (q.1.1 - q.2)))
      (by fun_prop)
  rw [lintegral_lintegral_swap h_meas1.aemeasurable]
  have h_swap_inner : ∀ x : ℝ,
      ∫⁻ t, ∫⁻ y, G x * G (t - x) * (G y * G (t - y)) =
        ∫⁻ u, ∫⁻ z, G x * G (x - u) * (G z * G (z - u)) := by
    intro x
    have h_meas2 : Measurable fun p : ℝ × ℝ ↦
        G x * G (p.1 - x) * (G p.2 * G (p.1 - p.2)) := by
      fun_prop
    rw [lintegral_lintegral_swap h_meas2.aemeasurable]
    have h_shift_t : ∀ y : ℝ,
        ∫⁻ t, G x * G (t - x) * (G y * G (t - y)) =
          ∫⁻ s, G x * G s * (G y * G (s + (x - y))) := by
      intro y
      rw [← lintegral_add_right_eq_self (fun t ↦ G x * G (t - x) * (G y * G (t - y))) x]
      refine lintegral_congr fun s ↦ ?_
      simp [add_sub_cancel_right, add_sub_assoc]
    simp_rw [h_shift_t]
    rw [← lintegral_sub_left_eq_self
      (fun y ↦ ∫⁻ s, G x * G s * (G y * G (s + (x - y)))) x]
    refine lintegral_congr fun u ↦ ?_
    simp_rw [sub_sub_cancel]
    rw [← lintegral_sub_right_eq_self (fun s ↦ G x * G s * (G (x - u) * G (s + u))) u]
    refine lintegral_congr fun z ↦ ?_
    rw [sub_add_cancel]
    ring
  simp_rw [h_swap_inner]
  have h_meas3 : Measurable fun p : ℝ × ℝ ↦
      ∫⁻ z, G p.1 * G (p.1 - p.2) * (G z * G (z - p.2)) :=
    Measurable.lintegral_prod_right'
      (f := fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 * G (q.1.1 - q.1.2) * (G q.2 * G (q.2 - q.1.2)))
      (by fun_prop)
  rw [lintegral_lintegral_swap h_meas3.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hmu : Measurable fun x : ℝ ↦ G x * G (x - u) := by fun_prop
  have h_factor : ∀ x : ℝ,
      ∫⁻ z, G x * G (x - u) * (G z * G (z - u)) =
        G x * G (x - u) * ∫⁻ z, G z * G (z - u) := fun x ↦
    lintegral_const_mul _ hmu
  simp_rw [h_factor]
  rw [lintegral_mul_const _ hmu, sq]

/-- The $L^2$ norm of the self-convolution `f ⋆ f` equals the $L^2$ norm of the autocorrelation
`autocorr f` for any nonnegative integrable function `f : ℝ → ℝ`. -/
theorem eLpNorm_two_eq_autocorr {f : ℝ → ℝ} (hf_int : Integrable f) (hf_nn : ∀ x, 0 ≤ f x) :
    eLpNorm (f ⋆ f) 2 = eLpNorm (autocorr f) 2 := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
      (hf_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf_int).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top (autocorr_integrable hf_int).aestronglyMeasurable]
  congr 1
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  let F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hF_meas : AEMeasurable F volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aestronglyMeasurable.aemeasurable
  let G : ℝ → ℝ≥0∞ := hF_meas.mk F
  have hG_meas : Measurable G := hF_meas.measurable_mk
  have hFG : F =ᵐ[volume] G := hF_meas.ae_eq_mk
  have h_conv_ae :
      (fun t ↦ ‖(f ⋆ f) t‖ₑ ^ 2) =ᵐ[volume] fun t ↦ (∫⁻ x, G x * G (t - x)) ^ 2 := by
    filter_upwards [hf_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hf_int] with t ht
    have h_int_t : Integrable (fun x ↦ f x * f (t - x)) := by
      simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] using ht
    have h_nn_t : ∀ x, 0 ≤ f x * f (t - x) := fun x ↦ mul_nonneg (hf_nn x) (hf_nn (t - x))
    have h_conv_eq : (f ⋆ f) t = ∫ x, f x * f (t - x) := by
      simp [convolution_def, ContinuousLinearMap.lsmul_apply]
    have h_enorm : ‖(f ⋆ f) t‖ₑ = ∫⁻ x, F x * F (t - x) := by
      rw [h_conv_eq, Real.enorm_eq_ofReal (integral_nonneg h_nn_t),
        ofReal_integral_eq_lintegral_ofReal h_int_t (Filter.Eventually.of_forall h_nn_t)]
      refine lintegral_congr fun x ↦ ?_
      exact ENNReal.ofReal_mul (hf_nn x)
    rw [h_enorm]
    congr 1
    have hFG_shift : (fun x ↦ F (t - x)) =ᵐ[volume] fun x ↦ G (t - x) :=
      (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae_eq_comp hFG
    exact lintegral_congr_ae (hFG.mul hFG_shift)
  have h_auto_ae :
      (fun u ↦ ‖autocorr f u‖ₑ ^ 2) =ᵐ[volume] fun u ↦ (∫⁻ x, G x * G (x - u)) ^ 2 := by
    filter_upwards
      [hf_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hf_int.comp_neg] with u hu
    have h_int_u : Integrable (fun x ↦ f x * f (x - u)) := by
      simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, reflect, neg_sub] using hu
    have h_nn_u : ∀ x, 0 ≤ f x * f (x - u) := fun x ↦ mul_nonneg (hf_nn x) (hf_nn (x - u))
    have h_enorm : ‖autocorr f u‖ₑ = ∫⁻ x, F x * F (x - u) := by
      rw [autocorr_eq_integral, Real.enorm_eq_ofReal (integral_nonneg h_nn_u),
        ofReal_integral_eq_lintegral_ofReal h_int_u (Filter.Eventually.of_forall h_nn_u)]
      refine lintegral_congr fun x ↦ ?_
      exact ENNReal.ofReal_mul (hf_nn x)
    rw [h_enorm]
    congr 1
    have hFG_shift : (fun x ↦ F (x - u)) =ᵐ[volume] fun x ↦ G (x - u) :=
      (measurePreserving_sub_right volume u).quasiMeasurePreserving.ae_eq_comp hFG
    exact lintegral_congr_ae (hFG.mul hFG_shift)
  rw [lintegral_congr_ae h_conv_ae, lintegral_congr_ae h_auto_ae]
  exact lintegral_self_conv_sq_eq_autocorr_sq hG_meas

/-- The autocorrelation integrand `(u, x) ↦ f x * f (x - u)` is integrable on `ℝ × ℝ`. -/
private lemma integrable_autocorr_integrand {f : ℝ → ℝ} (hf_int : Integrable f) :
    Integrable (fun p : ℝ × ℝ ↦ f p.2 * f (p.2 - p.1)) (volume.prod volume) := by
  have hprod : Integrable (fun q : ℝ × ℝ ↦ f q.1 * f q.2) (volume.prod volume) :=
    hf_int.mul_prod hf_int
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (p.2, p.2 - p.1)
      invFun := fun q ↦ (q.1 - q.2, q.1)
      left_inv := fun ⟨u, x⟩ ↦ Prod.ext (by ring) rfl
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by ring)
      measurable_toFun := by
        change Measurable fun p : ℝ × ℝ ↦ (p.2, p.2 - p.1)
        fun_prop
      measurable_invFun := by
        change Measurable fun q : ℝ × ℝ ↦ (q.1 - q.2, q.1)
        fun_prop }
  have he_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
    refine ⟨e.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply e.measurable (hs.prod ht),
      Measure.prod_apply_symm (e.measurable (hs.prod ht))]
    have hslice : ∀ x : ℝ,
        volume ((fun u ↦ (u, x)) ⁻¹' (e ⁻¹' (s ×ˢ t))) = s.indicator (fun _ ↦ volume t) x := by
      intro x
      by_cases hx : x ∈ s
      · have hset : (fun u ↦ (u, x)) ⁻¹' (e ⁻¹' (s ×ˢ t)) = (fun u ↦ x - u) ⁻¹' t := by
          ext u
          simp [e, hx]
        rw [hset, Set.indicator_of_mem hx,
          (Measure.measurePreserving_sub_left volume x).measure_preimage ht.nullMeasurableSet]
      · have hset : (fun u ↦ (u, x)) ⁻¹' (e ⁻¹' (s ×ˢ t)) = ∅ := by
          ext u
          simp [e, hx]
        rw [hset, Set.indicator_of_notMem hx, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator_const hs, mul_comm]
  exact (he_mp.integrable_comp_emb e.measurableEmbedding).2 hprod

/-- Positive-definiteness of the autocorrelation cosine transform: for any integrable `f : ℝ → ℝ`
and frequency `ω : ℝ`, `∫ u, autocorr f u * Real.cos (ω * u) ≥ 0`. -/
theorem autocorr_cos_integral_nonneg {f : ℝ → ℝ} (hf_int : Integrable f) (ω : ℝ) :
    0 ≤ ∫ u, autocorr f u * Real.cos (ω * u) := by
  have h_eq : ∀ u : ℝ,
      autocorr f u * Real.cos (ω * u) = ∫ x, f x * f (x - u) * Real.cos (ω * u) := by
    intro u
    rw [autocorr_eq_integral, ← integral_mul_const]
  simp_rw [h_eq]
  have h_base : Integrable (fun p : ℝ × ℝ ↦ f p.2 * f (p.2 - p.1)) (volume.prod volume) :=
    integrable_autocorr_integrand hf_int
  have h_cos_cont : Continuous (fun p : ℝ × ℝ ↦ Real.cos (ω * p.1)) := by fun_prop
  have h_int_prod :
      Integrable (fun p : ℝ × ℝ ↦ f p.2 * f (p.2 - p.1) * Real.cos (ω * p.1))
        (volume.prod volume) := by
    refine h_base.norm.mono' (h_base.aestronglyMeasurable.mul h_cos_cont.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  rw [integral_integral_swap h_int_prod]
  have hcos_cont : Continuous fun y : ℝ ↦ Real.cos (ω * y) := by fun_prop
  have hsin_cont : Continuous fun y : ℝ ↦ Real.sin (ω * y) := by fun_prop
  have hf_cos : Integrable (fun y ↦ f y * Real.cos (ω * y)) := by
    refine hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul hcos_cont.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hf_sin : Integrable (fun y ↦ f y * Real.sin (ω * y)) := by
    refine hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul hsin_cont.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  have h_inner : ∀ x : ℝ,
      ∫ u, f x * f (x - u) * Real.cos (ω * u) =
        f x * Real.cos (ω * x) * (∫ y, f y * Real.cos (ω * y)) +
          f x * Real.sin (ω * x) * (∫ y, f y * Real.sin (ω * y)) := by
    intro x
    rw [← integral_sub_left_eq_self (fun u ↦ f x * f (x - u) * Real.cos (ω * u)) volume x]
    have h_rew : ∀ y : ℝ,
        f x * f (x - (x - y)) * Real.cos (ω * (x - y)) =
          f x * Real.cos (ω * x) * (f y * Real.cos (ω * y)) +
            f x * Real.sin (ω * x) * (f y * Real.sin (ω * y)) := by
      intro y
      rw [sub_sub_cancel, mul_sub, Real.cos_sub]
      ring
    simp_rw [h_rew]
    rw [integral_add (hf_cos.const_mul _) (hf_sin.const_mul _),
      integral_const_mul, integral_const_mul]
  simp_rw [h_inner]
  rw [integral_add (hf_cos.mul_const _) (hf_sin.mul_const _),
    integral_mul_const, integral_mul_const, ← sq, ← sq]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

end Green35.Ws55
