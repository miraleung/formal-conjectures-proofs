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

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# 1D Bochner's Theorem

This file proves the 1-dimensional Bochner theorem on `ℝ`: every continuous positive-definite
function `c : ℝ → ℂ` is the Fourier transform of a finite Borel measure on `ℝ`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Real
open scoped ENNReal RealInnerProductSpace

namespace Erdos706.Ws38

lemma herm_of_posDef_im_zero {c : ℝ → ℂ}
    (hc_im : ∀ (s : Finset ℝ) (a : ℝ → ℂ),
      (∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c (y - x)).im = 0) (t : ℝ) :
    c (-t) = star (c t) := by
  have h0 := hc_im {0} (fun _ ↦ 1)
  simp only [Finset.sum_singleton, star_one, one_mul, sub_self] at h0
  by_cases ht : t = 0
  · subst ht
    exact Complex.ext (by simp) (by simp [h0])
  · have hne : (0 : ℝ) ≠ t := Ne.symm ht
    have h1 := hc_im {0, t} (fun _ ↦ 1)
    have h2 := hc_im {0, t} (fun x ↦ if x = 0 then 1 else Complex.I)
    simp only [Finset.sum_pair hne, sub_self, sub_zero, zero_sub, neg_zero, star_one, one_mul,
      mul_one, ite_true, ite_eq_right ht, Complex.star_def, map_one, Complex.conj_I] at h1 h2
    have h_im_sum : (c t).im + (c (-t)).im = 0 := by
      simp only [Complex.add_im, h0] at h1
      linarith
    have h_re_diff : (c t).re - (c (-t)).re = 0 := by
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im, one_mul, zero_mul, neg_zero, h0] at h2
      linarith
    exact Complex.ext (by simp only [Complex.star_def, Complex.conj_re]; linarith)
      (by simp only [Complex.star_def, Complex.conj_im]; linarith)

lemma norm_le_one_of_posDef {c : ℝ → ℂ} (hc0 : c 0 = 1)
    (hc_herm : ∀ t : ℝ, c (-t) = star (c t))
    (hc_pd : ∀ (s : Finset ℝ) (a : ℝ → ℂ),
      0 ≤ (∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c (y - x)).re)
    (t : ℝ) : ‖c t‖ ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht, hc0]
  by_cases hct : c t = 0
  · simp [hct]
  have hne : (0 : ℝ) ≠ t := Ne.symm ht
  have hnorm_pos : 0 < ‖c t‖ := norm_pos_iff.mpr hct
  let a : ℝ → ℂ := fun x ↦ if x = 0 then 1 else -star (c t) / (‖c t‖ : ℂ)
  have h := hc_pd {0, t} a
  simp only [Finset.sum_pair hne, a, ite_true, ite_eq_right ht, sub_self, sub_zero, zero_sub, neg_zero,
    hc0, star_one, one_mul, mul_one] at h
  have h1 :
      star (-star (c t) / (‖c t‖ : ℂ)) * (-star (c t) / (‖c t‖ : ℂ)) = (1 : ℂ) := by
    rw [Complex.star_def, map_div₀, map_neg, starRingEnd_self_apply, Complex.conj_ofReal]
    have hmul : (-c t / (‖c t‖ : ℂ)) * (-(starRingEnd ℂ) (c t) / (‖c t‖ : ℂ)) =
        (c t * (starRingEnd ℂ) (c t)) / ((‖c t‖ : ℂ) * (‖c t‖ : ℂ)) := by ring
    rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    have hnorm_ne : (‖c t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    field_simp [hnorm_ne]
  have h2 : (-star (c t) / (‖c t‖ : ℂ)) * c t = -(‖c t‖ : ℂ) := by
    have hmul : (-star (c t) / (‖c t‖ : ℂ)) * c t =
        -(c t * star (c t)) / (‖c t‖ : ℂ) := by ring
    rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    have hnorm_ne : (‖c t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    field_simp [hnorm_ne]
  have h3 : star (-star (c t) / (‖c t‖ : ℂ)) * c (-t) = -(‖c t‖ : ℂ) := by
    rw [hc_herm t, Complex.star_def, map_div₀, map_neg, starRingEnd_self_apply,
      Complex.conj_ofReal]
    have hmul : (-c t / (‖c t‖ : ℂ)) * (starRingEnd ℂ) (c t) =
        -(c t * (starRingEnd ℂ) (c t)) / (‖c t‖ : ℂ) := by ring
    rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    have hnorm_ne : (‖c t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    field_simp [hnorm_ne]
  rw [h1, h2, h3] at h
  simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re] at h
  linarith

private lemma fejer_weight_eq_integral_indicator (N t : ℝ) :
    max (N - |t|) 0 =
      ∫ v in Set.Ioc 0 N, (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℝ)) (t + v) := by
  have hind : ∀ v : ℝ, (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℝ)) (t + v) =
      (Set.Ioc (-t) (N - t)).indicator (fun _ ↦ (1 : ℝ)) v := by
    intro v
    by_cases hv : v ∈ Set.Ioc (-t) (N - t)
    · have hv' : t + v ∈ Set.Ioc 0 N := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      simp [hv, hv']
    · have hv' : t + v ∉ Set.Ioc 0 N := fun h ↦ hv ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hv, hv']
  simp_rw [hind]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  have hinter : Set.Ioc 0 N ∩ Set.Ioc (-t) (N - t) = Set.Ioc (max 0 (-t)) (min N (N - t)) := by
    ext v; simp [Set.mem_Ioc]; tauto
  have hind2 : (Set.Ioc 0 N).indicator ((Set.Ioc (-t) (N - t)).indicator (fun _ ↦ (1 : ℝ))) =
      (Set.Ioc (max 0 (-t)) (min N (N - t))).indicator (fun _ ↦ (1 : ℝ)) := by
    ext v
    rw [← hinter, Set.indicator_indicator]
  rw [hind2, MeasureTheory.integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Ioc]
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht, max_eq_right (neg_nonneg.mpr ht), min_eq_left (by linarith)]
  · rw [abs_of_nonneg ht, max_eq_left (neg_nonpos.mpr ht), min_eq_right (by linarith)]
    ring_nf

private lemma fejer_integral_eq_double_integral {N : ℝ} (hN : 0 < N) {φ : ℝ → ℂ}
    (hφ : Continuous φ) :
    ∫ t in (-N)..N, ((1 - |t| / N : ℝ) : ℂ) * φ t =
      (N : ℂ)⁻¹ * ∫ u in (0 : ℝ)..N, ∫ v in (0 : ℝ)..N, φ (u - v) := by
  have h_le : -N ≤ N := by linarith
  have h_supp : ∫ t in (-N)..N, ((1 - |t| / N : ℝ) : ℂ) * φ t =
      ∫ t : ℝ, ((max (1 - |t| / N) (0 : ℝ) : ℝ) : ℂ) * φ t := by
    rw [intervalIntegral.integral_of_le h_le]
    have h_eq : ∫ t in Set.Ioc (-N) N, ((1 - |t| / N : ℝ) : ℂ) * φ t =
        ∫ t in Set.Ioc (-N) N, ((max (1 - |t| / N) (0 : ℝ) : ℝ) : ℂ) * φ t := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have h_abs : |t| ≤ N := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have h_ge0 : 0 ≤ 1 - |t| / N := by rw [sub_nonneg, div_le_one hN]; exact h_abs
      simp [max_eq_left h_ge0]
    rw [h_eq]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have h_abs : N ≤ |t| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht | ht
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have h_le0 : 1 - |t| / N ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hN, one_mul]; exact h_abs
    simp [max_eq_right h_le0]
  have h_weight : ∀ t : ℝ, ((max (1 - |t| / N) (0 : ℝ) : ℝ) : ℂ) =
      (N : ℂ)⁻¹ *
        ∫ v in Set.Ioc 0 N, (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) (t + v) := by
    intro t
    have hmax : max (1 - |t| / N) 0 = N⁻¹ * max (N - |t|) 0 := by
      rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hN.le), mul_zero, mul_sub, inv_mul_cancel₀ hN.ne',
        inv_mul_eq_div]
    rw [hmax, fejer_weight_eq_integral_indicator N t]
    push_cast
    congr 1
    symm
    have h_eq_fn : (fun v ↦ (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) (t + v)) =
        fun v ↦ ↑((Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℝ)) (t + v)) := by
      ext v
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> simp
    rw [h_eq_fn]
    exact integral_ofReal
  rw [h_supp]
  simp_rw [h_weight, mul_assoc]
  rw [integral_const_mul]
  congr 1
  have h_mul : ∀ t : ℝ,
      (∫ v in Set.Ioc 0 N, (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) (t + v)) * φ t =
        ∫ v in Set.Ioc 0 N, (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) (t + v) * φ t :=
    fun t ↦ (integral_mul_const _ _).symm
  simp_rw [h_mul]
  have h_int : Integrable (Function.uncurry fun t v ↦
      (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) (t + v) * φ t)
      (volume.prod (volume.restrict (Set.Ioc 0 N))) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn
      hφ.continuousOn
    have h_fin :
        (volume.prod (volume.restrict (Set.Ioc 0 N))) (Set.Ioc (-N) N ×ˢ Set.univ) < ⊤ := by
      rw [Measure.prod_prod, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioc])
    have h_meas : Measurable (Function.uncurry fun t v ↦
        (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) (t + v) * φ t) :=
      ((measurable_const.indicator measurableSet_Ioc).comp
        (measurable_fst.add measurable_snd)).mul (hφ.measurable.comp measurable_fst)
    have h_on : IntegrableOn (Function.uncurry fun t v ↦
        (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) (t + v) * φ t)
        (Set.Ioc (-N) N ×ˢ Set.univ) (volume.prod (volume.restrict (Set.Ioc 0 N))) := by
      refine IntegrableOn.of_bound h_fin h_meas.aestronglyMeasurable (max C 0) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)]
        with ⟨t, v⟩ htv
      simp only [Function.uncurry_apply_pair, norm_mul]
      by_cases hsum : t + v ∈ Set.Ioc 0 N
      · have h_le_C : ‖φ t‖ ≤ C := hC t (Set.Ioc_subset_Icc_self htv.1)
        simp only [Set.indicator_of_mem hsum, norm_one, one_mul]
        exact h_le_C.trans (le_max_left C 0)
      · simp [Set.indicator_of_notMem hsum, le_max_right C 0]
    rw [← integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)] at h_on
    refine h_on.congr ?_
    have h_eq_prod : (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 N)) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          ((Set.univ : Set ℝ) ×ˢ Set.Ioc 0 N) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [Filter.EventuallyEq, h_eq_prod]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with ⟨t, v⟩ hv
    by_cases ht : t ∈ Set.Ioc (-N) N
    · simp [ht]
    · have hsum : t + v ∉ Set.Ioc 0 N := by
        intro h
        apply ht
        exact ⟨by linarith [h.1, hv.2.2], by linarith [h.2, hv.2.1]⟩
      simp [ht, hsum]
  rw [integral_integral_swap h_int]
  have h_inner : ∀ v : ℝ,
      (∫ t : ℝ, (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) (t + v) * φ t) =
        ∫ u in Set.Ioc 0 N, φ (u - v) := by
    intro v
    have h_eq_shift :
        (∫ t : ℝ, (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) (t + v) * φ t) =
          ∫ u : ℝ, (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) u * φ (u - v) := by
      simpa [add_sub_cancel_right] using
        integral_add_right_eq_self
          (fun u : ℝ ↦ (Set.Ioc 0 N).indicator (fun _ ↦ (1 : ℂ)) u * φ (u - v)) v
    rw [h_eq_shift, ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hu : u ∈ Set.Ioc 0 N <;> simp [hu]
  simp_rw [h_inner]
  rw [intervalIntegral.integral_of_le hN.le]
  simp_rw [intervalIntegral.integral_of_le hN.le]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  refine (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact (hφ.comp (continuous_snd.sub continuous_fst)).continuousOn

private lemma double_integral_nonneg_of_posDef {N : ℝ} (hN : 0 < N) {c : ℝ → ℂ}
    (hc_cont : Continuous c)
    (hc_pd : ∀ (s : Finset ℝ) (a : ℝ → ℂ),
      0 ≤ (∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c (y - x)).re)
    (ω : ℝ) :
    0 ≤ (∫ u in (0 : ℝ)..N, ∫ v in (0 : ℝ)..N,
      cexp (-I * ↑(ω * (u - v))) * c (u - v)).re := by
  let ψ : ℝ → ℝ → ℂ := fun u v ↦ cexp (-I * ↑(ω * (u - v))) * c (u - v)
  let S : ℕ → ℂ := fun M ↦ ((N / M : ℝ) ^ 2 : ℂ) *
    ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M, ψ (k * (N / M)) (j * (N / M))
  have hS_nonneg : ∀ M : ℕ, 1 ≤ M → 0 ≤ (S M).re := by
    intro M hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hh_pos : 0 < N / M := div_pos hN hM_pos
    let x : ℕ → ℝ := fun k ↦ k * (N / M)
    have hx_inj : Function.Injective x := fun k₁ k₂ h ↦ by
      have : (k₁ : ℝ) = k₂ := mul_right_cancel₀ hh_pos.ne' h
      exact Nat.cast_injective this
    let s := (Finset.range M).image x
    let a : ℝ → ℂ := fun y ↦ cexp (-I * ↑(ω * y))
    have h_pd := hc_pd s a
    have h_sum_eq : ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M, ψ (x k) (x j) =
        ∑ v ∈ s, ∑ u ∈ s, star (a v) * a u * c (u - v) := by
      symm
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hx_inj h)]
      have h_inner_sum : ∀ k ∈ Finset.range M,
          (∑ u ∈ s, star (a (x k)) * a u * c (u - x k)) =
            ∑ j ∈ Finset.range M, star (a (x k)) * a (x j) * c (x j - x k) := by
        intro k _
        exact Finset.sum_image (fun j₁ _ j₂ _ h ↦ hx_inj h)
      rw [Finset.sum_congr rfl h_inner_sum]
      have h_comm : (∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
          star (a (x k)) * a (x j) * c (x j - x k)) =
          ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            star (a (x k)) * a (x j) * c (x j - x k) :=
        Finset.sum_comm
      rw [h_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [ψ, a, x]
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, neg_neg, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp only [S]
    change (0 : ℝ) ≤ (((N / ↑M : ℝ) ^ 2 : ℂ) *
      ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M, ψ (x k) (x j)).re
    rw [h_sum_eq, show ((N / M : ℝ) ^ 2 : ℂ) = (((N / M) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    exact mul_nonneg (sq_nonneg _) h_pd
  have hS_tendsto : Tendsto S atTop
      (𝓝 (∫ u in (0 : ℝ)..N, ∫ v in (0 : ℝ)..N, ψ u v)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := ε / (N ^ 2 + 1)
    have hε' : 0 < ε' := div_pos hε (by positivity)
    have hψ_cont : Continuous (Function.uncurry ψ) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_fst.sub continuous_snd))))).mul
        (hc_cont.comp (continuous_fst.sub continuous_snd))
    have h_uc : UniformContinuousOn (Function.uncurry ψ) (Set.Icc 0 N ×ˢ Set.Icc 0 N) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hψ_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at h_uc
    obtain ⟨δ, hδ, hδ_lt⟩ := h_uc ε' hε'
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (N / δ)
    refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    let h : ℝ := N / M
    have hh_pos : 0 < h := div_pos hN hM_pos
    have hh_lt : h < δ := by
      have hM_gt : N / δ < M :=
        lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hM))
      exact (div_lt_comm₀ hM_pos hδ).mpr hM_gt
    let f : ℕ → ℝ := fun k ↦ k * h
    have hf0 : f 0 = 0 := by simp [f]
    have hfM : f M = N := by simp [f, h, mul_div_cancel₀ _ hM_ne]
    have hf_step : ∀ k : ℕ, f (k + 1) - f k = h := fun k ↦ by
      simp [f]; ring
    have hf_mem : ∀ k ≤ M, f k ∈ Set.Icc 0 N := fun k hk ↦ by
      refine ⟨mul_nonneg (Nat.cast_nonneg k) hh_pos.le, ?_⟩
      calc (k : ℝ) * h ≤ M * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
        _ = N := by simp [h, mul_div_cancel₀ _ hM_ne]
    have h_int_split :
        (∫ u in (0 : ℝ)..N, ∫ v in (0 : ℝ)..N, ψ u v) =
          ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
            ∫ u in f k..f (k + 1), ∫ v in f j..f (j + 1), ψ u v := by
      have h_outer :
          (∫ u in (0 : ℝ)..N, ∫ v in (0 : ℝ)..N, ψ u v) =
            ∑ k ∈ Finset.range M, ∫ u in f k..f (k + 1), ∫ v in (0 : ℝ)..N, ψ u v := by
        rw [← hf0, ← hfM]
        symm
        refine intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ ?_
        refine Continuous.intervalIntegrable ?_ _ _
        rw [hf0, hfM]
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hψ_cont 0 N
      rw [h_outer]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h_inner : ∀ u : ℝ, (∫ v in (0 : ℝ)..N, ψ u v) =
          ∑ j ∈ Finset.range M, ∫ v in f j..f (j + 1), ψ u v := by
        intro u
        rw [← hf0, ← hfM]
        symm
        refine intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦ ?_
        exact (hψ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      simp_rw [h_inner]
      refine intervalIntegral.integral_finsetSum fun j _ ↦ ?_
      refine Continuous.intervalIntegrable ?_ _ _
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hψ_cont (f j) (f (j + 1))
    have h_S_split :
        S M = ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
          ∫ u in f k..f (k + 1), ∫ v in f j..f (j + 1), ψ (f k) (f j) := by
      simp only [S]
      simp_rw [intervalIntegral.integral_const, Complex.real_smul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hf_step k, hf_step j]
      change ((N / ↑M : ℝ) ^ 2 : ℂ) * ψ (↑k * h) (↑j * h) =
        (h : ℂ) * ((h : ℂ) * ψ (↑k * h) (↑j * h))
      simp [h]
      ring
    rw [dist_comm, dist_eq_norm, h_int_split, h_S_split, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    have h_row : ∀ k ∈ Finset.range M,
        ‖(∑ j ∈ Finset.range M, ∫ u in f k..f (k + 1), ∫ v in f j..f (j + 1), ψ u v) -
          ∑ j ∈ Finset.range M,
            ∫ u in f k..f (k + 1), ∫ v in f j..f (j + 1), ψ (f k) (f j)‖ ≤
          (M : ℝ) * (ε' * h ^ 2) := by
      intro k hk
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have h_cell : ∀ j ∈ Finset.range M,
          ‖(∫ u in f k..f (k + 1), ∫ v in f j..f (j + 1), ψ u v) -
            ∫ u in f k..f (k + 1), ∫ v in f j..f (j + 1), ψ (f k) (f j)‖ ≤
            ε' * h ^ 2 := by
        intro j hj
        have hk_mem : k < M := Finset.mem_range.mp hk
        have hj_mem : j < M := Finset.mem_range.mp hj
        have hfk_le : f k ≤ f (k + 1) := by linarith [hf_step k]
        have hfj_le : f j ≤ f (j + 1) := by linarith [hf_step j]
        rw [← intervalIntegral.integral_sub
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            hψ_cont (f j) (f (j + 1))).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε' * h)
          fun u hu ↦ ?_).trans ?_
        · rw [Set.uIoc_of_le hfk_le] at hu
          have hψ_u : Continuous (fun v ↦ ψ u v) :=
            hψ_cont.comp (continuous_const.prodMk continuous_id)
          rw [← intervalIntegral.integral_sub (hψ_u.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε')
            fun v hv ↦ ?_).trans ?_
          · rw [Set.uIoc_of_le hfj_le] at hv
            have hu_mem : u ∈ Set.Icc 0 N :=
              ⟨le_trans (hf_mem k hk_mem.le).1 hu.1.le, le_trans hu.2 (hf_mem (k + 1) hk_mem).2⟩
            have hv_mem : v ∈ Set.Icc 0 N :=
              ⟨le_trans (hf_mem j hj_mem.le).1 hv.1.le, le_trans hv.2 (hf_mem (j + 1) hj_mem).2⟩
            have h_dist : dist (u, v) (f k, f j) < δ := by
              rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
              refine ⟨?_, ?_⟩
              · rw [abs_of_pos (sub_pos.mpr hu.1)]
                linarith [hu.2, hf_step k]
              · rw [abs_of_pos (sub_pos.mpr hv.1)]
                linarith [hv.2, hf_step j]
            simpa only [Function.uncurry_apply_pair, Complex.dist_eq] using
              (hδ_lt (u, v) ⟨hu_mem, hv_mem⟩ (f k, f j)
                ⟨hf_mem k hk_mem.le, hf_mem j hj_mem.le⟩ h_dist).le
          · rw [hf_step j, abs_of_pos hh_pos]
        · rw [hf_step k, abs_of_pos hh_pos]; linarith [mul_comm (ε' * h) h, sq h]
      calc ∑ j ∈ Finset.range M, _
          ≤ ∑ _ ∈ Finset.range M, (ε' * h ^ 2) := Finset.sum_le_sum h_cell
        _ = (M : ℝ) * (ε' * h ^ 2) := by simp
    calc ∑ k ∈ Finset.range M, _
        ≤ ∑ _ ∈ Finset.range M, (M : ℝ) * (ε' * h ^ 2) := Finset.sum_le_sum h_row
      _ = (M : ℝ) ^ 2 * (ε' * (N / M) ^ 2) := by simp [h, sq]; ring
      _ = ε' * N ^ 2 := by field_simp [hM_ne]
      _ < ε := by
        simp only [ε']
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hS_tendsto)
    (eventually_atTop.mpr ⟨1, hS_nonneg⟩)

private noncomputable def fejerDensity (c : ℝ → ℂ) (N ω : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ t in (-N)..N, ((1 - |t| / N : ℝ) : ℂ) * cexp (-I * ↑(ω * t)) * c t).re

private lemma fejerDensity_nonneg {N : ℝ} (hN : 0 < N) {c : ℝ → ℂ}
    (hc_cont : Continuous c)
    (hc_pd : ∀ (s : Finset ℝ) (a : ℝ → ℂ),
      0 ≤ (∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c (y - x)).re)
    (ω : ℝ) : 0 ≤ fejerDensity c N ω := by
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  let φ : ℝ → ℂ := fun t ↦ cexp (-I * ↑(ω * t)) * c t
  have hφ : Continuous φ :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul hc_cont
  have h_eq : (∫ t in (-N)..N, ((1 - |t| / N : ℝ) : ℂ) * cexp (-I * ↑(ω * t)) * c t) =
      (N : ℂ)⁻¹ * ∫ u in (0 : ℝ)..N, ∫ v in (0 : ℝ)..N, φ (u - v) := by
    simp_rw [mul_assoc]
    exact fejer_integral_eq_double_integral hN hφ
  rw [h_eq, show (N : ℂ)⁻¹ = ((N⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  exact mul_nonneg (inv_nonneg.mpr hN.le) (double_integral_nonneg_of_posDef hN hc_cont hc_pd ω)

private lemma fejerDensity_le {N : ℝ} (hN : 0 < N) {c : ℝ → ℂ}
    (hc_norm : ∀ t : ℝ, ‖c t‖ ≤ 1) (ω : ℝ) :
    fejerDensity c N ω ≤ N / Real.pi := by
  simp only [fejerDensity]
  have h_le : -N ≤ N := by linarith
  have h_re_le :
      (∫ t in (-N)..N, ((1 - |t| / N : ℝ) : ℂ) * cexp (-I * ↑(ω * t)) * c t).re ≤
        2 * N := by
    refine (Complex.re_le_norm _).trans ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t ht ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le h_le] at ht
      have h_abs : |t| ≤ N := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have h_w0 : 0 ≤ 1 - |t| / N := by rw [sub_nonneg, div_le_one hN]; exact h_abs
      have h_w1 : 1 - |t| / N ≤ 1 := by linarith [div_nonneg (abs_nonneg t) hN.le]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h_w0]
      have h_exp : ‖cexp (-I * ↑(ω * t))‖ = 1 := by
        rw [show -I * ↑(ω * t) = ↑(-(ω * t)) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [h_exp, mul_one]
      calc (1 - |t| / N) * ‖c t‖ ≤ 1 * 1 :=
          mul_le_mul h_w1 (hc_norm t) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [one_mul, show N - -N = 2 * N by ring, abs_of_nonneg (by positivity)]
  calc (2 * Real.pi)⁻¹ *
        (∫ t in (-N)..N, ((1 - |t| / N : ℝ) : ℂ) * cexp (-I * ↑(ω * t)) * c t).re
      ≤ (2 * Real.pi)⁻¹ * (2 * N) :=
        mul_le_mul_of_nonneg_left h_re_le (inv_nonneg.mpr (by positivity))
    _ = N / Real.pi := by field_simp

private lemma fejerDensity_continuous {N : ℝ} {c : ℝ → ℂ} (hc_cont : Continuous c) :
    Continuous (fejerDensity c N) := by
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-N) N
  refine Continuous.mul (Continuous.mul ?_ ?_) (hc_cont.comp continuous_snd)
  · exact Complex.continuous_ofReal.comp
      (continuous_const.sub ((continuous_abs.comp continuous_snd).div_const N))
  · exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_fst.mul continuous_snd)))

private lemma fejerDensity_ofReal {N : ℝ} {c : ℝ → ℂ} (hc_cont : Continuous c)
    (hc_herm : ∀ t : ℝ, c (-t) = star (c t)) (ω : ℝ) :
    (fejerDensity c N ω : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (-N)..N, ((1 - |t| / N : ℝ) : ℂ) * cexp (-I * ↑(ω * t)) * c t := by
  let I₀ : ℂ := ∫ t in (-N)..N, ((1 - |t| / N : ℝ) : ℂ) * cexp (-I * ↑(ω * t)) * c t
  have h_im : I₀.im = 0 := by
    let f : ℝ → ℂ := fun t ↦ ((1 - |t| / N : ℝ) : ℂ) * cexp (-I * ↑(ω * t)) * c t
    have hf_cont : Continuous f := by
      refine Continuous.mul (Continuous.mul ?_ ?_) (by fun_prop)
      · exact Complex.continuous_ofReal.comp
          (continuous_const.sub ((continuous_abs).div_const N))
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    have h_im_eq : I₀.im = ∫ t in (-N)..N, (f t).im := by
      change Complex.imCLM (∫ t in (-N)..N, f t) = ∫ t in (-N)..N, Complex.imCLM (f t)
      exact (Complex.imCLM.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (-N) N)).symm
    have h_odd : ∀ t : ℝ, (f (-t)).im = -(f t).im := by
      intro t
      have h_star : f (-t) = (starRingEnd ℂ) (f t) := by
        simp only [f, abs_neg]
        rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg,
          Complex.conj_I, Complex.conj_ofReal, hc_herm t]
        congr 2
        push_cast
        ring
      rw [h_star, Complex.conj_im]
    have h_neg_int : (∫ t in (-N)..N, (f t).im) = -(∫ t in (-N)..N, (f t).im) := by
      calc (∫ t in (-N)..N, (f t).im)
          = ∫ t in (-N)..N, (f (-t)).im := by
            rw [intervalIntegral.integral_comp_neg (fun t ↦ (f t).im)]
            simp
        _ = ∫ t in (-N)..N, -(f t).im := intervalIntegral.integral_congr fun t _ ↦ h_odd t
        _ = -(∫ t in (-N)..N, (f t).im) := intervalIntegral.integral_neg
    linarith
  have h_re : (I₀.re : ℂ) = I₀ := Complex.ext rfl (by simp [h_im])
  simp only [fejerDensity]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·) h_re

private noncomputable def gaussianKernel1 (u : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * √Real.pi * Real.exp (-(u ^ 2) / 4)

private lemma gaussianKernel1_nonneg (u : ℝ) : 0 ≤ gaussianKernel1 u := by
  unfold gaussianKernel1
  positivity

private lemma gaussianKernel1_integrable : Integrable gaussianKernel1 volume := by
  unfold gaussianKernel1
  have h : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  simpa [neg_div, div_eq_inv_mul] using h.const_mul ((2 * Real.pi)⁻¹ * √Real.pi)

private lemma integral_gaussianKernel1 : ∫ u : ℝ, gaussianKernel1 u = 1 := by
  unfold gaussianKernel1
  have h_eq : (fun u : ℝ ↦ (2 * Real.pi)⁻¹ * √Real.pi * Real.exp (-(u ^ 2) / 4)) =
      fun u : ℝ ↦ (2 * Real.pi)⁻¹ * √Real.pi * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
    ext u; ring_nf
  rw [h_eq, integral_const_mul, integral_gaussian (1 / 4 : ℝ)]
  have h4 : √(Real.pi / (1 / 4 : ℝ)) = 2 * √Real.pi := by
    rw [div_div_eq_mul_div, div_one, mul_comm, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  have hpi : √Real.pi * (2 * √Real.pi) = 2 * Real.pi := by
    calc √Real.pi * (2 * √Real.pi) = 2 * (√Real.pi * √Real.pi) := by ring
      _ = 2 * Real.pi := by rw [Real.mul_self_sqrt Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ * √Real.pi * (2 * √Real.pi)
      = (2 * Real.pi)⁻¹ * (√Real.pi * (2 * √Real.pi)) := by ring
    _ = (2 * Real.pi)⁻¹ * (2 * Real.pi) := by rw [hpi]
    _ = 1 := inv_mul_cancel₀ (by positivity)

private lemma integral_gaussian_mul_fejerDensity {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ)
    {c : ℝ → ℂ} (hc_cont : Continuous c) (hc_herm : ∀ t : ℝ, c (-t) = star (c t))
    (hc_norm : ∀ t : ℝ, ‖c t‖ ≤ 1) (t : ℝ) :
    ∫ ω : ℝ, ((Real.exp (-δ * ω ^ 2) * fejerDensity c N ω : ℝ) : ℂ) *
        cexp (I * ↑(ω * t)) =
      ∫ u : ℝ, ((max (1 - |t - √δ * u| / N) (0 : ℝ) : ℝ) : ℂ) *
        c (t - √δ * u) * (gaussianKernel1 u : ℂ) := by
  have h_re_eq : ∀ ω : ℝ,
      ((Real.exp (-δ * ω ^ 2) * fejerDensity c N ω : ℝ) : ℂ) * cexp (I * ↑(ω * t)) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ s in Set.Ioc (-N) N,
          ((1 - |s| / N : ℝ) : ℂ) * c s *
            (cexp (I * ↑(t - s) * ↑ω) * cexp (-↑δ * ↑ω ^ 2)) := by
    intro ω
    rw [Complex.ofReal_mul, fejerDensity_ofReal hc_cont hc_herm ω,
      intervalIntegral.integral_of_le (by linarith : -N ≤ N)]
    have h_pull1 : (↑(Real.exp (-δ * ω ^ 2)) : ℂ) *
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ s in Set.Ioc (-N) N, ↑(1 - |s| / N) * cexp (-I * ↑(ω * s)) * c s) *
        cexp (I * ↑(ω * t)) =
        (2 * (Real.pi : ℂ))⁻¹ *
          (cexp (-↑δ * ↑ω ^ 2 + I * ↑(ω * t)) *
            ∫ s in Set.Ioc (-N) N, ↑(1 - |s| / N) * cexp (-I * ↑(ω * s)) * c s) := by
      rw [Complex.ofReal_exp, Complex.exp_add]
      push_cast
      ring
    rw [h_pull1, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [show cexp (-↑δ * ↑ω ^ 2 + I * ↑(ω * t)) *
          (↑(1 - |s| / N) * cexp (-I * ↑(ω * s)) * c s) =
        ↑(1 - |s| / N) * c s *
          ((cexp (-↑δ * ↑ω ^ 2 + I * ↑(ω * t)) * cexp (-I * ↑(ω * s)))) by ring]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h_re_eq, integral_const_mul]
  have h_int : Integrable (Function.uncurry fun ω s : ℝ ↦
      ((1 - |s| / N : ℝ) : ℂ) * c s *
        (cexp (I * ↑(t - s) * ↑ω) * cexp (-↑δ * ↑ω ^ 2)))
      (volume.prod (volume.restrict (Set.Ioc (-N) N))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-N) N)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    have h_dom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-δ * p.1 ^ 2))
        (volume.prod (volume.restrict (Set.Ioc (-N) N))) :=
      (integrable_exp_neg_mul_sq hδ).comp_fst (volume.restrict (Set.Ioc (-N) N))
    refine h_dom.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have h_w : Measurable (fun s : ℝ ↦ ((1 - |s| / N : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_abs.div_const N))).measurable
      have h_c : Measurable c := hc_cont.measurable
      have h_e1 : Measurable (fun p : ℝ × ℝ ↦ cexp (I * ↑(t - p.2) * ↑p.1)) :=
        (Complex.continuous_exp.comp (Continuous.mul
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)))
          (Complex.continuous_ofReal.comp continuous_fst))).measurable
      have h_e2 : Measurable (fun ω : ℝ ↦ cexp (-↑δ * ↑ω ^ 2)) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          ((Complex.continuous_ofReal.comp continuous_id).pow 2))).measurable
      exact ((h_w.comp measurable_snd).mul (h_c.comp measurable_snd)).mul
        (h_e1.mul (h_e2.comp measurable_fst))
    · have h_eq_prod :
          (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc (-N) N)) =
          ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            ((Set.univ : Set ℝ) ×ˢ Set.Ioc (-N) N) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [h_eq_prod]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)]
        with ⟨ω, s⟩ hs
      have h_abs : |s| ≤ N := abs_le.mpr ⟨by linarith [hs.2.1], hs.2.2⟩
      have h_w0 : 0 ≤ 1 - |s| / N := by rw [sub_nonneg, div_le_one hN]; exact h_abs
      have h_w1 : 1 - |s| / N ≤ 1 := by linarith [div_nonneg (abs_nonneg s) hN.le]
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h_w0]
      have h_e1 : ‖cexp (I * ↑(t - s) * ↑ω)‖ = 1 := by
        rw [show I * ↑(t - s) * ↑ω = ↑((t - s) * ω) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have h_e2 : ‖cexp (-↑δ * ↑ω ^ 2)‖ = Real.exp (-δ * ω ^ 2) := by
        rw [show (-↑δ * ↑ω ^ 2 : ℂ) = ↑(-δ * ω ^ 2 : ℝ) by push_cast; ring,
          Complex.norm_exp_ofReal]
      rw [h_e1, one_mul, h_e2]
      calc (1 - |s| / N) * ‖c s‖ * Real.exp (-δ * ω ^ 2)
          ≤ 1 * 1 * Real.exp (-δ * ω ^ 2) := by
            gcongr; exact hc_norm s
        _ = Real.exp (-δ * ω ^ 2) := by ring
  rw [integral_integral_swap h_int]
  have h_inner : ∀ s : ℝ,
      (∫ ω : ℝ, ((1 - |s| / N : ℝ) : ℂ) * c s *
          (cexp (I * ↑(t - s) * ↑ω) * cexp (-↑δ * ↑ω ^ 2))) =
        ((1 - |s| / N : ℝ) : ℂ) * c s *
          (√(Real.pi / δ) * cexp (↑(-(t - s) ^ 2 / (4 * δ) : ℝ))) := by
    intro s
    rw [integral_const_mul]
    congr 1
    have h_g := fourierIntegral_gaussian (b := (δ : ℂ)) (by simpa using hδ) (t - s : ℂ)
    simp only [Complex.ofReal_sub] at h_g ⊢
    rw [h_g]
    congr 1
    · rw [show (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) by norm_num, ← Complex.ofReal_div,
        ← Complex.ofReal_cpow (div_pos Real.pi_pos hδ).le, Real.sqrt_eq_rpow]
    · congr 1
      have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      push_cast
      field_simp [hδ_ne]
  have h_swap_inner :
      (2 * (Real.pi : ℂ))⁻¹ * ∫ s in Set.Ioc (-N) N, ∫ ω : ℝ,
        ((1 - |s| / N : ℝ) : ℂ) * c s *
          (cexp (I * ↑(t - s) * ↑ω) * cexp (-↑δ * ↑ω ^ 2)) =
      ∫ s in Set.Ioc (-N) N, ((1 - |s| / N : ℝ) : ℂ) * c s *
        (↑((2 * Real.pi)⁻¹ * √(Real.pi / δ) *
          Real.exp (-(t - s) ^ 2 / (4 * δ))) : ℂ) := by
    simp_rw [h_inner]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [← Complex.ofReal_exp]
    push_cast
    ring
  rw [h_swap_inner]
  have h_whole :
      (∫ s in Set.Ioc (-N) N, ((1 - |s| / N : ℝ) : ℂ) * c s *
        (↑((2 * Real.pi)⁻¹ * √(Real.pi / δ) * Real.exp (-(t - s) ^ 2 / (4 * δ))) : ℂ)) =
      ∫ s : ℝ, ((max (1 - |s| / N) (0 : ℝ) : ℝ) : ℂ) * c s *
        (↑((2 * Real.pi)⁻¹ * √(Real.pi / δ) *
          Real.exp (-(t - s) ^ 2 / (4 * δ))) : ℂ) := by
    have h_eq : ∫ s in Set.Ioc (-N) N, ((1 - |s| / N : ℝ) : ℂ) * c s *
          (↑((2 * Real.pi)⁻¹ * √(Real.pi / δ) *
            Real.exp (-(t - s) ^ 2 / (4 * δ))) : ℂ) =
        ∫ s in Set.Ioc (-N) N, ((max (1 - |s| / N) (0 : ℝ) : ℝ) : ℂ) * c s *
          (↑((2 * Real.pi)⁻¹ * √(Real.pi / δ) *
            Real.exp (-(t - s) ^ 2 / (4 * δ))) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have h_abs : |s| ≤ N := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      have h_ge0 : 0 ≤ 1 - |s| / N := by rw [sub_nonneg, div_le_one hN]; exact h_abs
      simp [max_eq_left h_ge0]
    rw [h_eq]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    have h_abs : N ≤ |s| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
      rcases hs with hs | hs
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have h_le0 : 1 - |s| / N ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hN, one_mul]; exact h_abs
    simp [max_eq_right h_le0]
  rw [h_whole, ← integral_sub_left_eq_self _ volume t]
  simp_rw [sub_sub_cancel]
  have hsqrt_pos : 0 < √δ := Real.sqrt_pos.mpr hδ
  let F : ℝ → ℂ := fun y ↦ ((max (1 - |t - y| / N) (0 : ℝ) : ℝ) : ℂ) * c (t - y) *
    (↑((2 * Real.pi)⁻¹ * √(Real.pi / δ) * Real.exp (-y ^ 2 / (4 * δ))) : ℂ)
  change (∫ y : ℝ, F y) =
    ∫ u : ℝ, ((max (1 - |t - √δ * u| / N) (0 : ℝ) : ℝ) : ℂ) * c (t - √δ * u) *
      (gaussianKernel1 u : ℂ)
  have h_comp := (Measure.integral_comp_mul_left F (√δ)).symm
  rw [abs_of_pos (inv_pos.mpr hsqrt_pos), inv_smul_eq_iff₀ hsqrt_pos.ne'] at h_comp
  rw [h_comp, Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [F, gaussianKernel1]
  have h_sq : -(√δ * u) ^ 2 / (4 * δ) = -(u ^ 2) / 4 := by
    rw [mul_pow, Real.sq_sqrt hδ.le]
    field_simp [hδ.ne']
  have h_sqrt :
      √δ * ((2 * Real.pi)⁻¹ * √(Real.pi / δ)) = (2 * Real.pi)⁻¹ * √Real.pi := by
    rw [Real.sqrt_div Real.pi_pos.le]
    have hsqrt_ne : √δ ≠ 0 := hsqrt_pos.ne'
    field_simp [hsqrt_ne]
  rw [h_sq]
  push_cast
  have h_sqrt_c : (√δ : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * (√(Real.pi / δ) : ℂ)) =
      (2 * (Real.pi : ℂ))⁻¹ * (√Real.pi : ℂ) := by
    exact_mod_cast h_sqrt
  calc (√δ : ℂ) *
        (((max (1 - |t - √δ * u| / N) (0 : ℝ) : ℝ) : ℂ) * c (t - √δ * u) *
        ((2 * (Real.pi : ℂ))⁻¹ * (√(Real.pi / δ) : ℂ) * cexp (-↑u ^ 2 / 4)))
      = ((max (1 - |t - √δ * u| / N) (0 : ℝ) : ℝ) : ℂ) * c (t - √δ * u) *
          ((√δ : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * (√(Real.pi / δ) : ℂ)) *
            cexp (-↑u ^ 2 / 4)) := by ring
    _ = ((max (1 - |t - √δ * u| / N) (0 : ℝ) : ℝ) : ℂ) * c (t - √δ * u) *
          ((2 * (Real.pi : ℂ))⁻¹ * (√Real.pi : ℂ) * cexp (-↑u ^ 2 / 4)) := by
        rw [h_sqrt_c]

private lemma tendsto_integral_gaussian_mul_fejerDensity {c : ℝ → ℂ}
    (hc_cont : Continuous c) (hc_herm : ∀ t : ℝ, c (-t) = star (c t))
    (hc_norm : ∀ t : ℝ, ‖c t‖ ≤ 1) (t : ℝ) :
    Tendsto (fun n : ℕ ↦
        ∫ ω : ℝ, ((Real.exp (-(n + 1 : ℝ)⁻¹ * ω ^ 2) *
          fejerDensity c (n + 1 : ℝ) ω : ℝ) : ℂ) * cexp (I * ↑(ω * t)))
      atTop (𝓝 (c t)) := by
  have h_eq : ∀ n : ℕ,
      (∫ ω : ℝ, ((Real.exp (-(n + 1 : ℝ)⁻¹ * ω ^ 2) *
          fejerDensity c (n + 1 : ℝ) ω : ℝ) : ℂ) * cexp (I * ↑(ω * t))) =
        ∫ u : ℝ,
          ((max (1 - |t - √((n + 1 : ℝ)⁻¹) * u| / (n + 1 : ℝ)) (0 : ℝ) : ℝ) : ℂ) *
          c (t - √((n + 1 : ℝ)⁻¹) * u) * (gaussianKernel1 u : ℂ) := by
    intro n
    exact integral_gaussian_mul_fejerDensity (by positivity) (by positivity)
      hc_cont hc_herm hc_norm t
  simp_rw [h_eq]
  have h_lim : c t = ∫ u : ℝ, c t * (gaussianKernel1 u : ℂ) := by
    have h_g1 : (∫ u : ℝ, (gaussianKernel1 u : ℂ)) = 1 := by
      change (∫ u : ℝ, Complex.ofRealCLM (gaussianKernel1 u)) = 1
      rw [Complex.ofRealCLM.integral_comp_comm gaussianKernel1_integrable,
        integral_gaussianKernel1]
      simp
    rw [integral_const_mul, h_g1, mul_one]
  rw [h_lim]
  refine tendsto_integral_of_dominated_convergence (fun u ↦ gaussianKernel1 u) ?_
    gaussianKernel1_integrable ?_ ?_
  · intro n
    refine Continuous.aestronglyMeasurable ?_
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · refine Complex.continuous_ofReal.comp ?_
      exact (continuous_const.sub ((continuous_abs.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).div_const _)).max
        continuous_const
    · exact hc_cont.comp (continuous_const.sub (continuous_const.mul continuous_id))
    · exact Complex.continuous_ofReal.comp (by unfold gaussianKernel1; fun_prop)
  · intro n
    refine ae_of_all _ fun u ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (gaussianKernel1_nonneg u)]
    have h_w1 : max (1 - |t - √((n + 1 : ℝ)⁻¹) * u| / (n + 1 : ℝ)) 0 ≤ 1 := by
      refine max_le ?_ zero_le_one
      linarith [div_nonneg (abs_nonneg (t - √((n + 1 : ℝ)⁻¹) * u))
        (by positivity : (0 : ℝ) ≤ n + 1)]
    calc max (1 - |t - √((n + 1 : ℝ)⁻¹) * u| / (n + 1 : ℝ)) 0 *
          ‖c (t - √((n + 1 : ℝ)⁻¹) * u)‖ * gaussianKernel1 u
        ≤ 1 * 1 * gaussianKernel1 u :=
          mul_le_mul (mul_le_mul h_w1 (hc_norm _) (norm_nonneg _) zero_le_one)
            le_rfl (gaussianKernel1_nonneg u) (by positivity)
      _ = gaussianKernel1 u := by ring
  · refine ae_of_all _ fun u ↦ ?_
    have h_sqrt : Tendsto (fun n : ℕ ↦ √((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h_arg : Tendsto (fun n : ℕ ↦ t - √((n + 1 : ℝ)⁻¹) * u) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (h_sqrt.mul_const u)
    have h_inv_n : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h_w : Tendsto (fun n : ℕ ↦
        ((max (1 - |t - √((n + 1 : ℝ)⁻¹) * u| / (n + 1 : ℝ)) (0 : ℝ) : ℝ) : ℂ))
        atTop (𝓝 1) := by
      rw [← Complex.ofReal_one]
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      conv_rhs => rw [show (1 : ℝ) = max (1 - |t| * 0) 0 by simp]
      refine Tendsto.max ?_ tendsto_const_nhds
      exact tendsto_const_nhds.sub ((continuous_abs.continuousAt.tendsto.comp h_arg).mul h_inv_n)
    have h_c : Tendsto (fun n : ℕ ↦ c (t - √((n + 1 : ℝ)⁻¹) * u)) atTop (𝓝 (c t)) :=
      hc_cont.continuousAt.tendsto.comp h_arg
    simpa using (h_w.mul h_c).mul_const (gaussianKernel1 u : ℂ)

private lemma bochner_1d_one {c : ℝ → ℂ} (hc_cont : Continuous c) (hc0 : c 0 = 1)
    (hc_herm : ∀ t : ℝ, c (-t) = star (c t))
    (hc_pd : ∀ (s : Finset ℝ) (a : ℝ → ℂ),
      0 ≤ (∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c (y - x)).re) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ t : ℝ, c t = ∫ ω : ℝ, Complex.exp (Complex.I * ↑(ω * t)) ∂μ := by
  have hc_norm : ∀ t : ℝ, ‖c t‖ ≤ 1 := norm_le_one_of_posDef hc0 hc_herm hc_pd
  let w : ℕ → ℝ → ℝ :=
    fun n ω ↦ Real.exp (-(n + 1 : ℝ)⁻¹ * ω ^ 2) * fejerDensity c (n + 1 : ℝ) ω
  have hw_nonneg : ∀ n ω, 0 ≤ w n ω := fun n ω ↦
    mul_nonneg (Real.exp_pos _).le (fejerDensity_nonneg (by positivity) hc_cont hc_pd ω)
  have hw_cont : ∀ n, Continuous (w n) := fun n ↦
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
      (fejerDensity_continuous hc_cont)
  have hw_int : ∀ n, Integrable (w n) volume := fun n ↦ by
    have h_dom : Integrable (fun ω : ℝ ↦ ((n + 1 : ℝ) / Real.pi) *
        Real.exp (-(n + 1 : ℝ)⁻¹ * ω ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    refine h_dom.mono' (hw_cont n).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hw_nonneg n ω)]
    dsimp only [w]
    rw [mul_comm]
    gcongr
    exact fejerDensity_le (by positivity) hc_norm ω
  let M : ℕ → ℝ := fun n ↦ ∫ ω : ℝ, w n ω
  have hM_tendsto : Tendsto M atTop (𝓝 1) := by
    have h0 := tendsto_integral_gaussian_mul_fejerDensity hc_cont hc_herm hc_norm 0
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, hc0] at h0
    have h0' : Tendsto (fun n : ℕ ↦ (M n : ℂ)) atTop (𝓝 1) := by
      have h_eq_fn : (fun n : ℕ ↦ (M n : ℂ)) = fun n : ℕ ↦
          ∫ ω : ℝ, ((Real.exp (-(n + 1 : ℝ)⁻¹ * ω ^ 2) *
            fejerDensity c (n + 1 : ℝ) ω : ℝ) : ℂ) := by
        ext n
        change Complex.ofRealCLM (∫ ω : ℝ, w n ω) = _
        rw [← Complex.ofRealCLM.integral_comp_comm (hw_int n)]
        rfl
      rw [h_eq_fn]
      exact h0
    exact (Complex.continuous_re.continuousAt.tendsto.comp h0').congr (fun n ↦ rfl)
  have hM_ev : ∀ᶠ n in atTop, 0 < M n :=
    hM_tendsto.eventually (Ioi_mem_nhds zero_lt_one)
  rw [eventually_atTop] at hM_ev
  obtain ⟨n₀, hn₀⟩ := hM_ev
  let p : ℕ → Measure ℝ := fun n ↦
    volume.withDensity (fun ω ↦ ENNReal.ofReal ((M (n + n₀))⁻¹ * w (n + n₀) ω))
  have hp_prob : ∀ n, IsProbabilityMeasure (p n) := fun n ↦ by
    refine ⟨?_⟩
    have hM_pos : 0 < M (n + n₀) := hn₀ (n + n₀) (Nat.le_add_left n₀ n)
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hw_int (n + n₀)).const_mul _)
      (ae_of_all _ fun ω ↦ mul_nonneg (inv_nonneg.mpr hM_pos.le) (hw_nonneg _ ω))]
    rw [integral_const_mul, inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]
  let μ_seq : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨p n, hp_prob n⟩
  have h_charFun : ∀ t : ℝ, Tendsto (fun n ↦ charFun (p n) t) atTop (𝓝 (c t)) := by
    intro t
    have h_eq : ∀ n : ℕ, charFun (p n) t =
        ((M (n + n₀) : ℂ)⁻¹) *
          ∫ ω : ℝ, (w (n + n₀) ω : ℂ) * cexp (I * ↑(ω * t)) := by
      intro n
      have hM_pos : 0 < M (n + n₀) := hn₀ (n + n₀) (Nat.le_add_left n₀ n)
      rw [charFun_apply]
      simp only [p]
      rw [integral_withDensity_eq_integral_toReal_smul
        (((hw_cont _).const_mul _).measurable.ennreal_ofReal)
        (ae_of_all _ fun ω ↦ ENNReal.ofReal_lt_top)]
      have h_smul : (fun ω : ℝ ↦
          (ENNReal.ofReal ((M (n + n₀))⁻¹ * w (n + n₀) ω)).toReal •
            cexp (↑⟪ω, t⟫ * I)) =
          fun ω : ℝ ↦
            ((M (n + n₀) : ℂ)⁻¹) * ((w (n + n₀) ω : ℂ) * cexp (I * ↑(ω * t))) := by
        ext ω
        rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hM_pos.le) (hw_nonneg _ ω)),
          Complex.real_smul]
        simp only [inner, RCLike.re_to_real, star_trivial]
        push_cast
        ring
      rw [h_smul, integral_const_mul]
    simp_rw [h_eq]
    have hM_inv : Tendsto (fun n : ℕ ↦ ((M (n + n₀) : ℂ)⁻¹)) atTop (𝓝 1) := by
      rw [← inv_one]
      refine Tendsto.inv₀ ?_ one_ne_zero
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hM_tendsto.comp (tendsto_add_atTop_nat n₀)))
    have h_int_t := (tendsto_integral_gaussian_mul_fejerDensity hc_cont hc_herm hc_norm t).comp
      (tendsto_add_atTop_nat n₀)
    have h_int_t' : Tendsto (fun n : ℕ ↦
        ∫ ω : ℝ, (w (n + n₀) ω : ℂ) * cexp (I * ↑(ω * t))) atTop (𝓝 (c t)) := by
      have h_eq_fn :
          (fun n : ℕ ↦ ∫ ω : ℝ, (w (n + n₀) ω : ℂ) * cexp (I * ↑(ω * t))) =
          fun n : ℕ ↦ ∫ ω : ℝ, ((Real.exp (-(↑(n + n₀) + 1 : ℝ)⁻¹ * ω ^ 2) *
            fejerDensity c (↑(n + n₀) + 1 : ℝ) ω : ℝ) : ℂ) * cexp (I * ↑(ω * t)) := by
        ext n; simp [w]
      rw [h_eq_fn]
      exact h_int_t
    simpa using hM_inv.mul h_int_t'
  have h_tight : IsTightMeasureSet (Set.range p) :=
    isTightMeasureSet_of_tendsto_charFun hc_cont.continuousAt h_charFun
  have h_compact : IsCompact (closure (Set.range μ_seq)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    have h_range :
        {x : Measure ℝ | ∃ μ ∈ Set.range μ_seq, (μ : Measure ℝ) = x} = Set.range p := by
      ext x
      constructor
      · rintro ⟨μ, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩; exact ⟨μ_seq n, ⟨n, rfl⟩, rfl⟩
    rw [h_range]
    exact h_tight
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨μ, -, hμ_tendsto⟩ := h_compact.ultrafilter_le_nhds (U.map μ_seq)
    (Filter.tendsto_principal.mpr
      (Filter.Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩))
  refine ⟨(μ : Measure ℝ), μ.prop, fun t ↦ ?_⟩
  have h_lim_U : Tendsto (fun n ↦ charFun (p n) t) U (𝓝 (charFun (μ : Measure ℝ) t)) := by
    have h_all := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ_tendsto
      (BoundedContinuousFunction.innerProbChar t)
    simp_rw [← charFun_eq_integral_innerProbChar] at h_all
    exact h_all
  have h_lim_c : Tendsto (fun n ↦ charFun (p n) t) U (𝓝 (c t)) :=
    (h_charFun t).mono_left hU
  have h_eq_cf : charFun (μ : Measure ℝ) t = c t := tendsto_nhds_unique h_lim_U h_lim_c
  rw [← h_eq_cf, charFun_apply]
  congr 1; ext ω
  simp only [inner, RCLike.re_to_real, star_trivial, mul_comm t ω]
  rw [mul_comm (↑(ω * t) : ℂ) I]

/-- **1D Bochner's Theorem** on `ℝ`: every continuous Hermitian positive-definite function
`c : ℝ → ℂ` with `0 ≤ (c 0).re` and `(c 0).im = 0` is the Fourier transform of a finite
Borel measure `μ` on `ℝ` with `μ Set.univ = ENNReal.ofReal (c 0).re`. -/
theorem bochner_1d {c : ℝ → ℂ} (hc_cont : Continuous c)
    (hc0_re : 0 ≤ (c 0).re) (hc0_im : (c 0).im = 0)
    (hc_herm : ∀ t : ℝ, c (-t) = star (c t))
    (hc_pd : ∀ (s : Finset ℝ) (a : ℝ → ℂ),
      0 ≤ (∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c (y - x)).re) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Set.univ = ENNReal.ofReal (c 0).re ∧
      ∀ t : ℝ, c t = ∫ ω : ℝ, Complex.exp (Complex.I * ↑(ω * t)) ∂μ := by
  by_cases h0 : (c 0).re = 0
  · have hc0 : c 0 = 0 := Complex.ext h0 hc0_im
    have hc_zero : ∀ t : ℝ, c t = 0 := by
      intro t
      by_cases ht : t = 0
      · simp [ht, hc0]
      by_cases hct : c t = 0
      · exact hct
      exfalso
      have hne : (0 : ℝ) ≠ t := Ne.symm ht
      let a : ℝ → ℂ := fun x ↦ if x = 0 then 1 else -star (c t)
      have h := hc_pd {0, t} a
      simp only [Finset.sum_pair hne, a, ite_true, ite_eq_right ht, sub_self, sub_zero, zero_sub,
        neg_zero, hc0, star_one, one_mul, mul_one, mul_zero, zero_add, add_zero] at h
      have h_cross : -star (c t) * c t + star (-star (c t)) * c (-t) =
          (-(2 * ‖c t‖ ^ 2 : ℝ) : ℂ) := by
        rw [hc_herm t, Complex.star_def, map_neg, starRingEnd_self_apply]
        have h1 : (starRingEnd ℂ) (c t) * c t = (‖c t‖ ^ 2 : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        have h2 : c t * (starRingEnd ℂ) (c t) = (‖c t‖ ^ 2 : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        calc -(starRingEnd ℂ) (c t) * c t + -c t * (starRingEnd ℂ) (c t)
            = -((starRingEnd ℂ) (c t) * c t + c t * (starRingEnd ℂ) (c t)) := by ring
          _ = -((‖c t‖ ^ 2 : ℂ) + (‖c t‖ ^ 2 : ℂ)) := by rw [h1, h2]
          _ = (-(2 * ‖c t‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h_cross, Complex.neg_re, Complex.ofReal_re] at h
      have h_pos : 0 < ‖c t‖ := norm_pos_iff.mpr hct
      nlinarith [sq_pos_of_pos h_pos]
    refine ⟨0, inferInstance, by simp [h0], fun t ↦ by simp [hc_zero t]⟩
  · have h0_pos : 0 < (c 0).re := lt_of_le_of_ne hc0_re (Ne.symm h0)
    let r : ℝ := (c 0).re
    let c' : ℝ → ℂ := fun t ↦ (r⁻¹ : ℂ) * c t
    have hc'_cont : Continuous c' := continuous_const.mul hc_cont
    have hc'0 : c' 0 = 1 := by
      have hc0_eq : c 0 = (r : ℂ) := Complex.ext rfl hc0_im
      rw [show c' 0 = (r⁻¹ : ℂ) * c 0 by rfl, hc0_eq, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, inv_mul_cancel₀ h0_pos.ne', Complex.ofReal_one]
    have hc'_herm : ∀ t : ℝ, c' (-t) = star (c' t) := fun t ↦ by
      simp only [c', hc_herm t, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
    have hc'_pd : ∀ (s : Finset ℝ) (a : ℝ → ℂ),
        0 ≤ (∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c' (y - x)).re := by
      intro s a
      have h_eq : (∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c' (y - x)) =
          (r⁻¹ : ℂ) * ∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c (y - x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [c']; ring
      rw [h_eq, show (r⁻¹ : ℂ) = ((r⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr h0_pos.le) (hc_pd s a)
    obtain ⟨μ', hμ'_prob, hμ'_cf⟩ := bochner_1d_one hc'_cont hc'0 hc'_herm hc'_pd
    refine ⟨ENNReal.ofReal r • μ', ⟨by simp [measure_univ]⟩, ?_, fun t ↦ ?_⟩
    · simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; rfl
    · have h_cf := hμ'_cf t
      have h_c : c t = (r : ℂ) * c' t := by
        simp only [c']
        rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ h0_pos.ne', Complex.ofReal_one, one_mul]
      rw [h_c, h_cf, integral_smul_measure, ENNReal.toReal_ofReal h0_pos.le,
        Complex.real_smul]

/-- **1D Bochner's Theorem** (complex positive-definite formulation): if `c : ℝ → ℂ` is
continuous and `∑ x, ∑ y, star (a x) * a y * c (y - x)` is real and non-negative for all
finite `s` and `a`, then `c` is the Fourier transform of a finite Borel measure `μ` on `ℝ`
with `μ Set.univ = ENNReal.ofReal (c 0).re`. -/
theorem bochner_1d_of_im_zero {c : ℝ → ℂ} (hc_cont : Continuous c)
    (hc_pd : ∀ (s : Finset ℝ) (a : ℝ → ℂ),
      (∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c (y - x)).im = 0 ∧
      0 ≤ (∑ x ∈ s, ∑ y ∈ s, star (a x) * a y * c (y - x)).re) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Set.univ = ENNReal.ofReal (c 0).re ∧
      ∀ t : ℝ, c t = ∫ ω : ℝ, Complex.exp (Complex.I * ↑(ω * t)) ∂μ := by
  have hc0_im : (c 0).im = 0 := by
    have h0 := (hc_pd {0} (fun _ ↦ 1)).1
    simpa using h0
  have hc0_re : 0 ≤ (c 0).re := by
    have h0 := (hc_pd {0} (fun _ ↦ 1)).2
    simpa using h0
  exact bochner_1d hc_cont hc0_re hc0_im
    (herm_of_posDef_im_zero (fun s a ↦ (hc_pd s a).1)) (fun s a ↦ (hc_pd s a).2)

end Erdos706.Ws38
