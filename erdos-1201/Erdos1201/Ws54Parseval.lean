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

public import Erdos1201.Defs

/-!
# WS54 Multiplicative Parseval / Short-Interval Variance Reduction

This module establishes the multiplicative short-interval variance reduction on `ℝ` via
Plancherel's theorem, reducing the `L²` short-interval discrepancy of a weighted sequence
`c : ℕ → ℝ` over `[X, 2X]` to a mean-square integral of the corresponding Dirichlet polynomial
`dirPolyReal c X t`, together with small-`t` and large-`t` tail bounds (conditional on a
mean-value theorem hypothesis) and a cardinality bridge lemma for bad dyadic integers.
-/

@[expose] public section

open MeasureTheory Filter Set Finset Real
open scoped Topology FourierTransform ComplexInnerProductSpace SchwartzMap ENNReal

namespace Erdos1201.Ws54

/-! ### Public Definitions -/

/-- Multiplicative short-interval average of `c : ℕ → ℝ` over `n ∈ (x, x * exp δ] ∩ [X, 4X]`. -/
noncomputable def multAvg (c : ℕ → ℝ) (X : ℕ) (δ x : ℝ) : ℝ :=
  open scoped Classical in
  (1 / δ) * ∑ n ∈ (Finset.Icc X (4 * X)).filter
      (fun (n : ℕ) ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ),
    c n / (n : ℝ)

/-- Dirichlet polynomial `∑_{n ∈ Icc X (4X)} (c n / n) * n^{-it}`. -/
noncomputable def dirPolyReal (c : ℕ → ℝ) (X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc X (4 * X), ((c n / (n : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))

/-! ### Plancherel Identity for `L¹ ∩ L²` Functions -/

private lemma plancherel_L1_L2 {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hFf2 : MemLp (𝓕 f) 2 volume) :
    ∫ u : ℝ, ‖f u‖ ^ 2 = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let fL2 : Lp ℂ 2 volume := hf2.toLp f
  let F1 : Lp ℂ 2 volume := 𝓕 fL2
  let F2 : Lp ℂ 2 volume := hFf2.toLp (𝓕 f)
  have hF_eq : F1 = F2 := by
    have hker : F1 - F2 ∈ (Lp.toTemperedDistributionCLM ℂ volume 2).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      simp only [Lp.toTemperedDistributionCLM_apply]
      change ((𝓕 fL2 : Lp ℂ 2 volume) : 𝓢'(ℝ, ℂ)) = (F2 : 𝓢'(ℝ, ℂ))
      rw [← Lp.fourier_toTemperedDistribution_eq]
      ext g
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply]
      have h1 : ∫ x : ℝ, (𝓕 g) x • fL2 x = ∫ x : ℝ, (𝓕 (g : ℝ → ℂ)) x • f x := by
        apply integral_congr_ae
        filter_upwards [hf2.coeFn_toLp] with x hx
        rw [hx, SchwartzMap.fourier_coe]
      have h2 : ∫ x : ℝ, g x • F2 x = ∫ x : ℝ, g x • (𝓕 f) x := by
        apply integral_congr_ae
        filter_upwards [hFf2.coeFn_toLp] with x hx
        rw [hx]
      rw [h1, h2]
      have hflip : (innerₗ ℝ).flip = innerₗ ℝ :=
        LinearMap.ext₂ fun x y ↦ by simp [mul_comm]
      have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (g.integrable (μ := volume)) hf1
      rw [hflip] at hswap
      exact hswap
    rw [Lp.ker_toTemperedDistributionCLM_eq_bot] at hker
    exact sub_eq_zero.mp hker
  have hinner : ⟪F2, F2⟫ = ⟪fL2, fL2⟫ := by
    rw [← hF_eq]
    exact Lp.inner_fourier_eq fL2 fL2
  have h_re : RCLike.re ⟪fL2, fL2⟫ = RCLike.re ⟪F2, F2⟫ := congrArg RCLike.re hinner.symm
  have hL : RCLike.re ⟪fL2, fL2⟫ = ∫ u : ℝ, ‖f u‖ ^ 2 := by
    rw [L2.inner_def]
    have heq : (fun u : ℝ ↦ ⟪fL2 u, fL2 u⟫) =ᵐ[volume]
        (fun u : ℝ ↦ Complex.ofRealLI (‖f u‖ ^ 2)) := by
      filter_upwards [hf2.coeFn_toLp] with u hu
      rw [hu, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofRealLI_apply]
    rw [integral_congr_ae heq, Complex.ofRealLI.integral_comp_comm]
    simp [Complex.ofRealLI_apply]
  have hR : RCLike.re ⟪F2, F2⟫ = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    rw [L2.inner_def]
    have heq : (fun ξ : ℝ ↦ ⟪F2 ξ, F2 ξ⟫) =ᵐ[volume]
        (fun ξ : ℝ ↦ Complex.ofRealLI (‖𝓕 f ξ‖ ^ 2)) := by
      filter_upwards [hFf2.coeFn_toLp] with ξ hξ
      rw [hξ, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofRealLI_apply]
    rw [integral_congr_ae heq, Complex.ofRealLI.integral_comp_comm]
    simp [Complex.ofRealLI_apply]
  linarith

/-! ### Kernel Definition and Elementary Bounds -/

/-- The Fourier multiplier kernel `(e^{i t δ} - 1) / (i t δ)`. -/
private noncomputable def parsevalKernel (δ t : ℝ) : ℂ :=
  (Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ)) - 1) / ((t : ℂ) * Complex.I * (δ : ℂ))

private lemma parsevalKernel_eq_integral {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0) :
    parsevalKernel δ t = ∫ s in (0 : ℝ)..1, Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ) * (s : ℂ)) := by
  let z : ℂ := (t : ℂ) * Complex.I * (δ : ℂ)
  have hz : z ≠ 0 := by
    simp [z, ht, Complex.I_ne_zero, hδ.ne']
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) / z)
        (Complex.exp (z * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ z * (x : ℂ)) z s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)))
        (Complex.exp (z * (s : ℂ)) * z) s := h1.cexp
    simpa [mul_div_cancel_right₀ _ hz] using h2.div_const z
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [parsevalKernel, z, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, sub_div]

private lemma norm_exp_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((u : ℂ) * Complex.I) * Complex.I) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
    exact h1.cexp
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) * Complex.I) volume 0 x :=
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at heq
  rw [← heq]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) x,
      ‖Complex.exp ((u : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := by
    intro u _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma norm_parsevalKernel_le_one {δ t : ℝ} (hδ : 0 < δ) :
    ‖parsevalKernel δ t‖ ≤ 1 := by
  by_cases ht : t = 0
  · simp [parsevalKernel, ht]
  · rw [parsevalKernel_eq_integral hδ ht]
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ) * (s : ℂ))‖ ≤ (1 : ℝ) := by
      intro s _
      have harg : (t : ℂ) * Complex.I * (δ : ℂ) * (s : ℂ) = ((t * δ * s : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma norm_parsevalKernel_sub_one_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0) :
    ‖parsevalKernel δ t - 1‖ ≤ |t| * δ / 2 := by
  rw [parsevalKernel_eq_integral hδ ht]
  have hone : (1 : ℂ) = ∫ _s in (0 : ℝ)..1, (1 : ℂ) := by simp
  rw [hone, ← intervalIntegral.integral_sub]
  · have hle : ‖∫ s in (0 : ℝ)..1, (Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ) * (s : ℂ)) - 1)‖ ≤
        ∫ s in (0 : ℝ)..1, (|t| * δ * s) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_
      · exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
      · exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
      · intro s hs
        have harg : (t : ℂ) * Complex.I * (δ : ℂ) * (s : ℂ) =
            ((t * δ * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg]
        calc
          ‖Complex.exp (((t * δ * s : ℝ) : ℂ) * Complex.I) - 1‖
              ≤ |t * δ * s| := norm_exp_mul_I_sub_one_le (t * δ * s)
          _ = |t| * |δ| * |s| := by rw [abs_mul, abs_mul]
          _ = |t| * δ * s := by rw [abs_of_pos hδ, abs_of_nonneg hs.1]
    have hcalc : ∫ s in (0 : ℝ)..1, (|t| * δ * s) = |t| * δ / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    linarith
  · exact Continuous.intervalIntegrable (by fun_prop) 0 1
  · exact intervalIntegrable_const

private lemma norm_parsevalKernel_le_div {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0) :
    ‖parsevalKernel δ t‖ ≤ 2 / (|t| * δ) := by
  rw [parsevalKernel, norm_div]
  have hnum : ‖Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ)) - 1‖ ≤ 2 := by
    have harg : (t : ℂ) * Complex.I * (δ : ℂ) = ((t * δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    calc
      ‖Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ)) - 1‖
          ≤ ‖Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [harg, Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have hden : ‖(t : ℂ) * Complex.I * (δ : ℂ)‖ = |t| * δ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (by positivity)

private lemma norm_parsevalKernel_diff_small {δ₁ δ₂ t : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) :
    ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ |t| * δ₂ := by
  by_cases ht : t = 0
  · simp [parsevalKernel, ht]
  · have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ₁₂
    calc
      ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖
          = ‖(parsevalKernel δ₁ t - 1) - (parsevalKernel δ₂ t - 1)‖ := by ring_nf
      _ ≤ ‖parsevalKernel δ₁ t - 1‖ + ‖parsevalKernel δ₂ t - 1‖ := norm_sub_le _ _
      _ ≤ |t| * δ₁ / 2 + |t| * δ₂ / 2 :=
        add_le_add (norm_parsevalKernel_sub_one_le hδ₁ ht) (norm_parsevalKernel_sub_one_le hδ₂ ht)
      _ ≤ |t| * δ₂ / 2 + |t| * δ₂ / 2 := by gcongr
      _ = |t| * δ₂ := by ring

private lemma norm_parsevalKernel_diff_medium {δ₁ δ₂ t : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ 2 := by
  calc
    ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖
        ≤ ‖parsevalKernel δ₁ t‖ + ‖parsevalKernel δ₂ t‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_parsevalKernel_le_one hδ₁) (norm_parsevalKernel_le_one hδ₂)
    _ = 2 := by norm_num

private lemma norm_parsevalKernel_diff_large {δ₁ δ₂ t : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (ht : t ≠ 0) :
    ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ 4 / (|t| * δ₁) := by
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ₁₂
  calc
    ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖
        ≤ ‖parsevalKernel δ₁ t‖ + ‖parsevalKernel δ₂ t‖ := norm_sub_le _ _
    _ ≤ 2 / (|t| * δ₁) + 2 / (|t| * δ₂) :=
      add_le_add (norm_parsevalKernel_le_div hδ₁ ht) (norm_parsevalKernel_le_div hδ₂ ht)
    _ ≤ 2 / (|t| * δ₁) + 2 / (|t| * δ₁) := by
      gcongr
    _ = 4 / (|t| * δ₁) := by ring

/-! ### Fourier Transform of `multAvg` -/

private lemma mem_Ico_log_iff {n : ℕ} (hn : 0 < n) (δ u : ℝ) :
    (Real.exp u < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp u * Real.exp δ) ↔
      u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h2' : (n : ℝ) ≤ Real.exp (u + δ) := by rwa [Real.exp_add]
      have hlog := Real.log_le_log hn' h2'
      rw [Real.log_exp] at hlog
      linarith
    · have hlog := Real.log_lt_log (Real.exp_pos u) h1
      rwa [Real.log_exp] at hlog
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hexp := Real.exp_lt_exp.mpr h2
      rwa [Real.exp_log hn'] at hexp
    · have hexp := Real.exp_le_exp.mpr (show Real.log (n : ℝ) ≤ u + δ by linarith)
      rwa [Real.exp_log hn', Real.exp_add] at hexp

private lemma multAvg_exp_eq_sum_indicator (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X) (δ u : ℝ) :
    multAvg c X δ (Real.exp u) =
      ∑ n ∈ Finset.Icc X (4 * X),
        ((c n / (n : ℝ)) * (1 / δ)) *
          (Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) u := by
  open scoped Classical in
  unfold multAvg
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.zero_lt_one) (le_trans hX (Finset.mem_Icc.mp hn).1)
  simp_rw [mem_Ico_log_iff hnpos δ u]
  by_cases hu : u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))
  · simp [hu, mul_comm]
  · simp [hu]

private lemma multAvg_exp_integrable (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X) (δ : ℝ) :
    Integrable (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) volume := by
  have heq : (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) =
      fun u : ℝ ↦ ∑ n ∈ Finset.Icc X (4 * X),
        ((((c n / (n : ℝ)) * (1 / δ) : ℝ) : ℂ)) *
          (Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator (fun _ ↦ (1 : ℂ)) u := by
    ext u
    rw [multAvg_exp_eq_sum_indicator c hX δ u]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hu : u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ)) <;> simp [hu]
  rw [heq]
  refine integrable_finsetSum _ fun n _ ↦ ?_
  refine Integrable.const_mul ?_ _
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp)

private lemma multAvg_exp_memLp_two (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X) (δ : ℝ) :
    MemLp (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) 2 volume := by
  have heq : (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) =
      fun u : ℝ ↦ ∑ n ∈ Finset.Icc X (4 * X),
        ((((c n / (n : ℝ)) * (1 / δ) : ℝ) : ℂ)) *
          (Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator (fun _ ↦ (1 : ℂ)) u := by
    ext u
    rw [multAvg_exp_eq_sum_indicator c hX δ u]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hu : u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ)) <;> simp [hu]
  rw [heq]
  refine memLp_finsetSum _ fun n _ ↦ ?_
  refine MemLp.const_mul ?_ _
  exact (memLp_indicator_const 2 measurableSet_Ico (1 : ℂ) (Or.inr (by simp)))

private lemma fourier_indicator_Ico_div (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    (1 / (δ : ℂ)) * 𝓕 ((Set.Ico (a - δ) a).indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ =
      if ξ = 0 then (1 : ℂ)
      else parsevalKernel δ (2 * Real.pi * ξ) *
        Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * (a : ℂ)) := by
  rw [Real.fourier_eq']
  have h_ind : (fun v : ℝ ↦
      Complex.exp (((-2 * Real.pi * inner ℝ v ξ : ℝ) : ℂ) * Complex.I) •
        (Set.Ico (a - δ) a).indicator (fun _ : ℝ ↦ (1 : ℂ)) v) =
      (Set.Ico (a - δ) a).indicator
        (fun v : ℝ ↦ Complex.exp (((-2 * Real.pi * (v * ξ) : ℝ) : ℂ) * Complex.I)) := by
    ext v
    by_cases hv : v ∈ Set.Ico (a - δ) a
    · simp [hv, mul_comm]
    · simp [hv]
  rw [h_ind, integral_indicator measurableSet_Ico, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a - δ ≤ a)]
  by_cases hξ : ξ = 0
  · subst hξ
    simp [hδ.ne']
  · simp only [ite_eq_right hξ]
    let t : ℝ := 2 * Real.pi * ξ
    have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ
    have hti : (t : ℂ) * Complex.I ≠ 0 := by
      simp [ht, Complex.I_ne_zero]
    have hderiv : ∀ v ∈ Set.uIcc (a - δ) a,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I * (x : ℂ)) / (-(t : ℂ) * Complex.I))
          (Complex.exp (-(t : ℂ) * Complex.I * (v : ℂ))) v := by
      intro v _
      have h1 : HasDerivAt (fun x : ℝ ↦ -(t : ℂ) * Complex.I * (x : ℂ))
          (-(t : ℂ) * Complex.I) v := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-(t : ℂ) * Complex.I)
      have h2 := h1.cexp
      simpa [mul_div_cancel_right₀ _ hti] using h2.div_const (-(t : ℂ) * Complex.I)
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I * (x : ℂ))) volume (a - δ) a :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hfun : (fun v : ℝ ↦ Complex.exp (((-2 * Real.pi * (v * ξ) : ℝ) : ℂ) * Complex.I)) =
        fun v : ℝ ↦ Complex.exp (-(t : ℂ) * Complex.I * (v : ℂ)) := by
      ext v
      congr 1
      simp only [t]
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_split : Complex.exp (-(t : ℂ) * Complex.I * ((a - δ : ℝ) : ℂ)) =
        Complex.exp (-(t : ℂ) * Complex.I * (a : ℂ)) * Complex.exp ((t : ℂ) * Complex.I * (δ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_split]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have htic : (t : ℂ) * Complex.I ≠ 0 := by simp [ht, Complex.I_ne_zero]
    simp only [parsevalKernel, t]
    field_simp [hδc, htic]
    ring

private lemma fourier_multAvg_exp (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X) {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) ξ =
      (if ξ = 0 then (1 : ℂ) else parsevalKernel δ (2 * Real.pi * ξ)) *
        dirPolyReal c X (2 * Real.pi * ξ) := by
  have heq : (fun u : ℝ ↦ ((multAvg c X δ (Real.exp u) : ℝ) : ℂ)) =
      fun u : ℝ ↦ ∑ n ∈ Finset.Icc X (4 * X),
        (((c n / (n : ℝ) : ℝ) : ℂ) * (1 / (δ : ℂ))) *
          (Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator (fun _ ↦ (1 : ℂ)) u := by
    ext u
    rw [multAvg_exp_eq_sum_indicator c hX δ u]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hu : u ∈ Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ)) <;> simp [hu]
  rw [heq, Real.fourier_eq]
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum]
  · simp only [dirPolyReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hterm : ∫ v : ℝ,
        𝐞 (-inner ℝ v ξ) •
          ((((c n / (n : ℝ) : ℝ) : ℂ) * (1 / (δ : ℂ))) *
            (Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator (fun _ ↦ (1 : ℂ)) v) =
        ((c n / (n : ℝ) : ℝ) : ℂ) *
          ((1 / (δ : ℂ)) * 𝓕 ((Set.Ico (Real.log (n : ℝ) - δ) (Real.log (n : ℝ))).indicator
            (fun _ : ℝ ↦ (1 : ℂ))) ξ) := by
      rw [Real.fourier_eq, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    rw [hterm, fourier_indicator_Ico_div (Real.log (n : ℝ)) hδ ξ]
    by_cases hξ : ξ = 0
    · simp [hξ]
    · simp only [ite_eq_right hξ]
      ring
  · intro n _
    refine (Real.fourierIntegral_convergent_iff ξ).mpr ?_
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp)

private lemma fourier_multAvg_diff (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) ξ =
      (parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)) *
        dirPolyReal c X (2 * Real.pi * ξ) := by
  have hsub : (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) =
      (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) -
      (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) := by
    ext u; simp
  rw [hsub, Real.fourier_eq]
  simp_rw [Pi.sub_apply, smul_sub]
  rw [integral_sub]
  · change 𝓕 (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) ξ -
      𝓕 (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) ξ = _
    rw [fourier_multAvg_exp c hX hδ₁ ξ, fourier_multAvg_exp c hX hδ₂ ξ]
    by_cases hξ : ξ = 0
    · simp [hξ, parsevalKernel]
    · simp only [ite_eq_right hξ]
      ring
  · exact (Real.fourierIntegral_convergent_iff ξ).mpr (multAvg_exp_integrable c hX δ₁)
  · exact (Real.fourierIntegral_convergent_iff ξ).mpr (multAvg_exp_integrable c hX δ₂)

private lemma memLp_two_fourier_multAvg_diff (c : ℕ → ℝ) {X : ℕ} (hX : 1 ≤ X)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    MemLp (𝓕 (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)))
      2 volume := by
  let f : ℝ → ℂ := fun u ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)
  have hf_eq : f = (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) -
      (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) := by
    ext u; simp [f]
  have hf1 : Integrable f volume := by
    rw [hf_eq]
    exact (multAvg_exp_integrable c hX δ₁).sub (multAvg_exp_integrable c hX δ₂)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  let M : ℝ := ∑ n ∈ Finset.Icc X (4 * X), |c n / (n : ℝ)|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hD_le : ∀ t : ℝ, ‖dirPolyReal c X t‖ ≤ M := by
    intro t
    calc
      ‖dirPolyReal c X t‖
          ≤ ∑ n ∈ Finset.Icc X (4 * X),
              ‖((c n / (n : ℝ) : ℝ) : ℂ) *
                Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ = M := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have harg : -(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) =
            ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
  let C : ℝ := max (2 * M) ((2 / (2 * Real.pi * δ₁) + 2 / (2 * Real.pi * δ₂)) * M)
  have hC_nonneg : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  -- Bound `‖𝓕 f ξ‖ ^ 2` by `C^2` on `|ξ| ≤ 1` and `C^2 / ξ^2` on `|ξ| > 1`
  have hbound : ∀ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 ≤
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ C ^ 2) ξ +
      (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun x ↦ C ^ 2 * x ^ (-2 : ℝ)) ξ := by
    intro ξ
    have hFf := fourier_multAvg_diff c hX hδ₁ hδ₂ ξ
    by_cases hξ : ξ ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_notMem (by simp [hξ]), add_zero]
      have h1 : ‖𝓕 f ξ‖ ≤ C := by
        rw [hFf, norm_mul]
        calc
          ‖parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)‖ *
              ‖dirPolyReal c X (2 * Real.pi * ξ)‖
              ≤ 2 * M := mul_le_mul (norm_parsevalKernel_diff_medium hδ₁ hδ₂) (hD_le _)
                (norm_nonneg _) (by norm_num)
          _ ≤ C := le_max_left _ _
      nlinarith [norm_nonneg (𝓕 f ξ)]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_mem hξ, zero_add]
      have hξ_ne : ξ ≠ 0 := by
        intro h0; subst h0; exact hξ ⟨by norm_num, by norm_num⟩
      have ht_ne : 2 * Real.pi * ξ ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ_ne
      have habs_t : |2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : ‖𝓕 f ξ‖ ≤ C / |ξ| := by
        rw [hFf, norm_mul]
        have hk : ‖parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)‖ ≤
            (2 / (2 * Real.pi * δ₁) + 2 / (2 * Real.pi * δ₂)) / |ξ| := by
          calc
            ‖parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)‖
                ≤ ‖parsevalKernel δ₁ (2 * Real.pi * ξ)‖ +
                  ‖parsevalKernel δ₂ (2 * Real.pi * ξ)‖ := norm_sub_le _ _
            _ ≤ 2 / (|2 * Real.pi * ξ| * δ₁) + 2 / (|2 * Real.pi * ξ| * δ₂) :=
              add_le_add (norm_parsevalKernel_le_div hδ₁ ht_ne)
                (norm_parsevalKernel_le_div hδ₂ ht_ne)
            _ = (2 / (2 * Real.pi * δ₁) + 2 / (2 * Real.pi * δ₂)) / |ξ| := by
              rw [habs_t]; ring
        calc
          ‖parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)‖ *
              ‖dirPolyReal c X (2 * Real.pi * ξ)‖
              ≤ ((2 / (2 * Real.pi * δ₁) + 2 / (2 * Real.pi * δ₂)) / |ξ|) * M :=
                mul_le_mul hk (hD_le _) (norm_nonneg _) (by positivity)
          _ = ((2 / (2 * Real.pi * δ₁) + 2 / (2 * Real.pi * δ₂)) * M) / |ξ| := by ring
          _ ≤ C / |ξ| := div_le_div_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      have hsq : ‖𝓕 f ξ‖ ^ 2 ≤ (C / |ξ|) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hpow : (C / |ξ|) ^ 2 = C ^ 2 * ξ ^ (-2 : ℝ) := by
        rw [div_pow, sq_abs]
        have : ξ ^ (-2 : ℝ) = (ξ ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
            zpow_two, sq]
        rw [this, div_eq_mul_inv]
      linarith
  have hint_dom : Integrable
      (fun ξ : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ C ^ 2) ξ +
        (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun x ↦ C ^ 2 * x ^ (-2 : ℝ)) ξ) volume := by
    refine Integrable.add ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by simp)
    · rw [integrable_indicator_iff measurableSet_Icc.compl]
      have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          not_and_or, not_le]
      rw [hcompl]
      refine IntegrableOn.union ?_ ?_
      · have hpos : IntegrableOn (fun x : ℝ ↦ C ^ 2 * x ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (C ^ 2)
        have hneg := hpos.comp_neg
        rw [Set.neg_Ioi] at hneg
        refine hneg.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
        have hx2 : (-x) ^ (-2 : ℝ) = x ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast,
            zpow_neg, zpow_neg, zpow_two, zpow_two]
          ring
        dsimp only
        rw [hx2]
      · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (C ^ 2)
  have hint_sq : Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
    Integrable.mono' hint_dom (by fun_prop) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound ξ)
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint_sq

/-! ### Theorem 1: Multiplicative Parseval Inequality -/

/-- Exact Plancherel/Parseval inequality on `ℝ` for `multAvg c X δ₁ - multAvg c X δ₂`. -/
theorem parseval_multAvg_diff (c : ℕ → ℝ) (X : ℕ) (δ₁ δ₂ : ℝ)
    (hX : 4 ≤ X) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
      (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 ≤
    (1 / (2 * Real.pi)) *
      ∫ t : ℝ, ‖((Complex.exp ((t : ℂ) * Complex.I * (δ₁ : ℂ)) - 1) / ((t : ℂ) * Complex.I * (δ₁ : ℂ)) -
        (Complex.exp ((t : ℂ) * Complex.I * (δ₂ : ℂ)) - 1) / ((t : ℂ) * Complex.I * (δ₂ : ℂ))) *
        dirPolyReal c X t‖ ^ 2 := by
  have hX1 : 1 ≤ X := by omega
  let f : ℝ → ℂ := fun u ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)
  have hf_eq : f = (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) -
      (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) := by
    ext u; simp [f]
  have hf1 : Integrable f volume := by
    rw [hf_eq]
    exact (multAvg_exp_integrable c hX1 δ₁).sub (multAvg_exp_integrable c hX1 δ₂)
  have hf2 : MemLp f 2 volume := by
    rw [hf_eq]
    exact (multAvg_exp_memLp_two c hX1 δ₁).sub (multAvg_exp_memLp_two c hX1 δ₂)
  have hFf2 : MemLp (𝓕 f) 2 volume := memLp_two_fourier_multAvg_diff c hX1 hδ₁ hδ₂
  have hPlanch : ∫ u : ℝ, ‖f u‖ ^ 2 = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 :=
    plancherel_L1_L2 hf1 hf2 hFf2
  have hlog_le : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_le_log (by positivity)
    linarith [show (0 : ℝ) < (X : ℝ) by positivity]
  have hf_norm_sq : ∀ u : ℝ, ‖f u‖ ^ 2 = (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 := by
    intro u
    simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint_f_sq : Integrable (fun u : ℝ ↦ ‖f u‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2
  have hLHS : ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
      (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 ≤
      ∫ u : ℝ, ‖f u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hlog_le]
    simp_rw [← hf_norm_sq]
    exact setIntegral_le_integral hint_f_sq (ae_of_all _ fun u ↦ sq_nonneg _)
  have hRHS : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 =
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ^ 2 := by
    have hfun : (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) =
        fun ξ : ℝ ↦ ‖(parsevalKernel δ₁ (2 * Real.pi * ξ) - parsevalKernel δ₂ (2 * Real.pi * ξ)) *
          dirPolyReal c X (2 * Real.pi * ξ)‖ ^ 2 := by
      ext ξ
      rw [fourier_multAvg_diff c hX1 hδ₁ hδ₂ ξ]
    rw [hfun]
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ^ 2)
      (2 * Real.pi)
    rw [hcomp, smul_eq_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), one_div]
  calc
    ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
        (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2
        ≤ ∫ u : ℝ, ‖f u‖ ^ 2 := hLHS
    _ = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := hPlanch
    _ = (1 / (2 * Real.pi)) *
          ∫ t : ℝ, ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ^ 2 := hRHS

/-! ### Symmetry, Coefficient Bounds, and Tail Decomposition -/

private lemma continuous_dirPolyReal (c : ℕ → ℝ) (X : ℕ) :
    Continuous (dirPolyReal c X) := by
  unfold dirPolyReal
  fun_prop

private lemma parsevalKernel_neg (δ t : ℝ) :
    parsevalKernel δ (-t) = starRingEnd ℂ (parsevalKernel δ t) := by
  simp only [parsevalKernel, map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_conj]
  congr 1
  · congr 1
    congr 1
    push_cast
    ring
  · push_cast
    ring

private lemma dirPolyReal_neg (c : ℕ → ℝ) (X : ℕ) (t : ℝ) :
    dirPolyReal c X (-t) = starRingEnd ℂ (dirPolyReal c X t) := by
  simp only [dirPolyReal, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_neg, Complex.conj_I]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  push_cast
  ring

private lemma parseval_integrand_even (c : ℕ → ℝ) (X : ℕ) (δ₁ δ₂ t : ℝ) :
    ‖(parsevalKernel δ₁ (-t) - parsevalKernel δ₂ (-t)) * dirPolyReal c X (-t)‖ ^ 2 =
      ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ^ 2 := by
  rw [parsevalKernel_neg, parsevalKernel_neg, dirPolyReal_neg, ← map_sub, ← map_mul,
    Complex.norm_conj]

private lemma integral_univ_eq_two_mul_Ioi_of_even {g : ℝ → ℝ}
    (heven : ∀ t : ℝ, g (-t) = g t) :
    ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t := by
  have habs : (fun t : ℝ ↦ g t) = fun t : ℝ ↦ g |t| := by
    ext t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, heven]
  nth_rw 1 [habs]
  rw [_root_.integral_comp_abs]

private lemma norm_dirPolyReal_le (c : ℕ → ℝ) {X : ℕ} (hX : 4 ≤ X)
    (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1) (t : ℝ) :
    ‖dirPolyReal c X t‖ ≤ 4 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  calc
    ‖dirPolyReal c X t‖
        ≤ ∑ n ∈ Finset.Icc X (4 * X),
            ‖((c n / (n : ℝ) : ℝ) : ℂ) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc X (4 * X), (1 / (X : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have harg : -(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) =
          ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have hnX : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
      rw [abs_of_nonneg (div_nonneg (hc0 n) (by positivity))]
      exact div_le_div₀ zero_le_one (hc1 n) hXpos hnX
    _ = ((Finset.Icc X (4 * X)).card : ℝ) * (1 / (X : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (X : ℝ)) * (1 / (X : ℝ)) := by
      have hcard : ((Finset.Icc X (4 * X)).card : ℝ) ≤ 4 * (X : ℝ) := by
        rw [Nat.card_Icc]
        have : 4 * X + 1 - X ≤ 4 * X := by omega
        exact_mod_cast this
      gcongr
    _ = 4 := by field_simp [hXpos.ne']

private lemma sum_sq_coeff_le (c : ℕ → ℝ) {X : ℕ} (hX : 4 ≤ X)
    (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1) :
    ∑ n ∈ Finset.Icc X (4 * X), (c n / (n : ℝ)) ^ 2 ≤ 4 / (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  calc
    ∑ n ∈ Finset.Icc X (4 * X), (c n / (n : ℝ)) ^ 2
        ≤ ∑ _n ∈ Finset.Icc X (4 * X), (1 / (X : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnX : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
      exact pow_le_pow_left₀ (div_nonneg (hc0 n) (by positivity))
        (div_le_div₀ zero_le_one (hc1 n) hXpos hnX) 2
    _ = ((Finset.Icc X (4 * X)).card : ℝ) * (1 / (X : ℝ)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (X : ℝ)) * (1 / (X : ℝ)) ^ 2 := by
      have hcard : ((Finset.Icc X (4 * X)).card : ℝ) ≤ 4 * (X : ℝ) := by
        rw [Nat.card_Icc]
        have : 4 * X + 1 - X ≤ 4 * X := by omega
        exact_mod_cast this
      gcongr
    _ = 4 / (X : ℝ) := by field_simp [hXpos.ne']

private lemma dirPolyReal_mvt_bound
    {C_mvt : ℝ} (hCmvt : 0 < C_mvt)
    (hMVT : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n *
        Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (c : ℕ → ℝ) {X : ℕ} (hX : 4 ≤ X) (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    ∫ t in (-T)..T, ‖dirPolyReal c X t‖ ^ 2 ≤ C_mvt * (T + 4 * (X : ℝ)) * (4 / (X : ℝ)) := by
  let a : ℕ → ℂ := fun n ↦ if X ≤ n then ((c n / (n : ℝ) : ℝ) : ℂ) else 0
  have hpoly : ∀ t : ℝ, dirPolyReal c X t =
      ∑ n ∈ Finset.Icc 1 (4 * X), a n *
        Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
    intro t
    unfold dirPolyReal
    have hsub : Finset.Icc X (4 * X) ⊆ Finset.Icc 1 (4 * X) :=
      Finset.Icc_subset_Icc (by omega) le_rfl
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [a, (Finset.mem_Icc.mp hn).1]
    · intro n hn hnot
      have hlt : ¬ X ≤ n := by
        intro hle
        exact hnot (Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp hn).2⟩)
      simp [a, hlt]
  have hcoeff : ∑ n ∈ Finset.Icc 1 (4 * X), ‖a n‖ ^ 2 ≤ 4 / (X : ℝ) := by
    have hsub : Finset.Icc X (4 * X) ⊆ Finset.Icc 1 (4 * X) :=
      Finset.Icc_subset_Icc (by omega) le_rfl
    rw [← Finset.sum_subset hsub]
    · calc
        ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2
            = ∑ n ∈ Finset.Icc X (4 * X), (c n / (n : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp [a, (Finset.mem_Icc.mp hn).1, abs_of_nonneg (hc0 n)]
        _ ≤ 4 / (X : ℝ) := sum_sq_coeff_le c hX hc0 hc1
    · intro n hn hnot
      have hlt : ¬ X ≤ n := by
        intro hle
        exact hnot (Finset.mem_Icc.mpr ⟨hle, (Finset.mem_Icc.mp hn).2⟩)
      simp [a, hlt]
  have hN : 1 ≤ 4 * X := by omega
  have hmvt := hMVT T (4 * X) a hT hN
  simp_rw [← hpoly] at hmvt
  refine hmvt.trans ?_
  have hcast : ((4 * X : ℕ) : ℝ) = 4 * (X : ℝ) := by push_cast; ring
  rw [hcast]
  gcongr

private lemma Ioi_eq_iUnion_dyadic {Tmax : ℝ} (hT : 0 < Tmax) :
    Set.Ioi Tmax = ⋃ k : ℕ, Set.Ioc ((2 : ℝ) ^ k * Tmax) ((2 : ℝ) ^ (k + 1) * Tmax) := by
  ext t
  simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
  constructor
  · intro ht
    have hratio : 1 < t / Tmax := (one_lt_div hT).mpr ht
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (t / Tmax) / Real.log 2)
    have h2k : t / Tmax < (2 : ℝ) ^ k := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : Real.log (t / Tmax) < (k : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hk
      rw [← Real.log_pow] at h1
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h1
    -- Take the least m such that t ≤ 2 ^ (m + 1) * Tmax
    open scoped Classical in
    have hex : ∃ m : ℕ, t ≤ (2 : ℝ) ^ (m + 1) * Tmax := by
      refine ⟨k, ?_⟩
      have : t < (2 : ℝ) ^ k * Tmax := (div_lt_iff₀ hT).mp h2k
      have : (2 : ℝ) ^ k * Tmax ≤ (2 : ℝ) ^ (k + 1) * Tmax := by
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      linarith
    have hm_le : t ≤ (2 : ℝ) ^ (Nat.find hex + 1) * Tmax := Nat.find_spec hex
    generalize hm : Nat.find hex = m at hm_le ⊢
    refine ⟨m, ?_, hm_le⟩
    cases m with
    | zero => simpa using ht
    | succ m' =>
      have hlt : ¬ (t ≤ (2 : ℝ) ^ (m' + 1) * Tmax) :=
        Nat.find_min hex (hm.symm ▸ Nat.lt_succ_self m')
      exact lt_of_not_ge hlt
  · rintro ⟨k, h1, _⟩
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith

private lemma pairwise_disjoint_dyadic {Tmax : ℝ} (hT : 0 < Tmax) :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      Set.Ioc ((2 : ℝ) ^ k * Tmax) ((2 : ℝ) ^ (k + 1) * Tmax)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro t hti htj
  have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
  have : (2 : ℝ) ^ (i + 1) * Tmax ≤ (2 : ℝ) ^ j * Tmax := by nlinarith
  linarith [hti.2, htj.1]

/-! ### Theorem 2: Short-Interval Parseval Bound -/

/-- Full multiplicative short-interval variance bound, splitting the frequency integral into
small (`|t| ≤ T₁`), medium (`T₁ ≤ |t| ≤ Tmax`), and large (`|t| > Tmax`) ranges using a
mean-value theorem hypothesis `hMVT`. -/
theorem short_interval_parseval_bound
    {C_mvt : ℝ} (hCmvt : 0 < C_mvt)
    (hMVT : ∀ (T : ℝ) (N : ℕ) (a : ℕ → ℂ), 0 < T → 1 ≤ N →
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n *
        Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2 ≤
        C_mvt * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
    (c : ℕ → ℝ) (X : ℕ) (δ₁ δ₂ T₁ Tmax : ℝ)
    (hX : 4 ≤ X) (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (_hδ₂ : δ₂ ≤ 1 / 2)
    (hT₁ : 0 < T₁) (hT : T₁ ≤ Tmax)
    (hc0 : ∀ n, 0 ≤ c n) (hc1 : ∀ n, c n ≤ 1) :
    ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
      (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 ≤
    4 * (T₁ ^ 3 * δ₂ ^ 2) +
    4 * (∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2) +
    256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2) := by
  have hX1 : 1 ≤ X := by omega
  have hδ₂_pos : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ₁₂
  have hTmax_pos : 0 < Tmax := lt_of_lt_of_le hT₁ hT
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  let g : ℝ → ℝ := fun t ↦ ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ^ 2
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun _ ↦ sq_nonneg _
  have hg_int : Integrable g volume := by
    let f : ℝ → ℂ := fun u ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)
    have hf_eq : f = (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) -
        (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) := by
      ext u; simp [f]
    have hf1 : Integrable f volume := by
      rw [hf_eq]
      exact (multAvg_exp_integrable c hX1 δ₁).sub (multAvg_exp_integrable c hX1 δ₂)
    have hFf2 := memLp_two_fourier_multAvg_diff c hX1 hδ₁ hδ₂_pos
    have hcont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
    have hsq : Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mp hFf2
    have hfun : (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) = fun ξ : ℝ ↦ g (2 * Real.pi * ξ) := by
      ext ξ
      simp only [g, f, fourier_multAvg_diff c hX1 hδ₁ hδ₂_pos ξ]
    rw [hfun] at hsq
    have hinv := hsq.comp_mul_left' (show (2 * Real.pi)⁻¹ ≠ 0 by positivity)
    refine hinv.congr (ae_of_all _ fun t ↦ ?_)
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    dsimp only
    rw [mul_inv_cancel_left₀ hpi]
  have hparseval : ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
      (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 ≤
      (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t := by
    have h1 := parseval_multAvg_diff c X δ₁ δ₂ hX hδ₁ hδ₂_pos
    have h2 : ∫ t : ℝ, g t = 2 * ∫ t in Set.Ioi (0 : ℝ), g t :=
      integral_univ_eq_two_mul_Ioi_of_even (parseval_integrand_even c X δ₁ δ₂)
    calc
      ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
          (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2
          ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, g t := h1
      _ = (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t := by
        rw [h2]; field_simp [Real.pi_ne_zero]
  -- Split `Set.Ioi 0` into `Ioc 0 T₁`, `Ioc T₁ Tmax`, and `Ioi Tmax`
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), g t =
      (∫ t in Set.Ioc 0 T₁, g t) +
      (∫ t in Set.Ioc T₁ Tmax, g t) +
      (∫ t in Set.Ioi Tmax, g t) := by
    have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 T₁ ∪ Set.Ioi T₁ :=
      (Set.Ioc_union_Ioi_eq_Ioi hT₁.le).symm
    have hd1 : Disjoint (Set.Ioc (0 : ℝ) T₁) (Set.Ioi T₁) := Set.Ioc_disjoint_Ioi_same
    have hu2 : Set.Ioi T₁ = Set.Ioc T₁ Tmax ∪ Set.Ioi Tmax :=
      (Set.Ioc_union_Ioi_eq_Ioi hT).symm
    have hd2 : Disjoint (Set.Ioc T₁ Tmax) (Set.Ioi Tmax) := Set.Ioc_disjoint_Ioi_same
    rw [hu1, setIntegral_union hd1 measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
      hu2, setIntegral_union hd2 measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
      add_assoc]
  -- Bound 1: Small `t ∈ Ioc 0 T₁`
  have hsmall : ∫ t in Set.Ioc 0 T₁, g t ≤ 16 / 3 * (T₁ ^ 3 * δ₂ ^ 2) := by
    have hmono : ∫ t in Set.Ioc 0 T₁, g t ≤ ∫ t in Set.Ioc 0 T₁, (16 * δ₂ ^ 2 * t ^ 2) := by
      refine setIntegral_mono_on hg_int.integrableOn ?_ measurableSet_Ioc fun t ht ↦ ?_
      · exact (Continuous.integrableOn_Ioc (by fun_prop))
      · have hD : ‖dirPolyReal c X t‖ ≤ 4 := norm_dirPolyReal_le c hX hc0 hc1 t
        have hK : ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ t * δ₂ := by
          simpa [abs_of_pos ht.1] using norm_parsevalKernel_diff_small hδ₁ hδ₁₂ (t := t)
        have hprod : ‖(parsevalKernel δ₁ t - parsevalKernel δ₂ t) * dirPolyReal c X t‖ ≤
            (t * δ₂) * 4 := by
          rw [norm_mul]
          exact mul_le_mul hK hD (norm_nonneg _) (mul_nonneg ht.1.le hδ₂_pos.le)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hprod 2
        calc
          g t ≤ ((t * δ₂) * 4) ^ 2 := hsq
          _ = 16 * δ₂ ^ 2 * t ^ 2 := by ring
    have hcalc : ∫ t in Set.Ioc 0 T₁, (16 * δ₂ ^ 2 * t ^ 2) = 16 / 3 * (T₁ ^ 3 * δ₂ ^ 2) := by
      rw [← intervalIntegral.integral_of_le hT₁.le, intervalIntegral.integral_const_mul,
        integral_pow]
      ring
    linarith
  -- Bound 2: Medium `t ∈ Ioc T₁ Tmax`
  have hmed : ∫ t in Set.Ioc T₁ Tmax, g t ≤ 4 * ∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT, ← integral_const_mul]
    refine setIntegral_mono_on hg_int.integrableOn ?_ measurableSet_Ioc fun t _ ↦ ?_
    · exact (Continuous.integrableOn_Ioc (continuous_const.mul ((continuous_dirPolyReal c X).norm.pow 2)))
    · have hK : ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ 2 :=
        norm_parsevalKernel_diff_medium hδ₁ hδ₂_pos
      have hsq : ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (parsevalKernel δ₁ t - parsevalKernel δ₂ t)]
      simp only [g, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  -- Bound 3: Large `t ∈ Ioi Tmax` via dyadic decomposition + `hMVT`
  have hlarge : ∫ t in Set.Ioi Tmax, g t ≤
      C_mvt * (256 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1024 / 3 / (Tmax * δ₁) ^ 2) := by
    let S : ℕ → Set ℝ := fun k ↦ Set.Ioc ((2 : ℝ) ^ k * Tmax) ((2 : ℝ) ^ (k + 1) * Tmax)
    have hS_meas : ∀ k, MeasurableSet (S k) := fun _ ↦ measurableSet_Ioc
    have hS_disj : Pairwise (Function.onFun Disjoint S) := pairwise_disjoint_dyadic hTmax_pos
    have hS_union : Set.Ioi Tmax = ⋃ k : ℕ, S k := Ioi_eq_iUnion_dyadic hTmax_pos
    have htsum_eq : ∫ t in Set.Ioi Tmax, g t = ∑' k : ℕ, ∫ t in S k, g t := by
      rw [hS_union]
      exact integral_iUnion hS_meas hS_disj (by rw [← hS_union]; exact hg_int.integrableOn)
    have hterm_le : ∀ k : ℕ, ∫ t in S k, g t ≤
        C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * ((1 / 2 : ℝ) ^ k) +
        C_mvt * (256 / (Tmax * δ₁) ^ 2) * ((1 / 4 : ℝ) ^ k) := by
      intro k
      let Tk : ℝ := (2 : ℝ) ^ k * Tmax
      let Tk1 : ℝ := (2 : ℝ) ^ (k + 1) * Tmax
      have hTk_pos : 0 < Tk := by positivity
      have hTk1_pos : 0 < Tk1 := by positivity
      have hTk_le : Tk ≤ Tk1 := by
        simp only [Tk, Tk1, pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      have hstep1 : ∫ t in S k, g t ≤
          (16 / (Tk * δ₁) ^ 2) * ∫ t in S k, ‖dirPolyReal c X t‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hg_int.integrableOn ?_ measurableSet_Ioc fun t ht ↦ ?_
        · exact (Continuous.integrableOn_Ioc (continuous_const.mul ((continuous_dirPolyReal c X).norm.pow 2)))
        · have ht_pos : 0 < t := lt_trans hTk_pos ht.1
          have hK : ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ≤ 4 / (Tk * δ₁) := by
            calc
              ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖
                  ≤ 4 / (|t| * δ₁) := norm_parsevalKernel_diff_large hδ₁ hδ₁₂ ht_pos.ne'
              _ = 4 / (t * δ₁) := by rw [abs_of_pos ht_pos]
              _ ≤ 4 / (Tk * δ₁) := by
                gcongr
                exact ht.1.le
          have hK2 : ‖parsevalKernel δ₁ t - parsevalKernel δ₂ t‖ ^ 2 ≤ 16 / (Tk * δ₁) ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hK 2
            linarith [show (4 / (Tk * δ₁)) ^ 2 = 16 / (Tk * δ₁) ^ 2 by ring]
          dsimp only [g]
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
      have hstep2 : ∫ t in S k, ‖dirPolyReal c X t‖ ^ 2 ≤
          ∫ t in (-Tk1)..Tk1, ‖dirPolyReal c X t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith : -Tk1 ≤ Tk1)]
        refine setIntegral_mono_set (Continuous.integrableOn_Ioc ((continuous_dirPolyReal c X).norm.pow 2))
          (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
      have hstep3 : ∫ t in (-Tk1)..Tk1, ‖dirPolyReal c X t‖ ^ 2 ≤
          C_mvt * (Tk1 + 4 * (X : ℝ)) * (4 / (X : ℝ)) :=
        dirPolyReal_mvt_bound hCmvt hMVT c hX hc0 hc1 hTk1_pos
      have hcomb : ∫ t in S k, g t ≤
          (16 / (Tk * δ₁) ^ 2) * (C_mvt * (Tk1 + 4 * (X : ℝ)) * (4 / (X : ℝ))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (by positivity))
      have halg : (16 / (Tk * δ₁) ^ 2) * (C_mvt * (Tk1 + 4 * (X : ℝ)) * (4 / (X : ℝ))) =
          C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * ((1 / 2 : ℝ) ^ k) +
          C_mvt * (256 / (Tmax * δ₁) ^ 2) * ((1 / 4 : ℝ) ^ k) := by
        have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
        have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        simp only [Tk, Tk1, pow_succ, one_div, inv_pow, h4k]
        field_simp [h2k, hTmax_pos.ne', hδ₁.ne', hXpos.ne']
        ring
      linarith
    have hsum1 : Summable (fun k : ℕ ↦
        C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * ((1 / 2 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum2 : Summable (fun k : ℕ ↦
        C_mvt * (256 / (Tmax * δ₁) ^ 2) * ((1 / 4 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_lhs : Summable (fun k : ℕ ↦ ∫ t in S k, g t) :=
      Summable.of_nonneg_of_le
        (fun k ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hg_nonneg _)
        hterm_le (hsum1.add hsum2)
    rw [htsum_eq]
    calc
      ∑' k : ℕ, ∫ t in S k, g t
          ≤ ∑' k : ℕ, (C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * ((1 / 2 : ℝ) ^ k) +
              C_mvt * (256 / (Tmax * δ₁) ^ 2) * ((1 / 4 : ℝ) ^ k)) :=
        hsum_lhs.tsum_le_tsum hterm_le (hsum1.add hsum2)
      _ = (∑' k : ℕ, C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * ((1 / 2 : ℝ) ^ k)) +
          (∑' k : ℕ, C_mvt * (256 / (Tmax * δ₁) ^ 2) * ((1 / 4 : ℝ) ^ k)) :=
        hsum1.tsum_add hsum2
      _ = C_mvt * (128 / (Tmax * δ₁ ^ 2 * (X : ℝ))) * (1 - 1 / 2)⁻¹ +
          C_mvt * (256 / (Tmax * δ₁) ^ 2) * (1 - 1 / 4)⁻¹ := by
        rw [tsum_mul_left, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num),
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = C_mvt * (256 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1024 / 3 / (Tmax * δ₁) ^ 2) := by
        ring
  -- Combine all three bounds and divide by `π > 3`
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmed_nonneg : 0 ≤ ∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hterm1 : (1 / Real.pi) * (16 / 3 * (T₁ ^ 3 * δ₂ ^ 2)) ≤ 4 * (T₁ ^ 3 * δ₂ ^ 2) := by
    have hcoeff : (1 / Real.pi) * (16 / 3) ≤ 4 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hpi_pos]
      linarith
    have hpos : 0 ≤ T₁ ^ 3 * δ₂ ^ 2 := by positivity
    nlinarith
  have hterm2 : (1 / Real.pi) * (4 * ∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2) ≤
      4 * ∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2 := by
    have hpi_ge1 : 1 / Real.pi ≤ 1 := by
      rw [div_le_one hpi_pos]; linarith
    nlinarith
  have hterm3 : (1 / Real.pi) *
      (C_mvt * (256 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1024 / 3 / (Tmax * δ₁) ^ 2)) ≤
      256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2) := by
    have ha : (1 / Real.pi) * 256 ≤ 256 := by
      have : 1 / Real.pi ≤ 1 := by rw [div_le_one hpi_pos]; linarith
      nlinarith
    have hb : (1 / Real.pi) * (1024 / 3) ≤ 256 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hpi_pos]
      linarith
    have hA_nonneg : 0 ≤ C_mvt / (Tmax * δ₁ ^ 2 * (X : ℝ)) := by positivity
    have hB_nonneg : 0 ≤ C_mvt / (Tmax * δ₁) ^ 2 := by positivity
    have hL : (1 / Real.pi) *
        (C_mvt * (256 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1024 / 3 / (Tmax * δ₁) ^ 2)) =
        ((1 / Real.pi) * 256) * (C_mvt / (Tmax * δ₁ ^ 2 * (X : ℝ))) +
        ((1 / Real.pi) * (1024 / 3)) * (C_mvt / (Tmax * δ₁) ^ 2) := by ring
    have hR : 256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2) =
        256 * (C_mvt / (Tmax * δ₁ ^ 2 * (X : ℝ))) +
        256 * (C_mvt / (Tmax * δ₁) ^ 2) := by ring
    rw [hL, hR]
    nlinarith
  calc
    ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
        (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2
        ≤ (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t := hparseval
    _ = (1 / Real.pi) * (∫ t in Set.Ioc 0 T₁, g t) +
        (1 / Real.pi) * (∫ t in Set.Ioc T₁ Tmax, g t) +
        (1 / Real.pi) * (∫ t in Set.Ioi Tmax, g t) := by rw [hsplit]; ring
    _ ≤ (1 / Real.pi) * (16 / 3 * (T₁ ^ 3 * δ₂ ^ 2)) +
        (1 / Real.pi) * (4 * ∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2) +
        (1 / Real.pi) * (C_mvt * (256 / (Tmax * δ₁ ^ 2 * (X : ℝ)) +
          1024 / 3 / (Tmax * δ₁) ^ 2)) := by
      gcongr
    _ ≤ 4 * (T₁ ^ 3 * δ₂ ^ 2) +
        4 * (∫ t in T₁..Tmax, ‖dirPolyReal c X t‖ ^ 2) +
        256 * C_mvt * (1 / (Tmax * δ₁ ^ 2 * (X : ℝ)) + 1 / (Tmax * δ₁) ^ 2) := by
      linarith

/-! ### Theorem 3: Cardinality Bridge Lemma -/

/-- Bridge lemma converting an `L²` short-interval variance bound on `[log X, log(2X)]` into an
upper bound on the number of "bad" integers `n ∈ S ⊆ [X, 2X)` where `multAvg c X δ₁` vanishes and
`multAvg c X δ₂` is bounded below by `μ > 0` across `[log n, log(n+1))`. -/
theorem card_bad_of_multAvg_l2 (c : ℕ → ℝ) (X : ℕ) (δ₁ δ₂ V μ : ℝ)
    (S : Finset ℕ) (hX : 1 ≤ X) (hμ : 0 < μ)
    (hS : S ⊆ Finset.Ico X (2 * X))
    (hV : ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)),
      (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2 ≤ V)
    (hbad : ∀ n ∈ S, ∀ u ∈ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)),
      multAvg c X δ₁ (Real.exp u) = 0 ∧ μ ≤ multAvg c X δ₂ (Real.exp u)) :
    (S.card : ℝ) ≤ (2 * (X : ℝ)) * V / μ ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  let f : ℝ → ℝ := fun u ↦ (multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u)) ^ 2
  have hf_int : Integrable f volume := by
    let fc : ℝ → ℂ := fun u ↦ ((multAvg c X δ₁ (Real.exp u) - multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)
    have hfc_eq : fc = (fun u : ℝ ↦ ((multAvg c X δ₁ (Real.exp u) : ℝ) : ℂ)) -
        (fun u : ℝ ↦ ((multAvg c X δ₂ (Real.exp u) : ℝ) : ℂ)) := by
      ext u; simp [fc]
    have hfc2 : MemLp fc 2 volume := by
      rw [hfc_eq]
      exact (multAvg_exp_memLp_two c hX δ₁).sub (multAvg_exp_memLp_two c hX δ₂)
    have hsq := (memLp_two_iff_integrable_sq_norm hfc2.aestronglyMeasurable).mp hfc2
    refine hsq.congr (ae_of_all _ fun u ↦ ?_)
    simp only [f, fc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hlog_le : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_le_log hXpos
    linarith
  let I : ℕ → Set ℝ := fun n ↦ Set.Ico (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))
  have hdisj : (S : Set ℕ).PairwiseDisjoint I := by
    intro m hm n hn hmn
    wlog hlt : m < n generalizing m n
    · exact (this hn hm hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro u hum hun
    have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hlog_mn : Real.log ((m : ℝ) + 1) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hm1
    linarith [hum.2, hun.1]
  have hsub : (⋃ n ∈ S, I n) ⊆ Set.Ico (Real.log (X : ℝ)) (Real.log (2 * (X : ℝ))) := by
    intro u hu
    simp only [Set.mem_iUnion] at hu
    rcases hu with ⟨n, hnS, hu1, hu2⟩
    have hnIco := Finset.mem_Ico.mp (hS hnS)
    have hXn : Real.log (X : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hXpos (Nat.cast_le.mpr hnIco.1)
    have hn2X : (n : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : n + 1 ≤ 2 * X := Nat.succ_le_of_lt hnIco.2
      exact_mod_cast this
    have hn2X_log : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by positivity) hn2X
    exact ⟨le_trans hXn hu1, lt_of_lt_of_le hu2 hn2X_log⟩
  have hterm : ∀ n ∈ S, μ ^ 2 / (2 * (X : ℝ)) ≤ ∫ u in I n, f u := by
    intro n hnS
    have hnIco := Finset.mem_Ico.mp (hS hnS)
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hX hnIco.1
      positivity
    have hlog_diff : 1 / (2 * (X : ℝ)) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
      have h1 : 1 - (((n : ℝ) + 1) / (n : ℝ))⁻¹ ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
        Real.one_sub_inv_le_log_of_pos (by positivity)
      rw [Real.log_div (by positivity) hnpos.ne'] at h1
      have h2 : 1 - (((n : ℝ) + 1) / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by
        field_simp [hnpos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
        ring
      have h3 : (n : ℝ) + 1 ≤ 2 * (X : ℝ) := by
        have : n + 1 ≤ 2 * X := Nat.succ_le_of_lt hnIco.2
        exact_mod_cast this
      have h4 : 1 / (2 * (X : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h3
      linarith
    have hI_nonneg : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log hnpos (by linarith)
    have hconst : ∫ _u in I n, (μ ^ 2) = μ ^ 2 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hI_nonneg,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hmono : ∫ _u in I n, (μ ^ 2) ≤ ∫ u in I n, f u := by
      refine setIntegral_mono_on (integrableOn_const (by simp [I])) hf_int.integrableOn
        measurableSet_Ico fun u hu ↦ ?_
      rcases hbad n hnS u hu with ⟨h0, hge⟩
      simp only [f, h0, zero_sub, neg_sq]
      exact pow_le_pow_left₀ hμ.le hge 2
    have hmul : μ ^ 2 / (2 * (X : ℝ)) ≤ μ ^ 2 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hlog_diff (sq_nonneg μ)
    linarith
  have hsum_le : (S.card : ℝ) * (μ ^ 2 / (2 * (X : ℝ))) ≤ V := by
    calc
      (S.card : ℝ) * (μ ^ 2 / (2 * (X : ℝ)))
          = ∑ _n ∈ S, (μ ^ 2 / (2 * (X : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, ∫ u in I n, f u := Finset.sum_le_sum hterm
      _ = ∫ u in (⋃ n ∈ S, I n), f u :=
        (integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ico) hdisj
          (fun _ _ ↦ hf_int.integrableOn)).symm
      _ ≤ ∫ u in Set.Ico (Real.log (X : ℝ)) (Real.log (2 * (X : ℝ))), f u :=
        setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hsub)
      _ = ∫ u in Real.log (X : ℝ)..Real.log (2 * (X : ℝ)), f u := by
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlog_le]
      _ ≤ V := hV
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  rw [le_div_iff₀ hμ2]
  have h2X : 0 < 2 * (X : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsum_le h2X.le
  have hlhs : (S.card : ℝ) * (μ ^ 2 / (2 * (X : ℝ))) * (2 * (X : ℝ)) = (S.card : ℝ) * μ ^ 2 := by
    field_simp [h2X.ne']
  linarith

end Erdos1201.Ws54
