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
# The Prime Number Theorem via Wiener–Ikehara

This file proves the Prime Number Theorem in the forms `Chebyshev.psi x ~ x`,
`Chebyshev.theta x ~ x`, and `Nat.primeCounting n ~ n / Real.log n`, using a
contour-free Wiener–Ikehara proof with the Fejér (`sinc^2`) kernel and the
nonvanishing of `riemannZeta` on `Re(s) ≥ 1`.
-/

@[expose] public section

open Filter Asymptotics MeasureTheory Set Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Erdos390PNT

/-- Explicit upper constant for Chebyshev's bound `ψ(x) ≤ Cψ * x`. -/
private noncomputable def Cψ : ℝ := Real.log 4 + 4

private lemma Cψ_pos : 0 < Cψ := by
  unfold Cψ
  have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  linarith

/-- Normalized Chebyshev function `f(u) = ψ(e^u) / e^u`. -/
private noncomputable def f (u : ℝ) : ℝ := Chebyshev.psi (Real.exp u) / Real.exp u

private lemma f_nonneg (u : ℝ) : 0 ≤ f u :=
  div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos u).le

private lemma f_le_Cψ (u : ℝ) : f u ≤ Cψ := by
  unfold f Cψ
  rw [div_le_iff₀ (Real.exp_pos u)]
  exact Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le

private lemma abs_f_sub_one_le (u : ℝ) : |f u - 1| ≤ Cψ + 1 := by
  rw [abs_le]
  have h0 := f_nonneg u
  have h1 := f_le_Cψ u
  have hC := Cψ_pos
  constructor <;> linarith

private lemma measurable_f : Measurable f :=
  (Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div
    Real.continuous_exp.measurable

private lemma psi_eq_sum_Icc_one (x : ℝ) :
    Chebyshev.psi x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k := by
  rw [Chebyshev.psi_eq_sum_Icc]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun k hk hkn ↦ ?_
  simp only [Finset.mem_Icc] at hk hkn
  have hk0 : k = 0 := by omega
  subst hk0
  simp

/-- The analytic extension of `(-ζ'(s)/ζ(s))/s - 1/(s - 1)` to `Re(s) ≥ 1`. -/
private noncomputable def G (s : ℂ) : ℂ :=
  if s = 1 then -1 - deriv riemannZeta₁ 1
  else (-deriv riemannZeta s / riemannZeta s) / s - 1 / (s - 1)

private lemma continuousAt_G {s : ℂ} (hs : 1 ≤ s.re) : ContinuousAt G s := by
  by_cases hs1 : s = 1
  · subst hs1
    let H : ℂ → ℂ := fun z ↦ -1 / z - (deriv riemannZeta₁ z / riemannZeta₁ z) / z
    have hEq : G =ᶠ[𝓝 (1 : ℂ)] H := by
      have hnear := log_deriv_riemannZeta_eq_neg_inv_sub_add
      rw [eventually_nhdsWithin_iff] at hnear
      have hne0 : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), z ≠ 0 :=
        isOpen_compl_singleton.mem_nhds one_ne_zero
      filter_upwards [hnear, hne0] with z hz hz0
      by_cases hz1 : z = 1
      · subst hz1
        simp [G, H, riemannZeta₁_one]
      · have hzz := hz hz1
        have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        simp only [G, ite_eq_right hz1, H]
        have hneg : -deriv riemannZeta z / riemannZeta z =
            (z - 1)⁻¹ - deriv riemannZeta₁ z / riemannZeta₁ z := by
          rw [neg_div, hzz]
          ring
        rw [hneg]
        field_simp [hz0, hzsub]
        ring
    have hH : ContinuousAt H 1 := by
      have hd1 : Differentiable ℂ (deriv riemannZeta₁) := differentiable_riemannZeta₁.deriv
      have hc1 : ContinuousAt (deriv riemannZeta₁) 1 := hd1.continuous.continuousAt
      have hc2 : ContinuousAt riemannZeta₁ 1 := differentiable_riemannZeta₁.continuous.continuousAt
      have hne : riemannZeta₁ 1 ≠ 0 := by simp [riemannZeta₁_one]
      exact (continuousAt_const.div continuousAt_id one_ne_zero).sub
        ((hc1.div hc2 hne).div continuousAt_id one_ne_zero)
    exact hH.congr hEq.symm
  · have hEq : G =ᶠ[𝓝 s] fun z ↦ (-deriv riemannZeta z / riemannZeta z) / z - 1 / (z - 1) := by
      have hne1 : ∀ᶠ z : ℂ in 𝓝 s, z ≠ 1 := isOpen_compl_singleton.mem_nhds hs1
      filter_upwards [hne1] with z hz
      simp [G, hz]
    have hdiff_on : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := differentiableOn_riemannZeta
    have hderiv_on : DifferentiableOn ℂ (deriv riemannZeta) ({1}ᶜ : Set ℂ) :=
      hdiff_on.deriv isOpen_compl_singleton
    have hcont_deriv : ContinuousAt (deriv riemannZeta) s :=
      (hderiv_on.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)).continuousAt
    have hcont_zeta : ContinuousAt riemannZeta s :=
      (differentiableAt_riemannZeta hs1).continuousAt
    have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
    have hs0 : s ≠ 0 := by
      intro h; subst h; simp at hs; linarith
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hcont : ContinuousAt
        (fun z ↦ (-deriv riemannZeta z / riemannZeta z) / z - 1 / (z - 1)) s :=
      (((hcont_deriv.neg.div hcont_zeta hzeta_ne).div continuousAt_id hs0).sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hs1'))
    exact hcont.congr hEq.symm

private lemma continuousOn_G_re_ge_one : ContinuousOn G {s : ℂ | 1 ≤ s.re} :=
  fun _ hs ↦ (continuousAt_G hs).continuousWithinAt

/-- Laplace integral representation of `G(s)` for `Re(s) > 1`. -/
private lemma G_eq_integral {s : ℂ} (hs : 1 < s.re) :
    G s = ∫ u in Ioi (0 : ℝ), ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(s - 1) * u) := by
  have hs1 : s ≠ 1 := by
    intro h; subst h; simp at hs
  have hs0 : s ≠ 0 := by
    intro h; subst h; simp at hs; linarith
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    rw [isBigO_iff]
    refine ⟨Cψ, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
    have hsum : ∑ k ∈ Finset.Icc 1 n, Λ k = Chebyshev.psi (n : ℝ) := by
      rw [psi_eq_sum_Icc_one]
      simp
    rw [hsum, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hL := LSeries_eq_mul_integral_of_nonneg (f := fun n ↦ (Λ n : ℝ))
    (r := 1) zero_le_one hs hO (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hpsi_int : (-deriv riemannZeta s / riemannZeta s) / s =
      ∫ t in Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← hL_eq, hL, mul_div_cancel_left₀ _ hs0]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 1
    rw [psi_eq_sum_Icc_one, Complex.ofReal_sum]
  have himg : Real.exp '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Real.one_lt_exp_iff.mpr hu
    · intro ht
      exact ⟨Real.log t, Real.log_pos ht, Real.exp_log (by linarith)⟩
  have hcov : ∫ t in Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      ∫ u in Ioi (0 : ℝ), (f u : ℂ) * Complex.exp (-(s - 1) * u) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne')]
      rw [← Complex.ofReal_log hexp_pos.le, Real.log_exp, mul_comm]
    rw [abs_of_pos hexp_pos, Complex.real_smul, hcpow]
    unfold f
    push_cast
    rw [div_eq_mul_inv, mul_assoc, mul_comm (Complex.exp (u : ℂ)), mul_assoc]
    congr 1
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h_one : (1 : ℂ) / (s - 1) = ∫ u in Ioi (0 : ℝ), Complex.exp (-(s - 1) * u) := by
    have hre : (-(s - 1)).re < 0 := by simp; linarith
    rw [integral_exp_mul_complex_Ioi hre 0]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hs1', h1s]
  have hint_one : IntegrableOn (fun u : ℝ ↦ Complex.exp (-(s - 1) * u)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
  have hint_f : IntegrableOn (fun u : ℝ ↦ (f u : ℂ) * Complex.exp (-(s - 1) * u)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -(s.re - 1)) (by linarith) 0).const_mul Cψ
      |>.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp measurable_f).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (f_nonneg u), Complex.norm_exp]
      have hre_eq : (-(s - 1) * (u : ℂ)).re = -(s.re - 1) * u := by simp
      rw [hre_eq]
      exact mul_le_mul_of_nonneg_right (f_le_Cψ u) (Real.exp_pos _).le
  simp only [G, ite_eq_right hs1, hpsi_int, hcov, h_one]
  rw [← integral_sub hint_f hint_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  push_cast
  ring

/-- The Fejér (`sinc^2`) kernel `K a x = (2 a sinc(a x))^2`. -/
private noncomputable def K (a x : ℝ) : ℝ := (2 * a * Real.sinc (a * x)) ^ 2

private lemma K_nonneg (a x : ℝ) : 0 ≤ K a x := sq_nonneg _

private lemma integral_exp_Icc {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ s in Icc (-a) a, Complex.exp (Complex.I * s * x) =
      ((2 * a * Real.sinc (a * x) : ℝ) : ℂ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, Real.sinc_zero, mul_one,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · have hcx : Complex.I * (x : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
    have heq : (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (x : ℂ))) =
        fun s : ℝ ↦ Complex.exp ((Complex.I * (x : ℂ)) * (s : ℂ)) := by
      ext s; congr 1; ring
    rw [heq, integral_exp_mul_complex hcx]
    rw [Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hx)]
    have hsin : Complex.exp (Complex.I * (x : ℂ) * (a : ℂ)) -
        Complex.exp (Complex.I * (x : ℂ) * ((-a : ℝ) : ℂ)) =
        2 * Complex.I * (Real.sin (a * x) : ℂ) := by
      have h1 : Complex.I * (x : ℂ) * (a : ℂ) = ((a * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : Complex.I * (x : ℂ) * ((-a : ℝ) : ℂ) = ((-(a * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [hsin]
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    push_cast
    field_simp [Complex.I_ne_zero, ha_c, hx_c]

private lemma sinc_sq_le (x : ℝ) : (Real.sinc x) ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have hden : 0 < 1 + x ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hden]
  by_cases hx : |x| ≤ 1
  · have h1 : (Real.sinc x) ^ 2 ≤ 1 := by
      have := Real.abs_sinc_le_one x
      rw [abs_le] at this
      nlinarith
    have h2 : x ^ 2 ≤ 1 := by
      rw [abs_le] at hx
      nlinarith
    nlinarith [sq_nonneg (Real.sinc x)]
  · push Not at hx
    have hx0 : x ≠ 0 := by intro h; subst h; simp at hx; linarith
    rw [Real.sinc_of_ne_zero hx0, div_pow]
    have hsin : (Real.sin x) ^ 2 ≤ 1 := Real.sin_sq_le_one x
    have hx2 : 1 < x ^ 2 := by nlinarith [sq_abs x]
    have hx2_pos : 0 < x ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hx2_pos]
    nlinarith

private lemma integrable_sinc_sq : Integrable (fun x : ℝ ↦ (Real.sinc x) ^ 2) := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' ?_ ?_
  · exact (Real.continuous_sinc.pow 2).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sinc_sq_le x

private noncomputable def I₀ : ℝ := ∫ w : ℝ, (Real.sinc w) ^ 2

private lemma I₀_pos : 0 < I₀ := by
  unfold I₀
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg _) integrable_sinc_sq]
  have hopen : IsOpen (Function.support (fun w : ℝ ↦ (Real.sinc w) ^ 2)) :=
    (Real.continuous_sinc.pow 2).isOpen_support
  have h0 : (0 : ℝ) ∈ Function.support (fun w : ℝ ↦ (Real.sinc w) ^ 2) := by
    simp [Function.mem_support, Real.sinc_zero]
  exact hopen.measure_pos volume ⟨0, h0⟩

private lemma integrable_K {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Integrable (fun u : ℝ ↦ K a (y - u)) := by
  unfold K
  have h1 : Integrable (fun u : ℝ ↦ (Real.sinc (a * (y - u))) ^ 2) := by
    have h2 : Integrable (fun v : ℝ ↦ (Real.sinc (a * v)) ^ 2) :=
      integrable_sinc_sq.comp_mul_left' ha.ne'
    exact h2.comp_sub_left y
  have h3 : (fun u : ℝ ↦ (2 * a * Real.sinc (a * (y - u))) ^ 2) =
      fun u : ℝ ↦ (2 * a) ^ 2 * (Real.sinc (a * (y - u))) ^ 2 := by
    ext u; ring
  rw [h3]
  exact h1.const_mul _

/-- Fubini identity for `ε > 0`. -/
private lemma fubini_eps {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (y : ℝ) :
    ∫ s in Icc (-a) a, ∫ r in Icc (-a) a,
        G (1 + ε + Complex.I * (s + r)) * Complex.exp (Complex.I * (s + r) * y) =
      ∫ u in Ioi (0 : ℝ), ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * u) * (K a (y - u) : ℂ) := by
  have hrew : ∀ s r : ℝ,
      G (1 + (ε : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ))) *
        Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ)) =
      ∫ u in Ioi (0 : ℝ),
        ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
          Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * ((y - u : ℝ) : ℂ)) := by
    intro s r
    have hr1 : 1 < (1 + (ε : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ))).re := by simp; linarith
    rw [G_eq_integral hr1, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [mul_assoc ((f u - 1 : ℝ) : ℂ), ← Complex.exp_add,
      mul_assoc ((f u - 1 : ℝ) : ℂ), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hrew]
  -- Swap `r` and `u` for each fixed `s`.
  have hswap1 : ∀ s : ℝ,
      ∫ r in Icc (-a) a, ∫ u in Ioi (0 : ℝ),
          ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
            Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * ((y - u : ℝ) : ℂ)) =
      ∫ u in Ioi (0 : ℝ),
          ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
            Complex.exp (Complex.I * (s : ℂ) * ((y - u : ℝ) : ℂ)) *
            ((2 * a * Real.sinc (a * (y - u)) : ℝ) : ℂ) := by
    intro s
    have hint : Integrable (Function.uncurry fun (r u : ℝ) ↦
          ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
            Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * ((y - u : ℝ) : ℂ)))
        ((volume.restrict (Icc (-a) a)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (Cψ + 1) * Real.exp (-ε * p.2))
          ((volume.restrict (Icc (-a) a)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have h1 : Integrable (fun _ : ℝ ↦ (Cψ + 1 : ℝ)) (volume.restrict (Icc (-a) a)) :=
          integrableOn_const (by simp)
        have h2 : Integrable (fun u : ℝ ↦ Real.exp (-ε * u)) (volume.restrict (Ioi (0 : ℝ))) :=
          integrableOn_exp_mul_Ioi (by linarith) 0
        exact h1.mul_prod h2
      refine hdom.mono' ?_ ?_
      · refine ((((Complex.continuous_ofReal.measurable.comp
            ((measurable_f.sub measurable_const).comp measurable_snd)).mul
            (Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd)))).mul
            (Complex.continuous_exp.measurable.comp
              ((measurable_const.mul (measurable_const.add
                (Complex.continuous_ofReal.measurable.comp measurable_fst))).mul
                (Complex.continuous_ofReal.measurable.comp
                  (measurable_const.sub measurable_snd)))))).aestronglyMeasurable
      · filter_upwards with ⟨r, u⟩
        simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_exp]
        have hre1 : (-(ε : ℂ) * (u : ℂ)).re = -ε * u := by simp
        have hre2 : (Complex.I * ((s : ℂ) + (r : ℂ)) * ((y - u : ℝ) : ℂ)).re = 0 := by
          simp
        rw [hre1, hre2, Real.exp_zero, mul_one]
        exact mul_le_mul_of_nonneg_right (abs_f_sub_one_le u) (Real.exp_pos _).le
    rw [integral_integral_swap hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hfac : ∀ r : ℝ,
        ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
          Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * ((y - u : ℝ) : ℂ)) =
        (((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
          Complex.exp (Complex.I * (s : ℂ) * ((y - u : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (r : ℂ) * ((y - u : ℝ) : ℂ)) := by
      intro r
      have hexp : Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * ((y - u : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (s : ℂ) * ((y - u : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (r : ℂ) * ((y - u : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    simp_rw [hfac]
    rw [integral_const_mul, integral_exp_Icc ha (y - u)]
  simp_rw [hswap1]
  -- Swap `s` and `u`.
  have hint2 : Integrable (Function.uncurry fun (s u : ℝ) ↦
        ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
          Complex.exp (Complex.I * (s : ℂ) * ((y - u : ℝ) : ℂ)) *
          ((2 * a * Real.sinc (a * (y - u)) : ℝ) : ℂ))
      ((volume.restrict (Icc (-a) a)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ ((Cψ + 1) * (2 * a)) * Real.exp (-ε * p.2))
        ((volume.restrict (Icc (-a) a)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have h1 : Integrable (fun _ : ℝ ↦ ((Cψ + 1) * (2 * a) : ℝ))
          (volume.restrict (Icc (-a) a)) := integrableOn_const (by simp)
      have h2 : Integrable (fun u : ℝ ↦ Real.exp (-ε * u)) (volume.restrict (Ioi (0 : ℝ))) :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      exact h1.mul_prod h2
    refine hdom.mono' ?_ ?_
    · refine (((((Complex.continuous_ofReal.measurable.comp
          ((measurable_f.sub measurable_const).comp measurable_snd)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd)))).mul
          (Complex.continuous_exp.measurable.comp
            ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
              (Complex.continuous_ofReal.measurable.comp
                (measurable_const.sub measurable_snd))))).mul
          (Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul (Real.continuous_sinc.measurable.comp
              (measurable_const.mul (measurable_const.sub measurable_snd))))))).aestronglyMeasurable
    · filter_upwards with ⟨s, u⟩
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp]
      have hre1 : (-(ε : ℂ) * (u : ℂ)).re = -ε * u := by simp
      have hre2 : (Complex.I * (s : ℂ) * ((y - u : ℝ) : ℂ)).re = 0 := by simp
      rw [hre1, hre2, Real.exp_zero, mul_one]
      have hsinc : |2 * a * Real.sinc (a * (y - u))| ≤ 2 * a := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * a)]
        exact mul_le_of_le_one_right (by linarith) (Real.abs_sinc_le_one _)
      have h1 := abs_f_sub_one_le u
      have hC := Cψ_pos
      calc |f u - 1| * Real.exp (-ε * u) * (|2| * |a| * |Real.sinc (a * (y - u))|)
        _ = |f u - 1| * |2 * a * Real.sinc (a * (y - u))| * Real.exp (-ε * u) := by
            simp only [abs_mul]; ring
        _ ≤ (Cψ + 1) * (2 * a) * Real.exp (-ε * u) := by
            gcongr
  rw [integral_integral_swap hint2]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hfac : ∀ s : ℝ,
      ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
        Complex.exp (Complex.I * (s : ℂ) * ((y - u : ℝ) : ℂ)) *
        ((2 * a * Real.sinc (a * (y - u)) : ℝ) : ℂ) =
      (((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * (u : ℂ)) *
        ((2 * a * Real.sinc (a * (y - u)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (s : ℂ) * ((y - u : ℝ) : ℂ)) := by
    intro s; ring
  simp_rw [hfac]
  rw [integral_const_mul, integral_exp_Icc ha (y - u)]
  unfold K
  push_cast
  ring

/-- Limit `ε → 0⁺` of the Fubini identity. -/
private lemma fubini_zero {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ s in Icc (-a) a, ∫ r in Icc (-a) a,
        G (1 + Complex.I * (s + r)) * Complex.exp (Complex.I * (s + r) * y) =
      ∫ u in Ioi (0 : ℝ), ((f u - 1 : ℝ) : ℂ) * (K a (y - u) : ℂ) := by
  let ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_le : ∀ n, ε n ≤ 1 := fun n ↦ by
    unfold ε
    rw [div_le_one (by positivity)]
    linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- Uniform bound on `G` on compact box `[1, 2] × [-2a, 2a]`.
  let S : Set ℂ := Icc (1 : ℝ) 2 ×ℂ Icc (-2 * a) (2 * a)
  have hS_compact : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hG_S : ContinuousOn G S :=
    continuousOn_G_re_ge_one.mono (fun z hz ↦ hz.1.1)
  obtain ⟨M, hM⟩ := hS_compact.exists_bound_of_continuousOn hG_S
  let M' : ℝ := max M 0
  have hM' : ∀ z ∈ S, ‖G z‖ ≤ M' := fun z hz ↦ (hM z hz).trans (le_max_left M 0)
  have hmemS : ∀ (n : ℕ) {s r : ℝ}, s ∈ Icc (-a) a → r ∈ Icc (-a) a →
      (1 + (ε n : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ))) ∈ S := by
    intro n s r hs hr
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp
    · exact (hε_pos n).le
    · linarith [hε_le n]
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2]
  -- LHS tends to the `ε = 0` double integral.
  have hLHS : Tendsto
      (fun n : ℕ ↦ ∫ s in Icc (-a) a, ∫ r in Icc (-a) a,
        G (1 + (ε n : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ))) *
          Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ)))
      atTop
      (𝓝 (∫ s in Icc (-a) a, ∫ r in Icc (-a) a,
        G (1 + Complex.I * ((s : ℂ) + (r : ℂ))) *
          Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * a) * M') ?_ ?_ ?_ ?_
    · intro n
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
            G (1 + (ε n : ℂ) + Complex.I * ((p.1 : ℂ) + (p.2 : ℂ))) *
              Complex.exp (Complex.I * ((p.1 : ℂ) + (p.2 : ℂ)) * (y : ℂ)))
          (Icc (-a) a ×ˢ Icc (-a) a) := by
        refine (hG_S.comp ?_ (fun p hp ↦ hmemS n hp.1 hp.2)).mul ?_
        · exact (continuous_const.add (continuous_const.mul
            ((Complex.continuous_ofReal.comp continuous_fst).add
              (Complex.continuous_ofReal.comp continuous_snd)))).continuousOn
        · exact (Complex.continuous_exp.comp ((continuous_const.mul
            ((Complex.continuous_ofReal.comp continuous_fst).add
              (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)).continuousOn
      have hint_prod : Integrable (Function.uncurry fun (s r : ℝ) ↦
            G (1 + (ε n : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ))) *
              Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ)))
          ((volume.restrict (Icc (-a) a)).prod (volume.restrict (Icc (-a) a))) := by
        rw [Measure.prod_restrict]
        exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact hint_prod.integral_prod_left.aestronglyMeasurable
    · exact integrableOn_const (by simp)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      calc ‖∫ r in Icc (-a) a, G (1 + (ε n : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ))) *
              Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ))‖
        _ ≤ ∫ r in Icc (-a) a, ‖G (1 + (ε n : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ))) *
              Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Icc (-a) a, M' := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc ?_
            · have hcont : ContinuousOn (fun r : ℝ ↦
                  ‖G (1 + (ε n : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ))) *
                    Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ))‖) (Icc (-a) a) := by
                refine ((hG_S.comp ?_ (fun r hr ↦ hmemS n hs hr)).mul ?_).norm
                · exact (continuous_const.add (continuous_const.mul
                    (continuous_const.add Complex.continuous_ofReal))).continuousOn
                · exact (Complex.continuous_exp.comp ((continuous_const.mul
                    (continuous_const.add Complex.continuous_ofReal)).mul
                      continuous_const)).continuousOn
              exact hcont.integrableOn_compact isCompact_Icc
            · intro r hr
              rw [norm_mul, Complex.norm_exp]
              have hre0 : (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ)).re = 0 := by simp
              rw [hre0, Real.exp_zero, mul_one]
              exact hM' _ (hmemS n hs hr)
        _ = (2 * a) * M' := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
            ring
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M') ?_
        (integrableOn_const (by simp)) ?_ ?_
      · intro n
        have hcont : ContinuousOn (fun r : ℝ ↦
            G (1 + (ε n : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ))) *
              Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ))) (Icc (-a) a) := by
          refine (hG_S.comp ?_ (fun r hr ↦ hmemS n hs hr)).mul ?_
          · exact (continuous_const.add (continuous_const.mul
              (continuous_const.add Complex.continuous_ofReal))).continuousOn
          · exact (Complex.continuous_exp.comp ((continuous_const.mul
              (continuous_const.add Complex.continuous_ofReal)).mul continuous_const)).continuousOn
        exact (hcont.integrableOn_compact isCompact_Icc).aestronglyMeasurable
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        rw [norm_mul, Complex.norm_exp]
        have hre0 : (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ)).re = 0 := by simp
        rw [hre0, Real.exp_zero, mul_one]
        exact hM' _ (hmemS n hs hr)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with r _
        have harg : Tendsto (fun n : ℕ ↦ 1 + (ε n : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ)))
            atTop (𝓝 (1 + Complex.I * ((s : ℂ) + (r : ℂ)))) := by
          have h0 : Tendsto (fun n : ℕ ↦ (ε n : ℂ)) atTop (𝓝 0) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim
          simpa using (tendsto_const_nhds.add h0).add tendsto_const_nhds
        exact ((continuousAt_G (by simp)).tendsto.comp harg).mul tendsto_const_nhds
  -- RHS tends to the `ε = 0` integral.
  have hRHS : Tendsto
      (fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ),
        ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε n : ℂ) * u) * (K a (y - u) : ℂ))
      atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), ((f u - 1 : ℝ) : ℂ) * (K a (y - u) : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence (fun u ↦ (Cψ + 1) * K a (y - u)) ?_ ?_ ?_ ?_
    · intro n
      refine ((((Complex.continuous_ofReal.measurable.comp
          (measurable_f.sub measurable_const)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).mul
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_const.mul (Real.continuous_sinc.measurable.comp
              (measurable_const.mul (measurable_const.sub measurable_id)))).pow_const 2)))).aestronglyMeasurable
    · exact ((integrable_K ha y).const_mul (Cψ + 1)).integrableOn
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (K_nonneg a (y - u)), Complex.norm_exp]
      have hre_e : (-(ε n : ℂ) * (u : ℂ)).re = -ε n * u := by simp
      rw [hre_e]
      have hexp1 : Real.exp (-ε n * u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := hε_pos n
        have : 0 < u := hu
        nlinarith
      have h1 := abs_f_sub_one_le u
      have hK0 := K_nonneg a (y - u)
      have hC0 : 0 ≤ Cψ + 1 := by linarith [Cψ_pos]
      calc |f u - 1| * Real.exp (-ε n * u) * K a (y - u)
        _ ≤ (Cψ + 1) * 1 * K a (y - u) := by gcongr
        _ = (Cψ + 1) * K a (y - u) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hexp0 : Tendsto (fun n : ℕ ↦ Complex.exp (-(ε n : ℂ) * (u : ℂ))) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ -(ε n : ℂ) * (u : ℂ)) atTop (𝓝 0) := by
          simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim).neg).mul
            tendsto_const_nhds
        simpa only [Function.comp_def, Complex.exp_zero] using
          Complex.continuous_exp.continuousAt.tendsto.comp h0
      simpa using (tendsto_const_nhds.mul hexp0).mul tendsto_const_nhds
  have heq : (fun n : ℕ ↦ ∫ s in Icc (-a) a, ∫ r in Icc (-a) a,
        G (1 + (ε n : ℂ) + Complex.I * ((s : ℂ) + (r : ℂ))) *
          Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ))) =
      (fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ),
        ((f u - 1 : ℝ) : ℂ) * Complex.exp (-(ε n : ℂ) * u) * (K a (y - u) : ℂ)) := by
    ext n
    exact fubini_eps ha (hε_pos n) y
  exact tendsto_nhds_unique hLHS (heq ▸ hRHS)

/-- Riemann–Lebesgue sends the LHS of `fubini_zero` to `0` as `y → +∞`. -/
private lemma lhs_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ ↦ ∫ s in Icc (-a) a, ∫ r in Icc (-a) a,
        G (1 + Complex.I * (s + r)) * Complex.exp (Complex.I * (s + r) * y))
      atTop (𝓝 0) := by
  let S : Set ℂ := Icc (1 : ℝ) 2 ×ℂ Icc (-2 * a) (2 * a)
  have hS_compact : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hG_S : ContinuousOn G S := continuousOn_G_re_ge_one.mono (fun z hz ↦ hz.1.1)
  obtain ⟨M, hM⟩ := hS_compact.exists_bound_of_continuousOn hG_S
  let M' : ℝ := max M 0
  have hM' : ∀ z ∈ S, ‖G z‖ ≤ M' := fun z hz ↦ (hM z hz).trans (le_max_left M 0)
  have hmemS : ∀ {s r : ℝ}, s ∈ Icc (-a) a → r ∈ Icc (-a) a →
      (1 + Complex.I * ((s : ℂ) + (r : ℂ))) ∈ S := by
    intro s r hs hr
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2]
  have hrew : ∀ (y : ℝ),
      ∫ s in Icc (-a) a, ∫ r in Icc (-a) a,
          G (1 + Complex.I * ((s : ℂ) + (r : ℂ))) *
            Complex.exp (Complex.I * ((s : ℂ) + (r : ℂ)) * (y : ℂ)) =
      ∫ s in Icc (-a) a, Complex.exp (Complex.I * (s : ℂ) * (y : ℂ)) *
        (∫ r in Icc (-a) a,
          G (1 + Complex.I * ((s : ℂ) + (r : ℂ))) *
            Complex.exp (Complex.I * (r : ℂ) * (y : ℂ))) := by
    intro y
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  simp_rw [hrew]
  rw [show (0 : ℂ) = ∫ _ in Icc (-a) a, (0 : ℂ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * a) * M') ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun y ↦ ?_
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
          G (1 + Complex.I * ((p.1 : ℂ) + (p.2 : ℂ))) *
            Complex.exp (Complex.I * (p.2 : ℂ) * (y : ℂ)))
        (Icc (-a) a ×ˢ Icc (-a) a) := by
      refine (hG_S.comp ?_ (fun p hp ↦ hmemS hp.1 hp.2)).mul ?_
      · exact (continuous_const.add (continuous_const.mul
          ((Complex.continuous_ofReal.comp continuous_fst).add
            (Complex.continuous_ofReal.comp continuous_snd)))).continuousOn
      · exact (Complex.continuous_exp.comp ((continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)).continuousOn
    have hint_prod : Integrable (Function.uncurry fun (s r : ℝ) ↦
          G (1 + Complex.I * ((s : ℂ) + (r : ℂ))) *
            Complex.exp (Complex.I * (r : ℂ) * (y : ℂ)))
        ((volume.restrict (Icc (-a) a)).prod (volume.restrict (Icc (-a) a))) := by
      rw [Measure.prod_restrict]
      exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact (Complex.continuous_exp.measurable.comp
      ((measurable_const.mul Complex.continuous_ofReal.measurable).mul
        measurable_const)).aestronglyMeasurable.mul
      hint_prod.integral_prod_left.aestronglyMeasurable
  · refine Eventually.of_forall fun y ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, Complex.norm_exp]
    have hre0 : (Complex.I * (s : ℂ) * (y : ℂ)).re = 0 := by simp
    rw [hre0, Real.exp_zero, one_mul]
    calc ‖∫ r in Icc (-a) a, G (1 + Complex.I * ((s : ℂ) + (r : ℂ))) *
            Complex.exp (Complex.I * (r : ℂ) * (y : ℂ))‖
      _ ≤ ∫ r in Icc (-a) a, ‖G (1 + Complex.I * ((s : ℂ) + (r : ℂ))) *
            Complex.exp (Complex.I * (r : ℂ) * (y : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Icc (-a) a, M' := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc ?_
          · have hcont : ContinuousOn (fun r : ℝ ↦
                ‖G (1 + Complex.I * ((s : ℂ) + (r : ℂ))) *
                  Complex.exp (Complex.I * (r : ℂ) * (y : ℂ))‖) (Icc (-a) a) := by
              refine ((hG_S.comp ?_ (fun r hr ↦ hmemS hs hr)).mul ?_).norm
              · exact (continuous_const.add (continuous_const.mul
                  (continuous_const.add Complex.continuous_ofReal))).continuousOn
              · exact (Complex.continuous_exp.comp ((continuous_const.mul
                  Complex.continuous_ofReal).mul continuous_const)).continuousOn
            exact hcont.integrableOn_compact isCompact_Icc
          · intro r hr
            rw [norm_mul, Complex.norm_exp]
            have hre1 : (Complex.I * (r : ℂ) * (y : ℂ)).re = 0 := by simp
            rw [hre1, Real.exp_zero, mul_one]
            exact hM' _ (hmemS hs hr)
      _ = (2 * a) * M' := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          ring
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    let h_s : ℝ → ℂ := (Icc (-a) a).indicator (fun r ↦ G (1 + Complex.I * ((s : ℂ) + (r : ℂ))))
    have hRL := Real.tendsto_integral_exp_smul_cocompact h_s
    have h_scale : Tendsto (fun y : ℝ ↦ -y / (2 * Real.pi)) atTop (cocompact ℝ) := by
      have hbot : Tendsto (fun y : ℝ ↦ -y / (2 * Real.pi)) atTop atBot :=
        Tendsto.atBot_div_const (by positivity : 0 < 2 * Real.pi) tendsto_neg_atTop_atBot
      exact hbot.mono_right atBot_le_cocompact
    have hlim_inner : Tendsto (fun y : ℝ ↦ ∫ r in Icc (-a) a,
          G (1 + Complex.I * ((s : ℂ) + (r : ℂ))) *
            Complex.exp (Complex.I * (r : ℂ) * (y : ℂ)))
        atTop (𝓝 0) := by
      refine (hRL.comp h_scale).congr fun y ↦ ?_
      simp only [Function.comp_apply]
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      by_cases hr : r ∈ Icc (-a) a
      · simp only [h_s, indicator_of_mem hr, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
        rw [mul_comm]
        congr 2
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast
        field_simp [hpi]
      · simp [h_s, indicator_of_notMem hr]
    rw [tendsto_zero_iff_norm_tendsto_zero] at hlim_inner ⊢
    refine hlim_inner.congr fun y ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    have hre0 : (Complex.I * (s : ℂ) * (y : ℂ)).re = 0 := by simp
    rw [hre0, Real.exp_zero, one_mul]

/-- The Fejér average of `f` converges to `I₀` for every bandwidth `a > 0`. -/
private lemma fejer_average_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ ↦ ∫ u in Ioi (0 : ℝ), f u * (a * (Real.sinc (a * (y - u))) ^ 2))
      atTop (𝓝 I₀) := by
  have h1 : Tendsto (fun y : ℝ ↦ ∫ u in Ioi (0 : ℝ), (f u - 1) * K a (y - u)) atTop (𝓝 0) := by
    have hc : Tendsto (fun y : ℝ ↦ ∫ u in Ioi (0 : ℝ), ((f u - 1 : ℝ) : ℂ) * (K a (y - u) : ℂ))
        atTop (𝓝 0) :=
      (lhs_tendsto_zero ha).congr (fun y ↦ fubini_zero ha y)
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hc
    simp only [Complex.zero_re] at hre
    refine hre.congr fun y ↦ ?_
    dsimp only [Function.comp_apply]
    have heq : (fun u : ℝ ↦ ((f u - 1 : ℝ) : ℂ) * (K a (y - u) : ℂ)) =
        fun u : ℝ ↦ (((f u - 1) * K a (y - u) : ℝ) : ℂ) := by
      ext u; push_cast; rfl
    rw [heq, show (∫ u in Ioi (0 : ℝ), (((f u - 1) * K a (y - u) : ℝ) : ℂ)) =
      ((∫ u in Ioi (0 : ℝ), (f u - 1) * K a (y - u) : ℝ) : ℂ) from integral_ofReal (𝕜 := ℂ),
      Complex.ofReal_re]
  -- Evaluate `∫ u in Ioi 0, K a (y - u) → 4 * a * I₀`.
  have hK_int : ∀ y : ℝ, ∫ u in Ioi (0 : ℝ), K a (y - u) =
      (4 * a) * ∫ w in Iio (a * y), (Real.sinc w) ^ 2 := by
    intro y
    unfold K
    have hrew : (fun u : ℝ ↦ (2 * a * Real.sinc (a * (y - u))) ^ 2) =
        fun u : ℝ ↦ (4 * a ^ 2) * (Real.sinc (a * (y - u))) ^ 2 := by
      ext u; ring
    rw [hrew, integral_const_mul]
    have himg : (fun u : ℝ ↦ a * (y - u)) '' Ioi (0 : ℝ) = Iio (a * y) := by
      ext w
      simp only [mem_image, mem_Ioi, mem_Iio]
      constructor
      · rintro ⟨u, hu, rfl⟩; nlinarith
      · intro hw
        refine ⟨y - w / a, ?_, ?_⟩
        · rw [sub_pos, div_lt_iff₀ ha]; linarith
        · field_simp [ha.ne']; ring
    have hinj : InjOn (fun u : ℝ ↦ a * (y - u)) (Ioi (0 : ℝ)) := by
      intro u₁ _ u₂ _ h
      have : y - u₁ = y - u₂ := mul_left_cancel₀ ha.ne' h
      linarith
    have hderiv : ∀ u ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun u : ℝ ↦ a * (y - u)) (-a) (Ioi (0 : ℝ)) u := by
      intro u _
      have hd : HasDerivAt (fun u : ℝ ↦ a * (y - u)) (a * (0 - 1)) u :=
        (hasDerivAt_const u y |>.sub (hasDerivAt_id u)).const_mul a
      simpa using hd.hasDerivWithinAt
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun w : ℝ ↦ (Real.sinc w) ^ 2)
    rw [himg] at hcov
    simp only [abs_neg, abs_of_pos ha, smul_eq_mul, integral_const_mul] at hcov
    rw [hcov]
    ring
  have hIio : Tendsto (fun y : ℝ ↦ ∫ w in Iio (a * y), (Real.sinc w) ^ 2) atTop (𝓝 I₀) := by
    unfold I₀
    have hrew : ∀ y : ℝ, ∫ w in Iio (a * y), (Real.sinc w) ^ 2 =
        ∫ w : ℝ, (Iio (a * y)).indicator (fun w : ℝ ↦ (Real.sinc w) ^ 2) w :=
      fun y ↦ (integral_indicator measurableSet_Iio).symm
    simp_rw [hrew]
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ (Real.sinc w) ^ 2) ?_ ?_
      integrable_sinc_sq ?_
    · exact Eventually.of_forall fun y ↦
        (Real.continuous_sinc.pow 2).aestronglyMeasurable.indicator measurableSet_Iio
    · refine Eventually.of_forall fun y ↦ Eventually.of_forall fun w ↦ ?_
      by_cases hw : w ∈ Iio (a * y) <;> simp [hw, sq_nonneg]
    · refine Eventually.of_forall fun w ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (w / a)] with y hy
      have hwy : w < a * y := by rwa [div_lt_iff₀' ha] at hy
      simp [indicator_of_mem (mem_Iio.mpr hwy)]
  have h2 : Tendsto (fun y : ℝ ↦ ∫ u in Ioi (0 : ℝ), K a (y - u)) atTop (𝓝 (4 * a * I₀)) := by
    simp_rw [hK_int]
    exact hIio.const_mul (4 * a)
  have h3 : Tendsto (fun y : ℝ ↦ ∫ u in Ioi (0 : ℝ), f u * K a (y - u)) atTop (𝓝 (4 * a * I₀)) := by
    have hsum := h1.add h2
    simp only [zero_add] at hsum
    refine hsum.congr fun y ↦ ?_
    have hint1 : IntegrableOn (fun u : ℝ ↦ (f u - 1) * K a (y - u)) (Ioi 0) := by
      refine ((integrable_K ha y).const_mul (Cψ + 1)).integrableOn.mono' ?_ ?_
      · exact ((measurable_f.sub measurable_const).mul
          ((measurable_const.mul (Real.continuous_sinc.measurable.comp
            (measurable_const.mul (measurable_const.sub measurable_id)))).pow_const 2)).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K_nonneg a (y - u))]
        exact mul_le_mul_of_nonneg_right (abs_f_sub_one_le u) (K_nonneg a (y - u))
    have hint2 : IntegrableOn (fun u : ℝ ↦ K a (y - u)) (Ioi 0) := (integrable_K ha y).integrableOn
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  have h4 : Tendsto (fun y : ℝ ↦ (4 * a)⁻¹ * ∫ u in Ioi (0 : ℝ), f u * K a (y - u))
      atTop (𝓝 I₀) := by
    have := h3.const_mul (4 * a)⁻¹
    rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at this
  refine h4.congr fun y ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  unfold K
  field_simp [ha.ne']
  ring

/-- The truncated `sinc^2` integral tends to `I₀` as `R → +∞`. -/
private lemma integral_Icc_sinc_sq_tendsto :
    Tendsto (fun R : ℝ ↦ ∫ w in Icc (-R) R, (Real.sinc w) ^ 2) atTop (𝓝 I₀) := by
  unfold I₀
  have hrew : ∀ R : ℝ, ∫ w in Icc (-R) R, (Real.sinc w) ^ 2 =
      ∫ w : ℝ, (Icc (-R) R).indicator (fun w : ℝ ↦ (Real.sinc w) ^ 2) w :=
    fun R ↦ (integral_indicator measurableSet_Icc).symm
  simp_rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ (Real.sinc w) ^ 2) ?_ ?_
    integrable_sinc_sq ?_
  · exact Eventually.of_forall fun R ↦
      (Real.continuous_sinc.pow 2).aestronglyMeasurable.indicator measurableSet_Icc
  · refine Eventually.of_forall fun R ↦ Eventually.of_forall fun w ↦ ?_
    by_cases hw : w ∈ Icc (-R) R <;> simp [hw, sq_nonneg]
  · refine Eventually.of_forall fun w ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |w|] with R hR
    have hw : w ∈ Icc (-R) R := abs_le.mp hR
    simp [indicator_of_mem hw]

/-- Change of variables for `a * (sinc (a * (c - u)))^2` on `Icc (c - δ) (c + δ)`. -/
private lemma integral_fejer_Icc {a : ℝ} (ha : 0 < a) (δ c : ℝ) :
    ∫ u in Icc (c - δ) (c + δ), a * (Real.sinc (a * (c - u))) ^ 2 =
      ∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2 := by
  have himg : (fun u : ℝ ↦ a * (c - u)) '' Icc (c - δ) (c + δ) = Icc (-(a * δ)) (a * δ) := by
    ext w
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      refine ⟨c - w / a, ⟨?_, ?_⟩, ?_⟩
      · have : w / a ≤ δ := (div_le_iff₀ ha).mpr (by linarith)
        linarith
      · have : -δ ≤ w / a := (le_div_iff₀ ha).mpr (by linarith)
        linarith
      · field_simp [ha.ne']; ring
  have hinj : InjOn (fun u : ℝ ↦ a * (c - u)) (Icc (c - δ) (c + δ)) := by
    intro u₁ _ u₂ _ h
    have : c - u₁ = c - u₂ := mul_left_cancel₀ ha.ne' h
    linarith
  have hderiv : ∀ u ∈ Icc (c - δ) (c + δ),
      HasDerivWithinAt (fun u : ℝ ↦ a * (c - u)) (-a) (Icc (c - δ) (c + δ)) u := by
    intro u _
    have hd : HasDerivAt (fun u : ℝ ↦ a * (c - u)) (a * (0 - 1)) u :=
      (hasDerivAt_const u c |>.sub (hasDerivAt_id u)).const_mul a
    simpa using hd.hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv hinj
    (fun w : ℝ ↦ (Real.sinc w) ^ 2)
  rw [himg] at hcov
  simpa only [abs_neg, abs_of_pos ha, smul_eq_mul] using hcov.symm

/-- Integral of `a * (sinc (a * (c - u)))^2` over all of `ℝ` equals `I₀`. -/
private lemma integral_fejer_univ {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ u : ℝ, a * (Real.sinc (a * (c - u))) ^ 2 = I₀ := by
  unfold I₀
  rw [integral_const_mul]
  have h1 : ∫ u : ℝ, (Real.sinc (a * (c - u))) ^ 2 = ∫ v : ℝ, (Real.sinc (a * v)) ^ 2 :=
    MeasureTheory.integral_sub_left_eq_self (fun v : ℝ ↦ (Real.sinc (a * v)) ^ 2) volume c
  rw [h1, Measure.integral_comp_mul_left (fun w : ℝ ↦ (Real.sinc w) ^ 2) a]
  rw [abs_inv, abs_of_pos ha, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- Monotonicity Tauberian step: `ψ(e^y) / e^y → 1` as `y → +∞`. -/
private lemma tendsto_f_atTop : Tendsto f atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound: `f y < 1 + ε` eventually.
  have hupper : ∀ᶠ y in atTop, f y < 1 + ε := by
    have hexp_lim : Tendsto (fun δ : ℝ ↦ Real.exp (2 * δ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun δ : ℝ ↦ Real.exp (2 * δ)) := by fun_prop
      have h0 : Tendsto (fun δ : ℝ ↦ Real.exp (2 * δ)) (𝓝 0) (𝓝 1) := by
        simpa using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have hδ_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, Real.exp (2 * δ) < 1 + ε / 2 :=
      hexp_lim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨δ, hδ_exp, hδ_pos⟩ := (hδ_ev.and self_mem_nhdsWithin).exists
    have hI := I₀_pos
    have hJ : Tendsto (fun a : ℝ ↦ ∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2)
        atTop (𝓝 I₀) :=
      integral_Icc_sinc_sq_tendsto.comp (tendsto_id.atTop_mul_const hδ_pos)
    have hratio_lim : Tendsto (fun a : ℝ ↦ Real.exp (2 * δ) * I₀ /
          (∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2))
        atTop (𝓝 (Real.exp (2 * δ))) := by
      have hdiv := (tendsto_const_nhds (x := Real.exp (2 * δ) * I₀)).div hJ hI.ne'
      rwa [mul_div_cancel_right₀ _ hI.ne'] at hdiv
    have ha_ev : ∀ᶠ a : ℝ in atTop,
        0 < a ∧
        0 < (∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2) ∧
        Real.exp (2 * δ) * I₀ / (∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2) <
          1 + 3 * ε / 4 :=
      (eventually_gt_atTop 0).and
        ((hJ.eventually (lt_mem_nhds hI)).and
          (hratio_lim.eventually (gt_mem_nhds (by linarith))))
    obtain ⟨a, ha_pos, hJ_pos, hJ_bound⟩ := ha_ev.exists
    set J := ∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2
    have havg : Tendsto
        (fun y : ℝ ↦ ∫ u in Ioi (0 : ℝ), f u * (a * (Real.sinc (a * (y + δ - u))) ^ 2))
        atTop (𝓝 I₀) :=
      (fejer_average_tendsto ha_pos).comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hη_pos : I₀ < (1 + ε) * J / Real.exp (2 * δ) := by
      have hexp_pos : 0 < Real.exp (2 * δ) := Real.exp_pos _
      rw [lt_div_iff₀ hexp_pos]
      rw [div_lt_iff₀ hJ_pos] at hJ_bound
      nlinarith
    filter_upwards [eventually_gt_atTop 0, havg.eventually (gt_mem_nhds hη_pos)]
      with y hy havg_lt
    have hsub : Icc y (y + 2 * δ) ⊆ Ioi (0 : ℝ) := fun u hu ↦ by
      simp only [mem_Icc, mem_Ioi] at hu ⊢; linarith
    have h_int_full : IntegrableOn
        (fun u : ℝ ↦ f u * (a * (Real.sinc (a * (y + δ - u))) ^ 2)) (Ioi 0) := by
      have hK := (integrable_K ha_pos (y + δ)).const_mul (Cψ / (4 * a))
      refine hK.integrableOn.mono' ?_ ?_
      · exact (measurable_f.mul (measurable_const.mul
          ((Real.continuous_sinc.measurable.comp
            (measurable_const.mul (measurable_const.sub measurable_id))).pow_const 2))).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_of_nonneg (mul_nonneg (f_nonneg u) (by positivity))]
        unfold K
        have heq : Cψ / (4 * a) * (2 * a * Real.sinc (a * (y + δ - u))) ^ 2 =
            Cψ * (a * (Real.sinc (a * (y + δ - u))) ^ 2) := by
          field_simp [ha_pos.ne']; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (f_le_Cψ u) (by positivity)
    have h_low : f y * Real.exp (-2 * δ) * J ≤
        ∫ u in Ioi (0 : ℝ), f u * (a * (Real.sinc (a * (y + δ - u))) ^ 2) := by
      have hJeq : J = ∫ u in Icc y (y + 2 * δ), a * (Real.sinc (a * (y + δ - u))) ^ 2 := by
        have := integral_fejer_Icc ha_pos δ (y + δ)
        have h1 : y + δ - δ = y := by ring
        have h2 : y + δ + δ = y + 2 * δ := by ring
        rw [h1, h2] at this
        exact this.symm
      calc f y * Real.exp (-2 * δ) * J
        _ = ∫ u in Icc y (y + 2 * δ),
              (f y * Real.exp (-2 * δ)) * (a * (Real.sinc (a * (y + δ - u))) ^ 2) := by
            rw [integral_const_mul, hJeq]
        _ ≤ ∫ u in Icc y (y + 2 * δ), f u * (a * (Real.sinc (a * (y + δ - u))) ^ 2) := by
            refine setIntegral_mono_on ?_ (h_int_full.mono_set hsub) measurableSet_Icc ?_
            · have hK : IntegrableOn (fun u : ℝ ↦ a * (Real.sinc (a * (y + δ - u))) ^ 2)
                  (Icc y (y + 2 * δ)) := by
                have := (integrable_K ha_pos (y + δ)).const_mul (4 * a)⁻¹
                refine this.integrableOn.congr_fun (fun u _ ↦ ?_) measurableSet_Icc
                unfold K; field_simp [ha_pos.ne']; ring
              exact hK.const_mul _
            · intro u hu
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              unfold f
              have hmono : Chebyshev.psi (Real.exp y) ≤ Chebyshev.psi (Real.exp u) :=
                Chebyshev.psi_mono (Real.exp_le_exp.mpr hu.1)
              have hexp : Real.exp u ≤ Real.exp (y + 2 * δ) := Real.exp_le_exp.mpr hu.2
              calc Chebyshev.psi (Real.exp y) / Real.exp y * Real.exp (-2 * δ)
                _ = Chebyshev.psi (Real.exp y) / Real.exp (y + 2 * δ) := by
                    rw [show -2 * δ = -(2 * δ) by ring, Real.exp_neg, Real.exp_add]
                    have hne : Real.exp (2 * δ) ≠ 0 := (Real.exp_pos _).ne'
                    have hne2 : Real.exp y ≠ 0 := (Real.exp_pos _).ne'
                    field_simp [hne, hne2]
                _ ≤ Chebyshev.psi (Real.exp u) / Real.exp u :=
                    div_le_div₀ (Chebyshev.psi_nonneg _) hmono (Real.exp_pos u) hexp
        _ ≤ ∫ u in Ioi (0 : ℝ), f u * (a * (Real.sinc (a * (y + δ - u))) ^ 2) :=
            setIntegral_mono_set h_int_full
              (Eventually.of_forall fun u ↦ mul_nonneg (f_nonneg u) (by positivity))
              hsub.eventuallyLE
    have hexp_pos : 0 < Real.exp (2 * δ) := Real.exp_pos _
    have hmul : f y * Real.exp (-2 * δ) * J < (1 + ε) * J / Real.exp (2 * δ) :=
      h_low.trans_lt havg_lt
    have hneg : Real.exp (-2 * δ) = (Real.exp (2 * δ))⁻¹ := by
      rw [show -2 * δ = -(2 * δ) by ring, Real.exp_neg]
    rw [hneg] at hmul
    have hpos_fac : 0 < (Real.exp (2 * δ))⁻¹ * J := by positivity
    have hcmp : f y * ((Real.exp (2 * δ))⁻¹ * J) < (1 + ε) * ((Real.exp (2 * δ))⁻¹ * J) := by
      have : (1 + ε) * J / Real.exp (2 * δ) = (1 + ε) * ((Real.exp (2 * δ))⁻¹ * J) := by
        ring
      linarith
    exact lt_of_mul_lt_mul_right hcmp hpos_fac.le
  -- Lower bound: `1 - ε < f y` eventually.
  have hlower : ∀ᶠ y in atTop, 1 - ε < f y := by
    have hexp_lim : Tendsto (fun δ : ℝ ↦ (Real.exp (2 * δ))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun δ : ℝ ↦ (Real.exp (2 * δ))⁻¹) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).inv₀
          fun δ ↦ (Real.exp_pos _).ne'
      have h0 : Tendsto (fun δ : ℝ ↦ (Real.exp (2 * δ))⁻¹) (𝓝 0) (𝓝 1) := by
        simpa using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have hδ_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 1 - ε / 2 < (Real.exp (2 * δ))⁻¹ :=
      hexp_lim.eventually (lt_mem_nhds (by linarith))
    obtain ⟨δ, hδ_exp, hδ_pos⟩ := (hδ_ev.and self_mem_nhdsWithin).exists
    have hI := I₀_pos
    have hJ : Tendsto (fun a : ℝ ↦ ∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2)
        atTop (𝓝 I₀) :=
      integral_Icc_sinc_sq_tendsto.comp (tendsto_id.atTop_mul_const hδ_pos)
    have htail : Tendsto (fun a : ℝ ↦ I₀ - ∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := I₀)).sub hJ
    have hlb_lim : Tendsto
        (fun a : ℝ ↦ (I₀ - Cψ * (I₀ - ∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2)) /
          (Real.exp (2 * δ) * I₀))
        atTop (𝓝 ((Real.exp (2 * δ))⁻¹)) := by
      have hnum : Tendsto
          (fun a : ℝ ↦ I₀ - Cψ * (I₀ - ∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2))
          atTop (𝓝 I₀) := by
        simpa using (tendsto_const_nhds (x := I₀)).sub (htail.const_mul Cψ)
      have hdiv := hnum.div_const (Real.exp (2 * δ) * I₀)
      have hsimp : I₀ / (Real.exp (2 * δ) * I₀) = (Real.exp (2 * δ))⁻¹ := by
        field_simp [hI.ne', (Real.exp_pos (2 * δ)).ne']
      rwa [hsimp] at hdiv
    obtain ⟨a, ha_pos, hlb_gt⟩ := ((eventually_gt_atTop 0).and
      (hlb_lim.eventually (lt_mem_nhds (by linarith : 1 - 3 * ε / 4 < (Real.exp (2 * δ))⁻¹)))).exists
    set J := ∫ w in Icc (-(a * δ)) (a * δ), (Real.sinc w) ^ 2
    have havg : Tendsto
        (fun y : ℝ ↦ ∫ u in Ioi (0 : ℝ), f u * (a * (Real.sinc (a * (y - δ - u))) ^ 2))
        atTop (𝓝 I₀) := by
      have hsub_t : Tendsto (fun y : ℝ ↦ y - δ) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -δ))
      exact (fejer_average_tendsto ha_pos).comp hsub_t
    have htarget : (1 - ε) * (Real.exp (2 * δ) * I₀) + Cψ * (I₀ - J) < I₀ := by
      have hden_pos : 0 < Real.exp (2 * δ) * I₀ := by positivity
      rw [lt_div_iff₀ hden_pos] at hlb_gt
      nlinarith
    filter_upwards [eventually_gt_atTop (2 * δ), havg.eventually (lt_mem_nhds htarget)]
      with y hy havg_gt
    have hsub : Icc (y - 2 * δ) y ⊆ Ioi (0 : ℝ) := fun u hu ↦ by
      simp only [mem_Icc, mem_Ioi] at hu ⊢; linarith
    have h_kern_univ : Integrable (fun u : ℝ ↦ a * (Real.sinc (a * (y - δ - u))) ^ 2) := by
      have hK := (integrable_K ha_pos (y - δ)).const_mul (4 * a)⁻¹
      refine hK.congr (Eventually.of_forall fun u ↦ ?_)
      unfold K; field_simp [ha_pos.ne']; ring
    have h_int_full : IntegrableOn
        (fun u : ℝ ↦ f u * (a * (Real.sinc (a * (y - δ - u))) ^ 2)) (Ioi 0) := by
      refine (h_kern_univ.const_mul Cψ).integrableOn.mono' ?_ ?_
      · exact (measurable_f.mul (measurable_const.mul
          ((Real.continuous_sinc.measurable.comp
            (measurable_const.mul (measurable_const.sub measurable_id))).pow_const 2))).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_of_nonneg (mul_nonneg (f_nonneg u) (by positivity))]
        exact mul_le_mul_of_nonneg_right (f_le_Cψ u) (by positivity)
    have hsplit : ∫ u in Ioi (0 : ℝ), f u * (a * (Real.sinc (a * (y - δ - u))) ^ 2) =
        (∫ u in Icc (y - 2 * δ) y, f u * (a * (Real.sinc (a * (y - δ - u))) ^ 2)) +
        (∫ u in Ioi (0 : ℝ) \ Icc (y - 2 * δ) y,
          f u * (a * (Real.sinc (a * (y - δ - u))) ^ 2)) := by
      have hunion : Ioi (0 : ℝ) = Icc (y - 2 * δ) y ∪ (Ioi (0 : ℝ) \ Icc (y - 2 * δ) y) :=
        (union_sdiff_cancel hsub).symm
      conv_lhs => rw [hunion]
      exact setIntegral_union disjoint_sdiff_self_right
        (measurableSet_Ioi.diff measurableSet_Icc)
        (h_int_full.mono_set hsub) (h_int_full.mono_set sdiff_subset)
    have hmid : ∫ u in Icc (y - 2 * δ) y, f u * (a * (Real.sinc (a * (y - δ - u))) ^ 2) ≤
        f y * Real.exp (2 * δ) * I₀ := by
      calc ∫ u in Icc (y - 2 * δ) y, f u * (a * (Real.sinc (a * (y - δ - u))) ^ 2)
        _ ≤ ∫ u in Icc (y - 2 * δ) y,
              (f y * Real.exp (2 * δ)) * (a * (Real.sinc (a * (y - δ - u))) ^ 2) := by
            refine setIntegral_mono_on (h_int_full.mono_set hsub)
              (h_kern_univ.const_mul _).integrableOn measurableSet_Icc ?_
            intro u hu
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold f
            have hmono : Chebyshev.psi (Real.exp u) ≤ Chebyshev.psi (Real.exp y) :=
              Chebyshev.psi_mono (Real.exp_le_exp.mpr hu.2)
            have hexp : Real.exp (y - 2 * δ) ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
            calc Chebyshev.psi (Real.exp u) / Real.exp u
              _ ≤ Chebyshev.psi (Real.exp y) / Real.exp (y - 2 * δ) :=
                  div_le_div₀ (Chebyshev.psi_nonneg _) hmono (Real.exp_pos _) hexp
              _ = Chebyshev.psi (Real.exp y) / Real.exp y * Real.exp (2 * δ) := by
                  rw [Real.exp_sub]
                  have hne1 : Real.exp y ≠ 0 := (Real.exp_pos _).ne'
                  have hne2 : Real.exp (2 * δ) ≠ 0 := (Real.exp_pos _).ne'
                  field_simp [hne1, hne2]
        _ = (f y * Real.exp (2 * δ)) *
              ∫ u in Icc (y - 2 * δ) y, a * (Real.sinc (a * (y - δ - u))) ^ 2 :=
            integral_const_mul _ _
        _ ≤ (f y * Real.exp (2 * δ)) * ∫ u : ℝ, a * (Real.sinc (a * (y - δ - u))) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (f_nonneg y) (Real.exp_pos _).le)
            exact setIntegral_le_integral h_kern_univ
              (Eventually.of_forall fun u ↦ by positivity)
        _ = f y * Real.exp (2 * δ) * I₀ := by
            rw [integral_fejer_univ ha_pos (y - δ)]
    have htail_bd : ∫ u in Ioi (0 : ℝ) \ Icc (y - 2 * δ) y,
          f u * (a * (Real.sinc (a * (y - δ - u))) ^ 2) ≤ Cψ * (I₀ - J) := by
      have hsub_compl : Ioi (0 : ℝ) \ Icc (y - 2 * δ) y ⊆ (Icc (y - 2 * δ) y)ᶜ :=
        fun _ hu ↦ hu.2
      have hJeq : J = ∫ u in Icc (y - 2 * δ) y, a * (Real.sinc (a * (y - δ - u))) ^ 2 := by
        have := integral_fejer_Icc ha_pos δ (y - δ)
        have h1 : y - δ - δ = y - 2 * δ := by ring
        have h2 : y - δ + δ = y := by ring
        rw [h1, h2] at this
        exact this.symm
      calc ∫ u in Ioi (0 : ℝ) \ Icc (y - 2 * δ) y,
            f u * (a * (Real.sinc (a * (y - δ - u))) ^ 2)
        _ ≤ ∫ u in Ioi (0 : ℝ) \ Icc (y - 2 * δ) y,
              Cψ * (a * (Real.sinc (a * (y - δ - u))) ^ 2) := by
            refine setIntegral_mono_on (h_int_full.mono_set sdiff_subset)
              (h_kern_univ.const_mul Cψ).integrableOn
              (measurableSet_Ioi.diff measurableSet_Icc) ?_
            intro u _
            exact mul_le_mul_of_nonneg_right (f_le_Cψ u) (by positivity)
        _ = Cψ * ∫ u in Ioi (0 : ℝ) \ Icc (y - 2 * δ) y,
              a * (Real.sinc (a * (y - δ - u))) ^ 2 :=
            integral_const_mul _ _
        _ ≤ Cψ * ∫ u in (Icc (y - 2 * δ) y)ᶜ, a * (Real.sinc (a * (y - δ - u))) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ Cψ_pos.le
            exact setIntegral_mono_set h_kern_univ.integrableOn
              (Eventually.of_forall fun u ↦ by positivity) hsub_compl.eventuallyLE
        _ = Cψ * (I₀ - J) := by
            congr 1
            have htot := integral_add_compl (s := Icc (y - 2 * δ) y) measurableSet_Icc h_kern_univ
            rw [integral_fejer_univ ha_pos (y - δ), ← hJeq] at htot
            linarith
    have hcomb : (1 - ε) * (Real.exp (2 * δ) * I₀) + Cψ * (I₀ - J) <
        f y * Real.exp (2 * δ) * I₀ + Cψ * (I₀ - J) := by
      linarith
    have hden_pos : 0 < Real.exp (2 * δ) * I₀ := by positivity
    nlinarith
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hupper.and hlower)
  refine ⟨Y, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have ⟨h1, h2⟩ := hY y hy
  constructor <;> linarith

/-- The Prime Number Theorem for the second Chebyshev function: `ψ(x) ~ x`. -/
theorem chebyshev_psi_isEquivalent : Chebyshev.psi ~[atTop] (fun x : ℝ => x) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (by filter_upwards [eventually_gt_atTop 0] with x hx; exact hx.ne')]
  have hcomp := tendsto_f_atTop.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [f, Real.exp_log hx]

/-- The Prime Number Theorem for the first Chebyshev function: `θ(x) ~ x`. -/
theorem chebyshev_theta_isEquivalent : Chebyshev.theta ~[atTop] (fun x : ℝ => x) := by
  have hsqrt : Real.sqrt =o[atTop] (fun x : ℝ => x) := by
    rw [isLittleO_iff_tendsto' (Eventually.of_forall fun x hx ↦ by simp [hx])]
    have h0 : Tendsto (fun x : ℝ ↦ (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
      (_root_.tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).inv_tendsto_atTop.congr
        fun x ↦ by simp [Pi.inv_apply, Real.sqrt_eq_rpow]
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    rw [eq_div_iff hx.ne', inv_mul_eq_iff_eq_mul₀ hx', Real.mul_self_sqrt hx.le]
  have hdiff : (Chebyshev.theta - Chebyshev.psi) =o[atTop] (fun x : ℝ => x) := by
    have h1 := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hsqrt).neg_left
    refine h1.congr' (Eventually.of_forall fun x ↦ by simp [Pi.sub_apply]) EventuallyEq.rfl
  exact (chebyshev_psi_isEquivalent.add_isLittleO hdiff).congr'
    (Eventually.of_forall fun x ↦ by simp [Pi.sub_apply]) EventuallyEq.rfl

/-- The Prime Number Theorem for `π(⌊x⌋₊)` on real arguments: `π(⌊x⌋₊) ~ x / log x`. -/
theorem primeCounting_real_isEquivalent :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ => x / Real.log x) := by
  have htheta_div : (fun x : ℝ => Chebyshev.theta x / Real.log x) ~[atTop]
      (fun x : ℝ => x / Real.log x) :=
    chebyshev_theta_isEquivalent.div IsEquivalent.refl
  have herr : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x)
      =o[atTop] (fun x : ℝ => x / Real.log x) := by
    refine Chebyshev.primeCounting_sub_theta_div_log_isBigO.trans_isLittleO ?_
    rw [isLittleO_iff_tendsto']
    · refine Real.tendsto_log_atTop.inv_tendsto_atTop.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with x hx
      dsimp only [Pi.inv_apply]
      have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      have hx0 : x ≠ 0 := by linarith
      field_simp [hlog, hx0]
    · filter_upwards [eventually_gt_atTop 1] with x hx h0
      have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
      linarith
  exact (htheta_div.add_isLittleO herr).congr'
    (Eventually.of_forall fun x ↦ by simp [Pi.add_apply]) EventuallyEq.rfl

/-- The Prime Number Theorem: `π(n) ~ n / log n` as `n → ∞`. -/
theorem primeCounting_isEquivalent :
    (fun n : ℕ => (Nat.primeCounting n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) := by
  have hcomp := primeCounting_real_isEquivalent.comp_tendsto tendsto_natCast_atTop_atTop
  refine hcomp.congr' (Eventually.of_forall fun n ↦ by simp [Function.comp_apply]) EventuallyEq.rfl

end Erdos390PNT
