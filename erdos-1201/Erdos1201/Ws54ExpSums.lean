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

/-! # WS54 Elementary Exponential Sums (Euler–Maclaurin & van der Corput) -/

@[expose] public section

open Finset

namespace Erdos1201.Ws54

/-
## Section 1: Basic definitions (`nit`, `trapWeight`, `exp2piI`) and algebraic lemmas
-/

/-- Multiplicative character `n ↦ n^{-it} = exp(-i t log n)` for `n ≥ 1`. -/
noncomputable def nit (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))

/-- Standard additive character `x ↦ e(x) = exp(2πi x)`. -/
noncomputable def exp2piI (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Continuous piecewise-linear trapezoidal weight with integer knots `N/2`, `N`, `2N`,
`2N + N/2`, equal to `1` on `[N, 2N]` and `0` outside `(N/2, 2N + N/2)`. -/
noncomputable def trapWeight (N : ℕ) (u : ℝ) : ℝ :=
  if u ≤ ((N / 2 : ℕ) : ℝ) then 0
  else if u < (N : ℝ) then (u - ((N / 2 : ℕ) : ℝ)) / ((N - N / 2 : ℕ) : ℝ)
  else if u ≤ 2 * (N : ℝ) then 1
  else if u ≤ ((2 * N + N / 2 : ℕ) : ℝ) then
    (((2 * N + N / 2 : ℕ) : ℝ) - u) / ((N / 2 : ℕ) : ℝ)
  else 0

lemma nit_zero (n : ℕ) : nit 0 n = 1 := by
  simp [nit]

lemma nit_one (t : ℝ) : nit t 1 = 1 := by
  simp [nit]

lemma norm_nit (t : ℝ) (n : ℕ) : ‖nit t n‖ = 1 := by
  unfold nit
  have h : -(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) =
      ((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma nit_mul (t : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    nit t (m * n) = nit t m * nit t n := by
  unfold nit
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)]
  push_cast
  rw [mul_add, Complex.exp_add]

lemma nit_conj (t : ℝ) (n : ℕ) : starRingEnd ℂ (nit t n) = nit (-t) n := by
  unfold nit
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma nit_neg (t : ℝ) (n : ℕ) : nit (-t) n = (nit t n)⁻¹ := by
  unfold nit
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma nit_add (s t : ℝ) (n : ℕ) : nit (s + t) n = nit s n * nit t n := by
  unfold nit
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_exp2piI (x : ℝ) : ‖exp2piI x‖ = 1 := by
  unfold exp2piI
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma exp2piI_add (x y : ℝ) : exp2piI (x + y) = exp2piI x * exp2piI y := by
  unfold exp2piI
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma exp2piI_sub (x y : ℝ) : exp2piI (x - y) = exp2piI x * starRingEnd ℂ (exp2piI y) := by
  unfold exp2piI
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma exp2piI_neg (x : ℝ) : exp2piI (-x) = starRingEnd ℂ (exp2piI x) := by
  unfold exp2piI
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma exp2piI_int_mul (m : ℤ) : exp2piI (m : ℝ) = 1 := by
  unfold exp2piI
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma exp2piI_sub_int (x : ℝ) (m : ℤ) : exp2piI (x - (m : ℝ)) = exp2piI x := by
  rw [sub_eq_add_neg, exp2piI_add, ← Int.cast_neg, exp2piI_int_mul, mul_one]

lemma nit_eq_exp2piI (t : ℝ) (n : ℕ) :
    nit t n = exp2piI (-t / (2 * Real.pi) * Real.log (n : ℝ)) := by
  unfold nit exp2piI
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

lemma trapWeight_nonneg (N : ℕ) (u : ℝ) : 0 ≤ trapWeight N u := by
  unfold trapWeight
  split_ifs with h1 h2 h3 h4
  · exact le_refl 0
  · apply div_nonneg
    · linarith
    · positivity
  · norm_num
  · apply div_nonneg
    · linarith
    · positivity
  · exact le_refl 0

lemma trapWeight_le_one (N : ℕ) (u : ℝ) : trapWeight N u ≤ 1 := by
  unfold trapWeight
  split_ifs with h1 h2 h3 h4
  · norm_num
  · have hle : N / 2 ≤ N := Nat.div_le_self N 2
    have hcast : ((N - N / 2 : ℕ) : ℝ) = (N : ℝ) - ((N / 2 : ℕ) : ℝ) :=
      Nat.cast_sub hle
    have hpos : 0 < ((N - N / 2 : ℕ) : ℝ) := by
      rw [hcast]
      linarith
    rw [div_le_one hpos, hcast]
    linarith
  · exact le_refl 1
  · by_cases h0 : N / 2 = 0
    · simp [h0]
    · have hpos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      rw [div_le_one hpos]
      push_cast
      linarith
  · norm_num

lemma trapWeight_eq_one_of_mem_Icc {N : ℕ} {u : ℝ} (hN : 1 ≤ N)
    (h1 : (N : ℝ) ≤ u) (h2 : u ≤ 2 * (N : ℝ)) : trapWeight N u = 1 := by
  unfold trapWeight
  have hhalf : ((N / 2 : ℕ) : ℝ) < (N : ℝ) := by
    exact_mod_cast Nat.div_lt_self (by omega) (by omega)
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h2]

lemma trapWeight_eq_zero_of_le {N : ℕ} {u : ℝ} (hu : u ≤ ((N / 2 : ℕ) : ℝ)) :
    trapWeight N u = 0 := by
  unfold trapWeight
  rw [ite_eq_left hu]

lemma trapWeight_eq_zero_of_ge_right {N : ℕ} {u : ℝ} (hN : 2 ≤ N)
    (hu : ((2 * N + N / 2 : ℕ) : ℝ) ≤ u) : trapWeight N u = 0 := by
  unfold trapWeight
  have h1 : ((N / 2 : ℕ) : ℝ) < ((2 * N + N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N / 2 < 2 * N + N / 2)
  have h2 : (N : ℝ) < ((2 * N + N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N < 2 * N + N / 2)
  have h3 : 2 * (N : ℝ) < ((2 * N + N / 2 : ℕ) : ℝ) := by
    have : 2 * N < 2 * N + N / 2 := by omega
    exact_mod_cast this
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  split_ifs with h4
  · have heq : u = ((2 * N + N / 2 : ℕ) : ℝ) := le_antisymm h4 hu
    simp [heq]
  · rfl

lemma trapWeight_eq_zero_of_gt {N : ℕ} {u : ℝ} (hu : 5 * (N : ℝ) / 2 ≤ u) :
    trapWeight N u = 0 := by
  by_cases hN : 2 ≤ N
  · apply trapWeight_eq_zero_of_ge_right hN
    have hdiv : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
    have hdivR : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdiv
    push_cast
    linarith
  · interval_cases N
    · unfold trapWeight
      simp only [Nat.zero_div, Nat.cast_zero, tsub_self, mul_zero, add_zero]
      split_ifs <;> linarith
    · unfold trapWeight
      rw [ite_eq_right (by norm_num; linarith), ite_eq_right (by norm_num; linarith),
        ite_eq_right (by norm_num; linarith), ite_eq_right (by norm_num; linarith)]

/-
## Section 2: 1st-order Euler–Maclaurin (`dirichlet_zeta_em1`)
-/

/-- Real-variable version of `u ↦ exp(-i t log u)`. -/
private noncomputable def nitR (t u : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * Complex.I * (Real.log u : ℂ))

private lemma nitR_nat (t : ℝ) (n : ℕ) : nitR t (n : ℝ) = nit t n := rfl

private lemma norm_nitR (t u : ℝ) : ‖nitR t u‖ = 1 := by
  unfold nitR
  have h : -(t : ℂ) * Complex.I * (Real.log u : ℂ) =
      ((-t * Real.log u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma hasDerivAt_nitR (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (nitR t) ((-(t : ℂ) * Complex.I / (u : ℂ)) * nitR t u) u := by
  unfold nitR
  have hlog : HasDerivAt (fun x : ℝ ↦ (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
    (Real.hasDerivAt_log hu).ofReal_comp
  have hmul : HasDerivAt (fun x : ℝ ↦ -(t : ℂ) * Complex.I * (Real.log x : ℂ))
      (-(t : ℂ) * Complex.I * ((u⁻¹ : ℝ) : ℂ)) u :=
    hlog.const_mul (-(t : ℂ) * Complex.I)
  refine hmul.cexp.congr_deriv ?_
  push_cast
  ring

private lemma hasDerivAt_dirichlet_antideriv {t : ℝ} (ht : t ≠ 0) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ nitR t x / (-(t : ℂ) * Complex.I))
      (((1 / u : ℝ) : ℂ) * nitR t u) u := by
  refine ((hasDerivAt_nitR t hu).div_const (-(t : ℂ) * Complex.I)).congr_deriv ?_
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  push_cast
  field_simp [htC, huC]

private lemma hasDerivAt_dirichlet_integrand (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ) * nitR t x)
      ((-(1 + (t : ℂ) * Complex.I) / (u : ℂ) ^ 2) * nitR t u) u := by
  have hinv : HasDerivAt (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ)) ((-(1 / u ^ 2 : ℝ)) : ℂ) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu
    have h2 : (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ)) = (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) := by
      ext x; simp [one_div]
    rw [h2]
    simpa [one_div] using h1.ofReal_comp
  refine (hinv.mul (hasDerivAt_nitR t hu)).congr_deriv ?_
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  push_cast
  field_simp [huC]
  ring

theorem dirichlet_zeta_em1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (t : ℝ), 1 ≤ M → M ≤ N → t ≠ 0 →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤
        C * (1 / |t| + (1 + |t|) / (M : ℝ)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro M N t hM hMN ht
  let f : ℝ → ℂ := fun u ↦ ((1 / u : ℝ) : ℂ) * nitR t u
  let F : ℝ → ℂ := fun u ↦ nitR t u / (-(t : ℂ) * Complex.I)
  let df : ℝ → ℂ := fun u ↦ (-(1 + (t : ℂ) * Complex.I) / (u : ℂ) ^ 2) * nitR t u
  have hf_cont : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn f (Set.Icc a b) := by
    intro a b ha _
    refine ContinuousOn.mul ?_ ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine continuousOn_const.div continuousOn_id ?_
      intro x hx; linarith [hx.1]
    · refine Complex.continuous_exp.comp_continuousOn ?_
      refine continuousOn_const.mul ?_
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine Real.continuousOn_log.mono ?_
      intro x hx; exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hdf_cont : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn df (Set.Icc a b) := by
    intro a b ha _
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_const.div ?_ ?_
      · exact (Complex.continuous_ofReal.comp_continuousOn continuousOn_id).pow 2
      · intro x hx
        have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx0)
    · refine Complex.continuous_exp.comp_continuousOn ?_
      refine continuousOn_const.mul ?_
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine Real.continuousOn_log.mono ?_
      intro x hx; exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hdf_bound : ∀ u : ℝ, 0 < u → ‖df u‖ ≤ (1 + |t|) / u ^ 2 := by
    intro u hu
    simp only [df, norm_mul, norm_div, norm_neg, norm_nitR, mul_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    gcongr
    calc ‖(1 : ℂ) + (t : ℂ) * Complex.I‖
        ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 + |t| := by simp [Complex.norm_real]
  -- Bound each step `‖f(n) - ∫_{n-1}^n f(u) du‖ ≤ (1 + |t|) * (1/(n-1) - 1/n)`
  have hstep : ∀ n ∈ Finset.Ioc M N,
      ‖f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u‖ ≤
        (1 + |t|) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
    intro n hn
    have hn_gt : M < n := (Finset.mem_Ioc.mp hn).1
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - 1)
    have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : n - 1 ≤ n)
    have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    have hconst : ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f (n : ℝ) = f (n : ℝ) := by
      rw [intervalIntegral.integral_const, hlen, one_smul]
    have hf_int : IntervalIntegrable f MeasureTheory.volume ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
      (hf_cont _ _ hnm1_pos hnm1_le).intervalIntegrable_of_Icc hnm1_le
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hf_int]
    have hinner : ∀ u ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        ‖f (n : ℝ) - f u‖ ≤ (1 + |t|) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hnm1_pos hu.1
      have hftc : ∫ v in u..(n : ℝ), df v = f (n : ℝ) - f u := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x hx
          rw [Set.uIcc_of_le hu.2] at hx
          exact hasDerivAt_dirichlet_integrand t (ne_of_gt (lt_of_lt_of_le hu_pos hx.1))
        · exact (hdf_cont u (n : ℝ) hu_pos hu.2).intervalIntegrable_of_Icc hu.2
      rw [← hftc]
      have hint1 : IntervalIntegrable (fun v ↦ ‖df v‖) MeasureTheory.volume u (n : ℝ) :=
        ((hdf_cont u (n : ℝ) hu_pos hu.2).norm).intervalIntegrable_of_Icc hu.2
      have hint2 : IntervalIntegrable (fun v : ℝ ↦ (1 + |t|) / v ^ 2)
          MeasureTheory.volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
        apply ContinuousOn.intervalIntegrable_of_Icc hnm1_le
        refine continuousOn_const.div (continuousOn_id.pow 2) ?_
        intro x hx; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hnm1_pos hx.1))
      have hint2' : IntervalIntegrable (fun v : ℝ ↦ (1 + |t|) / v ^ 2)
          MeasureTheory.volume u (n : ℝ) := by
        apply ContinuousOn.intervalIntegrable_of_Icc hu.2
        refine continuousOn_const.div (continuousOn_id.pow 2) ?_
        intro x hx; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hu_pos hx.1))
      have hle1 : ‖∫ v in u..(n : ℝ), df v‖ ≤ ∫ v in u..(n : ℝ), ‖df v‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu.2
      have hle2 : ∫ v in u..(n : ℝ), ‖df v‖ ≤ ∫ v in u..(n : ℝ), (1 + |t|) / v ^ 2 := by
        apply intervalIntegral.integral_mono_on hu.2 hint1 hint2'
        intro v hv
        exact hdf_bound v (lt_of_lt_of_le hu_pos hv.1)
      have hle3 : ∫ v in u..(n : ℝ), (1 + |t|) / v ^ 2 ≤
          ∫ v in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 + |t|) / v ^ 2 := by
        have hint_left : IntervalIntegrable (fun v : ℝ ↦ (1 + |t|) / v ^ 2)
            MeasureTheory.volume ((n - 1 : ℕ) : ℝ) u := by
          apply ContinuousOn.intervalIntegrable_of_Icc hu.1
          refine continuousOn_const.div (continuousOn_id.pow 2) ?_
          intro x hx; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hnm1_pos hx.1))
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint2'
        have hnonneg : 0 ≤ ∫ v in ((n - 1 : ℕ) : ℝ)..u, (1 + |t|) / v ^ 2 := by
          apply intervalIntegral.integral_nonneg hu.1
          intro v _; positivity
        linarith
      have hval : ∫ v in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 + |t|) / v ^ 2 =
          (1 + |t|) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        have hderiv : ∀ x ∈ Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ),
            HasDerivAt (fun v : ℝ ↦ -(1 + |t|) / v) ((1 + |t|) / x ^ 2) x := by
          intro x hx
          rw [Set.uIcc_of_le hnm1_le] at hx
          have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hnm1_pos hx.1)
          have h1 : HasDerivAt (fun v : ℝ ↦ v⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
          have h2 := h1.const_mul (-(1 + |t|))
          have hfn : (fun v : ℝ ↦ -(1 + |t|) / v) = (fun v : ℝ ↦ -(1 + |t|) * v⁻¹) := by
            ext v; rw [div_eq_mul_inv]
          rw [hfn]
          refine h2.congr_deriv ?_
          rw [div_eq_mul_inv]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
        ring
      linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 + |t|) *
      (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))) (f := fun u ↦ f (n : ℝ) - f u)
      (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ)) (by
        intro u hu
        rw [Set.uIoc_of_le hnm1_le] at hu
        exact hinner u ⟨le_of_lt hu.1, hu.2⟩)
    rwa [hlen, abs_of_pos zero_lt_one, mul_one] at hnorm
  -- Split `∑ f(n)` into `∫_M^N f(u) du` + `∑ (f(n) - ∫_{n-1}^n f(u) du)`
  have hsum_int : ∑ n ∈ Finset.Ioc M N, ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u =
      ∫ u in (M : ℝ)..(N : ℝ), f u := by
    clear hstep
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk, ih]
      simp only [Nat.add_sub_cancel]
      have hk_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_le : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hk1_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ k)
      have h1 : IntervalIntegrable f MeasureTheory.volume (M : ℝ) (k : ℝ) :=
        (hf_cont _ _ hk_pos hk_le).intervalIntegrable_of_Icc hk_le
      have h2 : IntervalIntegrable f MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (hf_cont _ _ (lt_of_lt_of_le hk_pos hk_le) hk1_le).intervalIntegrable_of_Icc hk1_le
      exact intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hmain_int : ‖∫ u in (M : ℝ)..(N : ℝ), f u‖ ≤ 2 / |t| := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMN_R : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
    have hftc : ∫ u in (M : ℝ)..(N : ℝ), f u = F (N : ℝ) - F (M : ℝ) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro x hx
        rw [Set.uIcc_of_le hMN_R] at hx
        exact hasDerivAt_dirichlet_antideriv ht (ne_of_gt (lt_of_lt_of_le hM_pos hx.1))
      · exact (hf_cont _ _ hM_pos hMN_R).intervalIntegrable_of_Icc hMN_R
    rw [hftc]
    have hFN : ‖F (N : ℝ)‖ = 1 / |t| := by
      simp [F, norm_nitR, Complex.norm_real]
    have hFM : ‖F (M : ℝ)‖ = 1 / |t| := by
      simp [F, norm_nitR, Complex.norm_real]
    calc ‖F (N : ℝ) - F (M : ℝ)‖
        ≤ ‖F (N : ℝ)‖ + ‖F (M : ℝ)‖ := norm_sub_le _ _
      _ = 2 / |t| := by rw [hFN, hFM]; ring
  have htele : ∑ n ∈ Finset.Ioc M N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
      1 / (M : ℝ) - 1 / (N : ℝ) := by
    clear hstep hsum_int hmain_int
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk, ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hdiff : ∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n =
      (∫ u in (M : ℝ)..(N : ℝ), f u) +
        ∑ n ∈ Finset.Ioc M N, (f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u) := by
    rw [← hsum_int, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [f, nitR_nat]
  rw [hdiff]
  have herr_sum :
      ‖∑ n ∈ Finset.Ioc M N, (f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u)‖ ≤
        (1 + |t|) / (M : ℝ) := by
    calc ‖∑ n ∈ Finset.Ioc M N, (f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u)‖
        ≤ ∑ n ∈ Finset.Ioc M N, ‖f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc M N, (1 + |t|) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = (1 + |t|) * ∑ n ∈ Finset.Ioc M N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (1 + |t|) * (1 / (M : ℝ) - 1 / (N : ℝ)) := by rw [htele]
      _ ≤ (1 + |t|) * (1 / (M : ℝ)) := by
          have h1 : 0 ≤ 1 + |t| := by positivity
          have h2 : 0 ≤ 1 / (N : ℝ) := by positivity
          nlinarith
      _ = (1 + |t|) / (M : ℝ) := by ring
  calc ‖(∫ u in (M : ℝ)..(N : ℝ), f u) +
        ∑ n ∈ Finset.Ioc M N, (f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u)‖
      ≤ ‖∫ u in (M : ℝ)..(N : ℝ), f u‖ +
          ‖∑ n ∈ Finset.Ioc M N, (f (n : ℝ) - ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f u)‖ :=
        norm_add_le _ _
    _ ≤ 2 / |t| + (1 + |t|) / (M : ℝ) := add_le_add hmain_int herr_sum
    _ ≤ 2 * (1 / |t| + (1 + |t|) / (M : ℝ)) := by
        have hnonneg : 0 ≤ (1 + |t|) / (M : ℝ) := by positivity
        have h2t : 2 * (1 / |t|) = 2 / |t| := by ring
        linarith

/-
## Section 3: Summation by parts (Abel summation) & Kusmin–Landau
-/

private lemma abel_identity_Ioc (M N : ℕ) (hMN : M < N) (w : ℕ → ℝ) (z : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc M N, (w n : ℂ) * z n =
      (w N : ℂ) * (∑ k ∈ Finset.Ioc M N, z k) -
        ∑ n ∈ Finset.Ico (M + 1) N,
          (((w (n + 1) - w n : ℝ) : ℂ)) * (∑ k ∈ Finset.Ioc M n, z k) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc M (M + 1) = {M + 1} := by ext x; simp
    simp [h1]
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih]
    rw [Finset.sum_Ico_succ_top hm]
    rw [Finset.sum_Ioc_succ_top (by omega)]
    push_cast
    ring

private lemma sum_Ico_sub_eq (a b : ℕ) (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico a b, (g (n + 1) - g n) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

lemma abel_summation_Ioc {M N : ℕ} (hMN : M ≤ N) (w : ℕ → ℝ) (z : ℕ → ℂ)
    {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hw_bd : ∀ n ∈ Finset.Ioc M N, 0 ≤ w n ∧ w n ≤ W)
    (hw_mono : (∀ m n, M < m → m ≤ n → n ≤ N → w m ≤ w n) ∨
      (∀ m n, M < m → m ≤ n → n ≤ N → w n ≤ w m))
    (hS : ∀ k, M ≤ k → k ≤ N → ‖∑ n ∈ Finset.Ioc M k, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M N, (w n : ℂ) * z n‖ ≤ 2 * W * B := by
  by_cases hlt : M < N
  · rw [abel_identity_Ioc M N hlt w z]
    have hterm1 : ‖(w N : ℂ) * ∑ k ∈ Finset.Ioc M N, z k‖ ≤ W * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hwN := hw_bd N (Finset.mem_Ioc.mpr ⟨hlt, le_refl N⟩)
      rw [abs_of_nonneg hwN.1]
      exact mul_le_mul hwN.2 (hS N hMN (le_refl N)) (norm_nonneg _) hW
    have hvar : ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| ≤ W := by
      have hwM1 := hw_bd (M + 1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self M, hlt⟩)
      have hwN := hw_bd N (Finset.mem_Ioc.mpr ⟨hlt, le_refl N⟩)
      rcases hw_mono with hinc | hdec
      · have hcongr : ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| =
            ∑ n ∈ Finset.Ico (M + 1) N, (w (n + 1) - w n) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          rw [abs_of_nonneg]
          linarith [hinc n (n + 1) (by omega) (Nat.le_succ n) (by omega)]
        rw [hcongr, sum_Ico_sub_eq (M + 1) N hlt w]
        linarith [hwM1.1, hwN.2]
      · have hcongr : ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| =
            ∑ n ∈ Finset.Ico (M + 1) N, (-(w (n + 1)) - (-(w n))) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          rw [abs_of_nonpos]
          · ring
          · linarith [hdec n (n + 1) (by omega) (Nat.le_succ n) (by omega)]
        rw [hcongr, sum_Ico_sub_eq (M + 1) N hlt (fun n ↦ -w n)]
        linarith [hwM1.2, hwN.1]
    have hterm2 : ‖∑ n ∈ Finset.Ico (M + 1) N,
        (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖ ≤ W * B := by
      calc ‖∑ n ∈ Finset.Ico (M + 1) N,
            (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖
          ≤ ∑ n ∈ Finset.Ico (M + 1) N,
              ‖(((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n| * B := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [Finset.mem_Ico] at hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hS n (by omega) (by omega)) (abs_nonneg _)
        _ = (∑ n ∈ Finset.Ico (M + 1) N, |w (n + 1) - w n|) * B := by
            rw [← Finset.sum_mul]
        _ ≤ W * B := mul_le_mul_of_nonneg_right hvar hB
    calc ‖(w N : ℂ) * ∑ k ∈ Finset.Ioc M N, z k -
          ∑ n ∈ Finset.Ico (M + 1) N,
            (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖
        ≤ ‖(w N : ℂ) * ∑ k ∈ Finset.Ioc M N, z k‖ +
            ‖∑ n ∈ Finset.Ico (M + 1) N,
              (((w (n + 1) - w n : ℝ) : ℂ)) * ∑ k ∈ Finset.Ioc M n, z k‖ :=
          norm_sub_le _ _
      _ ≤ W * B + W * B := add_le_add hterm1 hterm2
      _ = 2 * W * B := by ring
  · have heq : M = N := by omega
    subst heq
    simp only [Finset.Ioc_eq_empty_of_le (le_refl M), Finset.sum_empty, norm_zero]
    positivity

private lemma sin_pi_ge_two_mul_theta {x θ : ℝ} (hθ : 0 < θ) (hx1 : θ ≤ x) (hx2 : x ≤ 1 - θ) :
    2 * θ ≤ Real.sin (Real.pi * x) := by
  by_cases hhalf : x ≤ 1 / 2
  · have h0 : 0 ≤ Real.pi * x := by nlinarith [Real.pi_pos]
    have h1 : Real.pi * x ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h0 h1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    linarith
  · push Not at hhalf
    have h0 : 0 ≤ Real.pi * (1 - x) := by nlinarith [Real.pi_pos]
    have h1 : Real.pi * (1 - x) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h0 h1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    have hsym : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      have : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
      rw [this, Real.sin_pi_sub]
    linarith

private lemma cot_pi_antitone {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    Real.cos (Real.pi * y) / Real.sin (Real.pi * y) ≤
      Real.cos (Real.pi * x) / Real.sin (Real.pi * x) := by
  have hsx : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsy : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsy hsx]
  have hsub : Real.cos (Real.pi * x) * Real.sin (Real.pi * y) -
      Real.cos (Real.pi * y) * Real.sin (Real.pi * x) =
      Real.sin (Real.pi * (y - x)) := by
    have : Real.pi * (y - x) = Real.pi * y - Real.pi * x := by ring
    rw [this, Real.sin_sub]
    ring
  have hnonneg : 0 ≤ Real.sin (Real.pi * (y - x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

private lemma cot_factor_mul_exp2piI_sub_one {x : ℝ} (hsin : Real.sin (Real.pi * x) ≠ 0) :
    (-(1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ)) *
      (exp2piI x - 1) = 1 := by
  unfold exp2piI
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * (Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_mul_I]
  set s : ℂ := (Real.sin (Real.pi * x) : ℂ)
  set c : ℂ := (Real.cos (Real.pi * x) : ℂ)
  have hcos : Complex.cos ((2 * (Real.pi * x) : ℝ) : ℂ) = 1 - 2 * s ^ 2 := by
    rw [← Complex.ofReal_cos, Real.cos_two_mul']
    have : Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2 =
        1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
    rw [this]
    simp only [s, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow]
  have hsin2 : Complex.sin ((2 * (Real.pi * x) : ℝ) : ℂ) = 2 * s * c := by
    rw [← Complex.ofReal_sin, Real.sin_two_mul]
    simp only [s, c, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hcos, hsin2]
  have hsinC : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hpyth : s ^ 2 + c ^ 2 = 1 := by
    simp only [s, c]
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * x)
  rw [Complex.ofReal_div]
  change (-(1 / 2 : ℂ) - Complex.I / 2 * (c / s)) * (1 - 2 * s ^ 2 + 2 * s * c * Complex.I - 1) = 1
  field_simp [hsinC]
  linear_combination 2 * s * hpyth - 2 * s * c ^ 2 * Complex.I_sq

private lemma sum_Ico_parts (a b : ℕ) (hab : a < b) (c s : ℕ → ℂ) :
    ∑ n ∈ Finset.Ico a b, c n * (s (n + 1) - s n) =
      c (b - 1) * s b - c a * s a -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
    ring
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    have hm1 : a ≤ m - 1 := by omega
    have hsplit : Finset.Ico a m = insert (m - 1) (Finset.Ico a (m - 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : m - 1 ∉ Finset.Ico a (m - 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hsucc : m - 1 + 1 = m := by omega
    rw [hsucc]
    ring

lemma kusmin_landau {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) {θ : ℝ}
    (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ_bd : ∀ n ∈ Finset.Ico a b, θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - θ)
    (hΔ_mono : ∀ m n, a ≤ m → m ≤ n → n < b → f (m + 1) - f m ≤ f (n + 1) - f n) :
    ‖∑ n ∈ Finset.Icc a b, exp2piI (f n)‖ ≤ 2 / θ := by
  by_cases hlt : a < b
  · let Δ : ℕ → ℝ := fun n ↦ f (n + 1) - f n
    let s : ℕ → ℂ := fun n ↦ exp2piI (f n)
    let cotΔ : ℕ → ℝ := fun n ↦ Real.cos (Real.pi * Δ n) / Real.sin (Real.pi * Δ n)
    let c : ℕ → ℂ := fun n ↦ -(1 / 2 : ℂ) - (Complex.I / 2) * (cotΔ n : ℂ)
    have hcot_bd : ∀ n ∈ Finset.Ico a b, |cotΔ n| ≤ 1 / (2 * θ) := by
      intro n hn
      have hbd := hΔ_bd n hn
      have hsin : 2 * θ ≤ Real.sin (Real.pi * Δ n) := sin_pi_ge_two_mul_theta hθ hbd.1 hbd.2
      have hsin_pos : 0 < Real.sin (Real.pi * Δ n) := by linarith
      simp only [cotΔ, abs_div, abs_of_pos hsin_pos]
      calc |Real.cos (Real.pi * Δ n)| / Real.sin (Real.pi * Δ n)
          ≤ 1 / Real.sin (Real.pi * Δ n) := by
            gcongr
            exact Real.abs_cos_le_one _
        _ ≤ 1 / (2 * θ) := by
            gcongr
    have hc_bd : ∀ n ∈ Finset.Ico a b, ‖c n‖ ≤ 1 / 2 + 1 / (4 * θ) := by
      intro n hn
      calc ‖-(1 / 2 : ℂ) - (Complex.I / 2) * (cotΔ n : ℂ)‖
          ≤ ‖-(1 / 2 : ℂ)‖ + ‖(Complex.I / 2) * (cotΔ n : ℂ)‖ := norm_sub_le _ _
        _ = 1 / 2 + (1 / 2) * |cotΔ n| := by
            simp [Complex.norm_real]
        _ ≤ 1 / 2 + (1 / 2) * (1 / (2 * θ)) := by
            gcongr
            exact hcot_bd n hn
        _ = 1 / 2 + 1 / (4 * θ) := by ring
    have hrewrite : ∑ n ∈ Finset.Ico a b, s n =
        ∑ n ∈ Finset.Ico a b, c n * (s (n + 1) - s n) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hbd := hΔ_bd n hn
      have hsin_pos : 0 < Real.sin (Real.pi * Δ n) := by
        linarith [sin_pi_ge_two_mul_theta hθ hbd.1 hbd.2]
      have hs_diff : s (n + 1) - s n = s n * (exp2piI (Δ n) - 1) := by
        simp only [s, Δ]
        have hf : f (n + 1) = f n + (f (n + 1) - f n) := by ring
        conv_lhs => rw [hf, exp2piI_add]
        ring
      rw [hs_diff, ← mul_assoc, mul_comm (c n) (s n), mul_assoc,
        cot_factor_mul_exp2piI_sub_one (ne_of_gt hsin_pos), mul_one]
    have hsplit : ∑ n ∈ Finset.Icc a b, s n = (∑ n ∈ Finset.Ico a b, s n) + s b := by
      have hset : Finset.Icc a b = insert b (Finset.Ico a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
    rw [show (∑ n ∈ Finset.Icc a b, exp2piI (f n)) = ∑ n ∈ Finset.Icc a b, s n from rfl,
      hsplit, hrewrite, sum_Ico_parts a b hlt c s]
    have ha_mem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_refl a, hlt⟩
    have hbm1_mem : b - 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsum_diff : ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖ ≤
        1 / (2 * θ) := by
      have hnorm_step : ∀ n ∈ Finset.Ico a (b - 1),
          ‖(c (n + 1) - c n) * s (n + 1)‖ = (1 / 2) * (cotΔ n - cotΔ (n + 1)) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hdiff_c : c (n + 1) - c n =
            (Complex.I / 2) * (((cotΔ n - cotΔ (n + 1) : ℝ) : ℂ)) := by
          simp only [c]
          push_cast
          ring
        rw [hdiff_c, norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs]
        have hs1 : ‖s (n + 1)‖ = 1 := norm_exp2piI _
        rw [hs1, mul_one]
        have hbd1 := hΔ_bd n (Finset.mem_Ico.mpr ⟨hn.1, by omega⟩)
        have hbd2 := hΔ_bd (n + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        have hmono := hΔ_mono n (n + 1) hn.1 (Nat.le_succ n) (by omega)
        have hcot_le : cotΔ (n + 1) ≤ cotΔ n :=
          cot_pi_antitone (by linarith) hmono (by linarith)
        rw [abs_of_nonneg (by linarith)]
      calc ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖
          ≤ ∑ n ∈ Finset.Ico a (b - 1), ‖(c (n + 1) - c n) * s (n + 1)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ico a (b - 1), (1 / 2) * (cotΔ n - cotΔ (n + 1)) :=
            Finset.sum_congr rfl hnorm_step
        _ = (1 / 2) * ∑ n ∈ Finset.Ico a (b - 1), ((-cotΔ (n + 1)) - (-cotΔ n)) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun n _ ↦ by ring
        _ = (1 / 2) * (cotΔ a - cotΔ (b - 1)) := by
            rw [sum_Ico_sub_eq a (b - 1) (by omega) (fun n ↦ -cotΔ n)]
            ring
        _ ≤ (1 / 2) * (|cotΔ a| + |cotΔ (b - 1)|) := by
            have h1 := le_abs_self (cotΔ a)
            have h2 := neg_le_abs (cotΔ (b - 1))
            linarith
        _ ≤ (1 / 2) * (1 / (2 * θ) + 1 / (2 * θ)) := by
            gcongr
            · exact hcot_bd a ha_mem
            · exact hcot_bd (b - 1) hbm1_mem
        _ = 1 / (2 * θ) := by ring
    have hsb : ‖s b‖ = 1 := norm_exp2piI _
    have hsa : ‖s a‖ = 1 := norm_exp2piI _
    have hcb : ‖c (b - 1) * s b‖ ≤ 1 / 2 + 1 / (4 * θ) := by
      rw [norm_mul, hsb, mul_one]; exact hc_bd (b - 1) hbm1_mem
    have hca : ‖c a * s a‖ ≤ 1 / 2 + 1 / (4 * θ) := by
      rw [norm_mul, hsa, mul_one]; exact hc_bd a ha_mem
    have htri1 : ‖c (b - 1) * s b - c a * s a -
        ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1) + s b‖ ≤
        ‖c (b - 1) * s b‖ + ‖c a * s a‖ +
          ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖ + ‖s b‖ := by
      calc ‖c (b - 1) * s b - c a * s a -
            ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1) + s b‖
          ≤ ‖c (b - 1) * s b - c a * s a -
              ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖ + ‖s b‖ :=
            norm_add_le _ _
        _ ≤ (‖c (b - 1) * s b - c a * s a‖ +
              ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖) + ‖s b‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (‖c (b - 1) * s b‖ + ‖c a * s a‖ +
              ‖∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) * s (n + 1)‖) + ‖s b‖ := by
            gcongr; exact norm_sub_le _ _
        _ = _ := by ring
    have h2le : (2 : ℝ) ≤ 1 / θ := by
      rw [le_div_iff₀ hθ]; linarith
    have hfinal : (1 / 2 + 1 / (4 * θ)) + (1 / 2 + 1 / (4 * θ)) + 1 / (2 * θ) + 1 = 2 + 1 / θ := by
      field_simp; ring
    have h2div : 2 / θ = 1 / θ + 1 / θ := by ring
    linarith
  · have heq : a = b := by omega
    subst heq
    simp only [Finset.Icc_self, Finset.sum_singleton, norm_exp2piI]
    rw [le_div_iff₀ hθ]
    linarith

/-
## Section 4: van der Corput 2nd derivative test (`vdc_2nd_deriv`)
-/

private lemma vdc_2nd_diff {M N : ℕ} (hMN : M ≤ N) (f : ℕ → ℝ) {lam R : ℝ}
    (hlam : 0 < lam) (hR : 1 ≤ R)
    (hstep : ∀ n, M + 1 ≤ n → n + 1 ≤ N - 1 →
      lam ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n))
    (hspan : M + 2 ≤ N →
      (f N - f (N - 1)) - (f (M + 2) - f (M + 1)) ≤ R * lam * ((N - M : ℕ) : ℝ)) :
    ‖∑ n ∈ Finset.Ioc M N, exp2piI (f n)‖ ≤
      16 * R * (((N - M : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  by_cases hlam_big : 1 / 4 ≤ lam
  · have hsqrt : 1 / 2 ≤ Real.sqrt lam := by
      have h1 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h1]
      exact Real.sqrt_le_sqrt hlam_big
    calc ‖∑ n ∈ Finset.Ioc M N, exp2piI (f n)‖
        ≤ ∑ n ∈ Finset.Ioc M N, ‖exp2piI (f n)‖ := norm_sum_le _ _
      _ = ((N - M : ℕ) : ℝ) := by simp [norm_exp2piI]
      _ ≤ 16 * R * (((N - M : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
          have h1 : 0 ≤ 1 / Real.sqrt lam := by positivity
          have h2 : ((N - M : ℕ) : ℝ) ≤ 2 * (((N - M : ℕ) : ℝ) * Real.sqrt lam) := by nlinarith
          nlinarith
  · push Not at hlam_big
    set θ : ℝ := Real.sqrt lam with hθ_def
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hlam
    have hθ_lt : θ < 1 / 2 := by
      have h1 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h1]
      exact Real.sqrt_lt_sqrt (le_of_lt hlam) hlam_big
    have hθ_sq : θ ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
    have h1_le_inv : 1 ≤ 1 / θ := by
      rw [le_div_iff₀ hθ_pos]; linarith
    by_cases hsmall : N < M + 2
    · by_cases heq : M = N
      · subst heq
        simp only [Finset.Ioc_eq_empty_of_le (le_refl M), Finset.sum_empty, norm_zero]
        positivity
      · have hN1 : N = M + 1 := by omega
        subst hN1
        have hsing : Finset.Ioc M (M + 1) = {M + 1} := by ext x; simp
        simp only [hsing, Finset.sum_singleton, norm_exp2piI]
        have h0 : 0 ≤ (((M + 1 - M : ℕ) : ℝ) * θ) := by positivity
        nlinarith
    · push Not at hsmall
      let Δ : ℕ → ℝ := fun n ↦ f (n + 1) - f n
      -- Step growth of `Δ` on `Ioc M (N - 1)`
      have hΔ_growth : ∀ p q, M + 1 ≤ p → p ≤ q → q ≤ N - 1 →
          lam * ((q - p : ℕ) : ℝ) ≤ Δ q - Δ p := by
        intro p q hp hpq hq
        induction q, hpq using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hih := ih (by omega)
          have h1 := hstep k (by omega) (by omega)
          have hsub : ((k + 1 - p : ℕ) : ℝ) = ((k - p : ℕ) : ℝ) + 1 := by
            have : k + 1 - p = (k - p) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hsub]
          dsimp only [Δ] at hih ⊢
          linarith
      have hΔ_mono : ∀ p q, M + 1 ≤ p → p ≤ q → q ≤ N - 1 → Δ p ≤ Δ q := by
        intro p q hp hpq hq
        have hg := hΔ_growth p q hp hpq hq
        have h0 : 0 ≤ lam * ((q - p : ℕ) : ℝ) := by positivity
        linarith
      set S : Finset ℕ := Finset.Ioc M (N - 1) with hS_def
      have hsplit_N : Finset.Ioc M N = insert N S := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, S]; omega
      have hN_notmem : N ∉ S := by simp [S]; omega
      set m0 : ℤ := ⌊Δ (M + 1)⌋ with hm0_def
      set m1 : ℤ := ⌊Δ (N - 1)⌋ + 1 with hm1_def
      let cls : ℕ → ℤ × Bool := fun n ↦
        let m : ℤ := ⌊Δ n⌋
        if Δ n < (m : ℝ) + θ then (m, true)
        else if Δ n ≤ (m : ℝ) + 1 - θ then (m, false)
        else (m + 1, true)
      have hmaps : ∀ n ∈ S, cls n ∈ (Finset.Icc m0 m1) ×ˢ ({true, false} : Finset Bool) := by
        intro n hn
        rw [Finset.mem_Ioc] at hn
        have hlo : Δ (M + 1) ≤ Δ n := hΔ_mono (M + 1) n (le_refl _) (by omega) hn.2
        have hhi : Δ n ≤ Δ (N - 1) := hΔ_mono n (N - 1) (by omega) hn.2 (le_refl _)
        have hfl_lo : m0 ≤ ⌊Δ n⌋ := Int.floor_mono hlo
        have hfl_hi : ⌊Δ n⌋ ≤ ⌊Δ (N - 1)⌋ := Int.floor_mono hhi
        simp only [cls, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]
        split_ifs <;> refine ⟨⟨by omega, by omega⟩, by simp⟩
      have hfiber_sum : ∑ n ∈ S, exp2piI (f n) =
          ∑ p ∈ (Finset.Icc m0 m1) ×ˢ ({true, false} : Finset Bool),
            ∑ n ∈ S.filter (fun n ↦ cls n = p), exp2piI (f n) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      -- Bound each `(m, true)` fiber (near-integer points)
      have htrue_bd : ∀ m : ℤ,
          ‖∑ n ∈ S.filter (fun n ↦ cls n = (m, true)), exp2piI (f n)‖ ≤ 3 / θ := by
        intro m
        set F := S.filter (fun n ↦ cls n = (m, true))
        by_cases hne : F.Nonempty
        · have hmem_bd : ∀ n ∈ F, (m : ℝ) - θ < Δ n ∧ Δ n < (m : ℝ) + θ := by
            intro n hn
            simp only [F, Finset.mem_filter, cls] at hn
            have hfl_le : (⌊Δ n⌋ : ℝ) ≤ Δ n := Int.floor_le (Δ n)
            have hfl_lt : Δ n < (⌊Δ n⌋ : ℝ) + 1 := Int.lt_floor_add_one (Δ n)
            rcases hn with ⟨_, hcls⟩
            split_ifs at hcls with h1 h2
            · have hm_eq : ⌊Δ n⌋ = m := by simpa using congrArg Prod.fst hcls
              rw [← hm_eq]
              exact ⟨by linarith, h1⟩
            · simp at hcls
            · have hm_eq : ⌊Δ n⌋ + 1 = m := by simpa using congrArg Prod.fst hcls
              have hmR : (m : ℝ) = (⌊Δ n⌋ : ℝ) + 1 := by exact_mod_cast hm_eq.symm
              push Not at h2
              exact ⟨by linarith, by linarith⟩
          let p := F.min' hne
          let q := F.max' hne
          have hpF : p ∈ F := Finset.min'_mem F hne
          have hqF : q ∈ F := Finset.max'_mem F hne
          have hpS : p ∈ S := (Finset.mem_filter.mp hpF).1
          have hqS : q ∈ S := (Finset.mem_filter.mp hqF).1
          have hpq : p ≤ q := Finset.min'_le F q hqF
          have hsub : F ⊆ Finset.Icc p q := by
            intro x hx
            exact Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
          have hcard : F.card ≤ q - p + 1 := by
            calc F.card ≤ (Finset.Icc p q).card := Finset.card_le_card hsub
              _ = q + 1 - p := Nat.card_Icc p q
              _ = q - p + 1 := by omega
          have hgrowth := hΔ_growth p q (by have := (Finset.mem_Ioc.mp hpS).1; omega) hpq
            (Finset.mem_Ioc.mp hqS).2
          have hp_bd := hmem_bd p hpF
          have hq_bd := hmem_bd q hqF
          have hqp_le : ((q - p : ℕ) : ℝ) ≤ 2 / θ := by
            have hlt2 : lam * ((q - p : ℕ) : ℝ) < 2 * θ := by linarith
            rw [← hθ_sq] at hlt2
            have h1 : θ * ((q - p : ℕ) : ℝ) < 2 := by nlinarith
            rw [le_div_iff₀ hθ_pos]
            linarith
          calc ‖∑ n ∈ F, exp2piI (f n)‖
              ≤ ∑ n ∈ F, ‖exp2piI (f n)‖ := norm_sum_le _ _
            _ = (F.card : ℝ) := by simp [norm_exp2piI]
            _ ≤ ((q - p + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
            _ = ((q - p : ℕ) : ℝ) + 1 := by push_cast; ring
            _ ≤ 2 / θ + 1 := by linarith
            _ ≤ 3 / θ := by
                have : 2 / θ + 1 / θ = 3 / θ := by ring
                linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp only [Finset.sum_empty, norm_zero]
          positivity
      -- Bound each `(m, false)` fiber (away-from-integer points) via Kusmin–Landau
      have hfalse_bd : ∀ m : ℤ,
          ‖∑ n ∈ S.filter (fun n ↦ cls n = (m, false)), exp2piI (f n)‖ ≤ 2 / θ := by
        intro m
        set F := S.filter (fun n ↦ cls n = (m, false))
        by_cases hne : F.Nonempty
        · have hmem_iff : ∀ n ∈ S, n ∈ F ↔ (m : ℝ) + θ ≤ Δ n ∧ Δ n ≤ (m : ℝ) + 1 - θ := by
            intro n hnS
            simp only [F, Finset.mem_filter, cls, hnS, true_and]
            constructor
            · intro hcls
              split_ifs at hcls with h1 h2
              · simp at hcls
              · have hm_eq : ⌊Δ n⌋ = m := by simpa using congrArg Prod.fst hcls
                rw [← hm_eq]
                exact ⟨by linarith, h2⟩
              · simp at hcls
            · rintro ⟨h1, h2⟩
              have hfl : ⌊Δ n⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
              rw [hfl, ite_eq_right (by linarith), ite_eq_left h2]
          let p := F.min' hne
          let q := F.max' hne
          have hpF : p ∈ F := Finset.min'_mem F hne
          have hqF : q ∈ F := Finset.max'_mem F hne
          have hpS : p ∈ S := (Finset.mem_filter.mp hpF).1
          have hqS : q ∈ S := (Finset.mem_filter.mp hqF).1
          have hpq : p ≤ q := Finset.min'_le F q hqF
          have hF_eq : F = Finset.Icc p q := by
            ext x
            constructor
            · intro hx
              exact Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
            · intro hx
              rw [Finset.mem_Icc] at hx
              have hxS : x ∈ S := by
                rw [Finset.mem_Ioc] at hpS hqS ⊢
                omega
              rw [hmem_iff x hxS]
              have hp_bd := (hmem_iff p hpS).mp hpF
              have hq_bd := (hmem_iff q hqS).mp hqF
              have h1 := hΔ_mono p x (by have := (Finset.mem_Ioc.mp hpS).1; omega) hx.1
                (Finset.mem_Ioc.mp hxS).2
              have h2 := hΔ_mono x q (by have := (Finset.mem_Ioc.mp hxS).1; omega) hx.2
                (Finset.mem_Ioc.mp hqS).2
              exact ⟨by linarith, by linarith⟩
          rw [hF_eq]
          let g : ℕ → ℝ := fun n ↦ f n - (m : ℝ) * (n : ℝ)
          have hcongr : ∑ n ∈ Finset.Icc p q, exp2piI (f n) =
              ∑ n ∈ Finset.Icc p q, exp2piI (g n) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp only [g]
            have : (m : ℝ) * (n : ℝ) = ((m * (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
            rw [this, exp2piI_sub_int]
          rw [hcongr]
          apply kusmin_landau hpq g hθ_pos (le_of_lt hθ_lt)
          · intro n hn
            rw [Finset.mem_Ico] at hn
            have hnS : n ∈ S := by
              rw [Finset.mem_Ioc] at hpS hqS ⊢; omega
            have hnF : n ∈ F := by rw [hF_eq]; exact Finset.mem_Icc.mpr ⟨hn.1, le_of_lt hn.2⟩
            have hbd := (hmem_iff n hnS).mp hnF
            have hg : g (n + 1) - g n = Δ n - (m : ℝ) := by
              simp only [g, Δ]; push_cast; ring
            rw [hg]
            exact ⟨by linarith, by linarith⟩
          · intro x y hx hxy hy
            have hgx : g (x + 1) - g x = Δ x - (m : ℝ) := by simp only [g, Δ]; push_cast; ring
            have hgy : g (y + 1) - g y = Δ y - (m : ℝ) := by simp only [g, Δ]; push_cast; ring
            rw [hgx, hgy]
            have hp_lo := (Finset.mem_Ioc.mp hpS).1
            have hq_hi := (Finset.mem_Ioc.mp hqS).2
            linarith [hΔ_mono x y (by omega) hxy (by omega)]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp only [Finset.sum_empty, norm_zero]
          positivity
      -- Combine fiber bounds
      have hS_bd : ‖∑ n ∈ S, exp2piI (f n)‖ ≤ ((Finset.Icc m0 m1).card : ℝ) * (5 / θ) := by
        rw [hfiber_sum, Finset.sum_product]
        calc ‖∑ m ∈ Finset.Icc m0 m1,
              ∑ b ∈ ({true, false} : Finset Bool),
                ∑ n ∈ S.filter (fun n ↦ cls n = (m, b)), exp2piI (f n)‖
            ≤ ∑ m ∈ Finset.Icc m0 m1,
                ‖∑ b ∈ ({true, false} : Finset Bool),
                  ∑ n ∈ S.filter (fun n ↦ cls n = (m, b)), exp2piI (f n)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Icc m0 m1, (5 / θ) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [Finset.sum_pair (by decide : true ≠ false)]
              calc ‖(∑ n ∈ S.filter (fun n ↦ cls n = (m, true)), exp2piI (f n)) +
                    ∑ n ∈ S.filter (fun n ↦ cls n = (m, false)), exp2piI (f n)‖
                  ≤ ‖∑ n ∈ S.filter (fun n ↦ cls n = (m, true)), exp2piI (f n)‖ +
                      ‖∑ n ∈ S.filter (fun n ↦ cls n = (m, false)), exp2piI (f n)‖ :=
                    norm_add_le _ _
                _ ≤ 3 / θ + 2 / θ := add_le_add (htrue_bd m) (hfalse_bd m)
                _ = 5 / θ := by ring
          _ = ((Finset.Icc m0 m1).card : ℝ) * (5 / θ) := by simp
      have hm_le : m0 ≤ m1 := by
        have hlo : Δ (M + 1) ≤ Δ (N - 1) := hΔ_mono (M + 1) (N - 1) (le_refl _) (by omega) (le_refl _)
        have := Int.floor_mono hlo
        omega
      have hcard_m : ((Finset.Icc m0 m1).card : ℝ) ≤ R * lam * ((N - M : ℕ) : ℝ) + 3 := by
        have hcardZ : ((Finset.Icc m0 m1).card : ℤ) = m1 + 1 - m0 := by
          rw [Int.card_Icc]
          exact Int.toNat_of_nonneg (by omega)
        have hcardR : ((Finset.Icc m0 m1).card : ℝ) = (m1 : ℝ) + 1 - (m0 : ℝ) := by
          exact_mod_cast hcardZ
        rw [hcardR]
        have h1 : (⌊Δ (N - 1)⌋ : ℝ) ≤ Δ (N - 1) := Int.floor_le _
        have h2 : Δ (M + 1) - 1 < (⌊Δ (M + 1)⌋ : ℝ) := by linarith [Int.lt_floor_add_one (Δ (M + 1))]
        have hsp := hspan hsmall
        have hN_eq : N - 1 + 1 = N := by omega
        have hΔ_N : Δ (N - 1) = f N - f (N - 1) := by simp only [Δ, hN_eq]
        have hΔ_M : Δ (M + 1) = f (M + 2) - f (M + 1) := rfl
        simp only [hm0_def, hm1_def, Int.cast_add, Int.cast_one]
        linarith
      rw [hsplit_N, Finset.sum_insert hN_notmem]
      calc ‖exp2piI (f N) + ∑ n ∈ S, exp2piI (f n)‖
          ≤ ‖exp2piI (f N)‖ + ‖∑ n ∈ S, exp2piI (f n)‖ := norm_add_le _ _
        _ ≤ 1 + ((Finset.Icc m0 m1).card : ℝ) * (5 / θ) := by
            rw [norm_exp2piI]; linarith
        _ ≤ 1 / θ + (R * lam * ((N - M : ℕ) : ℝ) + 3) * (5 / θ) := by
            have h5 : 0 ≤ 5 / θ := by positivity
            nlinarith
        _ = 5 * R * ((N - M : ℕ) : ℝ) * θ + 16 / θ := by
            rw [← hθ_sq]
            field_simp [ne_of_gt hθ_pos]
            ring
        _ ≤ 16 * R * (((N - M : ℕ) : ℝ) * θ + 1 / θ) := by
            have h0 : 0 ≤ ((N - M : ℕ) : ℝ) * θ := by positivity
            have h1 : 0 ≤ 1 / θ := by positivity
            have h16 : 16 / θ = 16 * (1 / θ) := by ring
            nlinarith

private lemma constant_sign_on_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc a b)) {lam : ℝ} (hlam : 0 < lam)
    (habs : ∀ x ∈ Set.Icc a b, lam ≤ |g x|) :
    (∀ x ∈ Set.Icc a b, lam ≤ g x) ∨ (∀ x ∈ Set.Icc a b, lam ≤ -g x) := by
  have ha : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
  rcases le_total 0 (g a) with hga | hga
  · left
    intro x hx
    have hgx_pos : 0 < g x := by
      by_contra hle
      push Not at hle
      have hga_pos : 0 < g a := by
        have := habs a ha
        rw [abs_of_nonneg hga] at this
        linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g x) (g a) := ⟨hle, le_of_lt hga_pos⟩
      have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' hx.1 (hcont.mono hsub) h0_mem
      have := habs c (hsub hc)
      rw [hgc, abs_zero] at this
      linarith
    have := habs x hx
    rwa [abs_of_pos hgx_pos] at this
  · right
    intro x hx
    have hgx_neg : g x < 0 := by
      by_contra hge
      push Not at hge
      have hga_neg : g a < 0 := by
        have := habs a ha
        rw [abs_of_nonpos hga] at this
        linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g a) (g x) := ⟨le_of_lt hga_neg, hge⟩
      have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hx.1 (hcont.mono hsub) h0_mem
      have := habs c (hsub hc)
      rw [hgc, abs_zero] at this
      linarith
    have := habs x hx
    rwa [abs_of_neg hgx_neg] at this

private lemma continuousAt_iteratedDeriv_of_contDiffAt {k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ k f x) : ContinuousAt (iteratedDeriv k f) x := by
  have h1 := hf.continuousAt_iteratedFDeriv (le_refl (k : WithTop ℕ∞))
  have h2 : iteratedDeriv k f =
      (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ ↦ L (fun _ ↦ 1)) ∘
        iteratedFDeriv ℝ k f := by
    ext y; exact iteratedDeriv_eq_iteratedFDeriv
  rw [h2]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)).continuous.continuousAt.comp h1

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt (k : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hdiffF : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
    hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hcomp : DifferentiableAt ℝ (iteratedDeriv k f) x := by
    have h2 : iteratedDeriv k f =
        (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ ↦ L (fun _ ↦ 1)) ∘
          iteratedFDeriv ℝ k f := by
      ext y; exact iteratedDeriv_eq_iteratedFDeriv
    rw [h2]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)).differentiableAt.comp
      x hdiffF
  rw [iteratedDeriv_succ]
  exact hcomp.hasDerivAt

private lemma vdc_2nd_deriv_pos {M N : ℕ} (hMN : M ≤ N) (f : ℝ → ℝ) {lam R : ℝ}
    (hlam : 0 < lam) (hR : 1 ≤ R)
    (hdiff : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ 2 f x)
    (hbd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ R * lam) :
    ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤
      16 * R * (((N - M : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  have hderiv1 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f (deriv f x) x := by
    intro x hx
    exact ((hdiff x hx).differentiableAt (by norm_num)).hasDerivAt
  have hderiv2 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    intro x hx
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiffAt 1 (hdiff x hx)
  have hstep_exact : ∀ x : ℝ, (M : ℝ) ≤ x → x + 2 ≤ (N : ℝ) →
      lam ≤ (f (x + 2) - f (x + 1)) - (f (x + 1) - f x) ∧
        (f (x + 2) - f (x + 1)) - (f (x + 1) - f x) ≤ R * lam := by
    intro x hx1 hx2
    let h : ℝ → ℝ := fun u ↦ f (u + 1) - f u
    have hh_deriv : ∀ u ∈ Set.Icc x (x + 1), HasDerivAt h (deriv f (u + 1) - deriv f u) u := by
      intro u hu
      have hu1 : u ∈ Set.Icc (M : ℝ) (N : ℝ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu2 : u + 1 ∈ Set.Icc (M : ℝ) (N : ℝ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hd1 : HasDerivAt (fun v ↦ f (v + 1)) (deriv f (u + 1)) u := by
        have hcomp := (hderiv1 (u + 1) hu2).comp u ((hasDerivAt_id u).add_const (1 : ℝ))
        simpa [Function.comp_def, mul_one] using hcomp
      exact hd1.sub (hderiv1 u hu1)
    have hh_cont : ContinuousOn h (Set.Icc x (x + 1)) :=
      fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope h (fun u ↦ deriv f (u + 1) - deriv f u)
      (by linarith : x < x + 1) hh_cont (fun u hu ↦ hh_deriv u ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
    have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Icc (M : ℝ) (N : ℝ) := by
      intro u hu; exact ⟨by linarith [hξ.1, hu.1], by linarith [hξ.2, hu.2]⟩
    have hdf_cont : ContinuousOn (deriv f) (Set.Icc ξ (ξ + 1)) :=
      fun u hu ↦ (hderiv2 u (hξ_sub hu)).continuousAt.continuousWithinAt
    obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope (deriv f) (iteratedDeriv 2 f)
      (by linarith : ξ < ξ + 1) hdf_cont
      (fun u hu ↦ hderiv2 u (hξ_sub ⟨le_of_lt hu.1, le_of_lt hu.2⟩))
    have hval : (f (x + 2) - f (x + 1)) - (f (x + 1) - f x) = iteratedDeriv 2 f η := by
      have h1 : (h (x + 1) - h x) / ((x + 1) - x) = (f (x + 2) - f (x + 1)) - (f (x + 1) - f x) := by
        simp only [h]; ring
      have h2 : (deriv f (ξ + 1) - deriv f ξ) / ((ξ + 1) - ξ) = deriv f (ξ + 1) - deriv f ξ := by
        ring
      linarith
    rw [hval]
    exact hbd η (hξ_sub ⟨le_of_lt hη.1, le_of_lt hη.2⟩)
  apply vdc_2nd_diff hMN (fun n ↦ f (n : ℝ)) hlam hR
  · intro n hn1 hn2
    have h := hstep_exact (n : ℝ) (by exact_mod_cast (by omega : M ≤ n))
      (by exact_mod_cast (by omega : n + 2 ≤ N))
    have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hc2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hc1, hc2]
    exact h.1
  · intro hsmall
    have htele : (f (N : ℝ) - f ((N - 1 : ℕ) : ℝ)) - (f ((M + 2 : ℕ) : ℝ) - f ((M + 1 : ℕ) : ℝ)) =
        ∑ n ∈ Finset.Ico (M + 1) (N - 1),
          ((f ((n + 2 : ℕ) : ℝ) - f ((n + 1 : ℕ) : ℝ)) - (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))) := by
      have h := sum_Ico_sub_eq (M + 1) (N - 1) (by omega)
        (fun n ↦ f ((n + 1 : ℕ) : ℝ) - f (n : ℝ))
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at h
      exact h.symm
    rw [htele]
    calc ∑ n ∈ Finset.Ico (M + 1) (N - 1),
          ((f ((n + 2 : ℕ) : ℝ) - f ((n + 1 : ℕ) : ℝ)) - (f ((n + 1 : ℕ) : ℝ) - f (n : ℝ)))
        ≤ ∑ _n ∈ Finset.Ico (M + 1) (N - 1), (R * lam) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Ico] at hn
          have h := hstep_exact (n : ℝ) (by exact_mod_cast (by omega : M ≤ n))
            (by exact_mod_cast (by omega : n + 2 ≤ N))
          have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          have hc2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
          rw [hc1, hc2]
          exact h.2
      _ = ((N - 1 - (M + 1) : ℕ) : ℝ) * (R * lam) := by simp
      _ ≤ ((N - M : ℕ) : ℝ) * (R * lam) := by
          have hsub : ((N - 1 - (M + 1) : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
            exact_mod_cast (by omega : N - 1 - (M + 1) ≤ N - M)
          exact mul_le_mul_of_nonneg_right hsub (by positivity)
      _ = R * lam * ((N - M : ℕ) : ℝ) := by ring

theorem vdc_2nd_deriv {M N : ℕ} (hMN : M ≤ N) (f : ℝ → ℝ) {lam R : ℝ}
    (hlam : 0 < lam) (hR : 1 ≤ R)
    (hdiff : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ 2 f x)
    (hbd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv 2 f x| ∧ |iteratedDeriv 2 f x| ≤ R * lam) :
    ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤
      16 * R * (((N - M : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  have hcont : ContinuousOn (iteratedDeriv 2 f) (Set.Icc (M : ℝ) (N : ℝ)) :=
    fun x hx ↦ (continuousAt_iteratedDeriv_of_contDiffAt (hdiff x hx)).continuousWithinAt
  rcases constant_sign_on_Icc (Nat.cast_le.mpr hMN) hcont hlam (fun x hx ↦ (hbd x hx).1) with
    hpos | hneg
  · refine vdc_2nd_deriv_pos hMN f hlam hR hdiff fun x hx ↦ ⟨hpos x hx, ?_⟩
    have := (hbd x hx).2
    rwa [abs_of_pos (lt_of_lt_of_le hlam (hpos x hx))] at this
  · have hconj : ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ =
        ‖∑ n ∈ Finset.Ioc M N, exp2piI ((-f) (n : ℝ))‖ := by
      have h1 : ∑ n ∈ Finset.Ioc M N, exp2piI ((-f) (n : ℝ)) =
          starRingEnd ℂ (∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        exact exp2piI_neg (f (n : ℝ))
      rw [h1, Complex.norm_conj]
    rw [hconj]
    refine vdc_2nd_deriv_pos hMN (-f) hlam hR (fun x hx ↦ (hdiff x hx).neg) fun x hx ↦ ?_
    rw [iteratedDeriv_neg]
    refine ⟨hneg x hx, ?_⟩
    have := (hbd x hx).2
    rwa [← abs_neg, abs_of_pos (lt_of_lt_of_le hlam (hneg x hx))] at this

/-
## Section 5: Combined 2nd-order Euler–Maclaurin + van der Corput (`trap_dirichlet_bound`)
-/

private lemma trapezoid_unit_err (k : ℕ) {g g' g'' : ℝ → ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hg : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt g' (g'' u) u)
    (hg''_cont : ContinuousOn g'' (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)))
    (hg''_bd : ∀ u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), ‖g'' u‖ ≤ M) :
    ‖(g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 -
        ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u‖ ≤ M / 2 := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  let p : ℝ → ℂ := fun u ↦ (((u - (k : ℝ)) * (u - ((k + 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ)
  let p' : ℝ → ℂ := fun u ↦ ((u - ((k : ℝ) + 1 / 2) : ℝ) : ℂ)
  let H : ℝ → ℂ := fun u ↦ p u * g' u - p' u * g u
  have hp_deriv : ∀ u : ℝ, HasDerivAt p (p' u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ x - (k : ℝ)) 1 u := (hasDerivAt_id u).sub_const _
    have h2 : HasDerivAt (fun x : ℝ ↦ x - ((k + 1 : ℕ) : ℝ)) 1 u := (hasDerivAt_id u).sub_const _
    have h3 := (h1.mul h2).div_const (2 : ℝ)
    refine h3.ofReal_comp.congr_deriv ?_
    simp only [p']
    push_cast
    ring
  have hp'_deriv : ∀ u : ℝ, HasDerivAt p' 1 u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ x - ((k : ℝ) + 1 / 2)) 1 u := (hasDerivAt_id u).sub_const _
    simpa [p'] using h1.ofReal_comp
  have hH_deriv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt H (p u * g'' u - g u) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hd1 := (hp_deriv u).mul (hg' u hu)
    have hd2 := (hp'_deriv u).mul (hg u hu)
    refine (hd1.sub hd2).congr_deriv ?_
    ring
  have hg_cont : ContinuousOn g (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  have hp_cont : ContinuousOn p (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun u _ ↦ (hp_deriv u).continuousAt.continuousWithinAt
  have hint_g : IntervalIntegrable g MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    hg_cont.intervalIntegrable_of_Icc hle
  have hint_pg'' : IntervalIntegrable (fun u ↦ p u * g'' u) MeasureTheory.volume
      (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    (hp_cont.mul hg''_cont).intervalIntegrable_of_Icc hle
  have hftc : ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p u * g'' u - g u) =
      H ((k + 1 : ℕ) : ℝ) - H (k : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hint_pg''.sub hint_g)
  have hH_val : H ((k + 1 : ℕ) : ℝ) - H (k : ℝ) = -(g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 := by
    simp only [H, p, p']
    push_cast
    ring
  rw [intervalIntegral.integral_sub hint_pg'' hint_g, hH_val] at hftc
  have hdiff : (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u =
      -(∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), p u * g'' u) := by
    linear_combination hftc
  rw [hdiff, norm_neg]
  have hnorm_bd : ∀ u ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ), ‖p u * g'' u‖ ≤ M / 2 := by
    intro u hu
    rw [Set.uIoc_of_le hle] at hu
    have huIcc : u ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := ⟨le_of_lt hu.1, hu.2⟩
    have hp_le : ‖p u‖ ≤ 1 / 2 := by
      simp only [p, Complex.norm_real, Real.norm_eq_abs]
      have h1 : 0 ≤ u - (k : ℝ) := by linarith [huIcc.1]
      have h2 : u - (k : ℝ) ≤ 1 := by linarith [huIcc.2, hlen]
      have h3 : 0 ≤ ((k + 1 : ℕ) : ℝ) - u := by linarith [huIcc.2]
      have h4 : ((k + 1 : ℕ) : ℝ) - u ≤ 1 := by linarith [huIcc.1, hlen]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
        abs_of_nonneg h1]
      have habs : |u - ((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) - u := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      nlinarith
    calc ‖p u * g'' u‖ = ‖p u‖ * ‖g'' u‖ := norm_mul _ _
      _ ≤ (1 / 2) * M := mul_le_mul hp_le (hg''_bd u huIcc) (norm_nonneg _) (by norm_num)
      _ = M / 2 := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bd
  rwa [hlen, abs_of_pos zero_lt_one, mul_one] at hbound

private lemma sum_Ico_trapezoid (p q : ℕ) (hpq : p < q) (g : ℕ → ℂ) :
    ∑ k ∈ Finset.Ico p q, (g k + g (k + 1)) / 2 =
      (g p + g q) / 2 + ∑ k ∈ Finset.Ioo p q, g k := by
  induction q, hpq using Nat.le_induction with
  | base =>
    have h1 : Finset.Ico p (p + 1) = {p} := by ext x; simp
    have h2 : Finset.Ioo p (p + 1) = ∅ := by ext x; simp
    simp [h1, h2]
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    have hsplit : Finset.Ioo p (m + 1) = insert m (Finset.Ioo p m) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hnotmem : m ∉ Finset.Ioo p m := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    ring

private lemma trapezoid_interval_err {p q : ℕ} (hpq : p < q) {g g' g'' : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), HasDerivAt g' (g'' u) u)
    (hg''_cont : ContinuousOn g'' (Set.Icc (p : ℝ) (q : ℝ)))
    (hg''_bd : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), ‖g'' u‖ ≤ M) :
    ‖((g (p : ℝ) + g (q : ℝ)) / 2 + ∑ k ∈ Finset.Ioo p q, g (k : ℝ)) -
        ∫ u in (p : ℝ)..(q : ℝ), g u‖ ≤ ((q - p : ℕ) : ℝ) * (M / 2) := by
  have hg_cont : ContinuousOn g (Set.Icc (p : ℝ) (q : ℝ)) :=
    fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  have hint_sum : ∑ k ∈ Finset.Ico p q, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u =
      ∫ u in (p : ℝ)..(q : ℝ), g u := by
    have hle : p ≤ q := le_of_lt hpq
    clear hpq
    induction q, hle using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsub1 : Set.Icc (p : ℝ) (m : ℝ) ⊆ Set.Icc (p : ℝ) ((m + 1 : ℕ) : ℝ) :=
        Set.Icc_subset_Icc_right (by exact_mod_cast Nat.le_succ m)
      have hsub2 : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (p : ℝ) ((m + 1 : ℕ) : ℝ) :=
        Set.Icc_subset_Icc_left (by exact_mod_cast hm)
      rw [Finset.sum_Ico_succ_top hm, ih (fun u hu ↦ hg u (hsub1 hu))
        (fun u hu ↦ hg' u (hsub1 hu)) (hg''_cont.mono hsub1) (fun u hu ↦ hg''_bd u (hsub1 hu))
        (hg_cont.mono hsub1)]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono hsub1).intervalIntegrable_of_Icc (by exact_mod_cast hm))
        ((hg_cont.mono hsub2).intervalIntegrable_of_Icc (by exact_mod_cast Nat.le_succ m))
  rw [← sum_Ico_trapezoid p q hpq (fun k ↦ g (k : ℝ)), ← hint_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.Ico p q,
        ((g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u)‖
      ≤ ∑ k ∈ Finset.Ico p q,
          ‖(g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 - ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico p q, (M / 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hsub : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Icc (p : ℝ) (q : ℝ) :=
          Set.Icc_subset_Icc (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
        exact trapezoid_unit_err k hM (fun u hu ↦ hg u (hsub hu)) (fun u hu ↦ hg' u (hsub hu))
          (hg''_cont.mono hsub) (fun u hu ↦ hg''_bd u (hsub hu))
    _ = ((q - p : ℕ) : ℝ) * (M / 2) := by simp

private lemma hasDerivAt_nitR_G1 (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) * nitR t x / (1 - (t : ℂ) * Complex.I)) (nitR t u) u := by
  have hden : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
  have hprod := (hx.mul (hasDerivAt_nitR t hu)).div_const (1 - (t : ℂ) * Complex.I)
  refine hprod.congr_deriv ?_
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  field_simp [hden, huC]
  ring

private lemma hasDerivAt_nitR_G2 (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt
      (fun x : ℝ ↦ (x : ℂ) ^ 2 * nitR t x / ((1 - (t : ℂ) * Complex.I) * (2 - (t : ℂ) * Complex.I)))
      ((u : ℂ) * nitR t u / (1 - (t : ℂ) * Complex.I)) u := by
  have hden1 : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
  have hden2 : (2 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
  have hx2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (u : ℂ)) u := by
    have h := ((hasDerivAt_id u).ofReal_comp).pow 2
    refine h.congr_deriv ?_
    simp
  have hprod := (hx2.mul (hasDerivAt_nitR t hu)).div_const
    ((1 - (t : ℂ) * Complex.I) * (2 - (t : ℂ) * Complex.I))
  refine hprod.congr_deriv ?_
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  field_simp [hden1, hden2, huC]
  ring

private lemma affine_nitR_integral (α β t : ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    let G1 : ℝ → ℂ := fun u ↦ (u : ℂ) * nitR t u / (1 - (t : ℂ) * Complex.I)
    let G2 : ℝ → ℂ := fun u ↦
      (u : ℂ) ^ 2 * nitR t u / ((1 - (t : ℂ) * Complex.I) * (2 - (t : ℂ) * Complex.I))
    ∫ u in p..q, ((α * u + β : ℝ) : ℂ) * nitR t u =
      (((α * q + β : ℝ) : ℂ) * G1 q - (α : ℂ) * G2 q) -
        (((α * p + β : ℝ) : ℂ) * G1 p - (α : ℂ) * G2 p) := by
  intro G1 G2
  have hderiv : ∀ u ∈ Set.uIcc p q,
      HasDerivAt (fun x : ℝ ↦ ((α * x + β : ℝ) : ℂ) * G1 x - (α : ℂ) * G2 x)
        (((α * u + β : ℝ) : ℂ) * nitR t u) u := by
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hp hu.1)
    have hlin : HasDerivAt (fun x : ℝ ↦ ((α * x + β : ℝ) : ℂ)) (α : ℂ) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ α * x + β) α u := by
        simpa using ((hasDerivAt_id u).const_mul α).add_const β
      exact h1.ofReal_comp
    have h1 := hlin.mul (hasDerivAt_nitR_G1 t hu0)
    have h2 := (hasDerivAt_nitR_G2 t hu0).const_mul (α : ℂ)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun u : ℝ ↦ ((α * u + β : ℝ) : ℂ) * nitR t u) (Set.Icc p q) := by
    refine ContinuousOn.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
    · refine Complex.continuous_exp.comp_continuousOn ?_
      refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
      refine Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le hp hx.1)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hpq)

private lemma affine_nitR_derivs (α β t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    let g : ℝ → ℂ := fun x ↦ ((α * x + β : ℝ) : ℂ) * nitR t x
    let g' : ℝ → ℂ := fun x ↦
      ((α : ℂ) + ((α * x + β : ℝ) : ℂ) * (-(t : ℂ) * Complex.I / (x : ℂ))) * nitR t x
    let g'' : ℝ → ℂ := fun x ↦
      (2 * (α : ℂ) * (-(t : ℂ) * Complex.I / (x : ℂ)) +
        ((α * x + β : ℝ) : ℂ) * (((t : ℂ) * Complex.I - (t : ℂ) ^ 2) / (x : ℂ) ^ 2)) * nitR t x
    HasDerivAt g (g' u) u ∧ HasDerivAt g' (g'' u) u := by
  intro g g' g''
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hlin : HasDerivAt (fun x : ℝ ↦ ((α * x + β : ℝ) : ℂ)) (α : ℂ) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ α * x + β) α u := by
      simpa using ((hasDerivAt_id u).const_mul α).add_const β
    exact h1.ofReal_comp
  have hg : HasDerivAt g (g' u) u := by
    refine (hlin.mul (hasDerivAt_nitR t hu)).congr_deriv ?_
    simp only [g']
    ring
  have hg' : HasDerivAt g' (g'' u) u := by
    have hinv : HasDerivAt (fun x : ℝ ↦ -(t : ℂ) * Complex.I / (x : ℂ))
        ((t : ℂ) * Complex.I / (u : ℂ) ^ 2) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)⁻¹) (-(1 / (u : ℂ) ^ 2)) u := by
        have h := ((hasDerivAt_id u).ofReal_comp).inv huC
        refine h.congr_deriv ?_
        simp [neg_div]
      have h2 := h1.const_mul (-(t : ℂ) * Complex.I)
      have hfn : (fun x : ℝ ↦ -(t : ℂ) * Complex.I / (x : ℂ)) =
          (fun x : ℝ ↦ -(t : ℂ) * Complex.I * (x : ℂ)⁻¹) := by
        ext x; rw [div_eq_mul_inv]
      rw [hfn]
      refine h2.congr_deriv ?_
      ring
    have hcoef : HasDerivAt
        (fun x : ℝ ↦ (α : ℂ) + ((α * x + β : ℝ) : ℂ) * (-(t : ℂ) * Complex.I / (x : ℂ)))
        ((α : ℂ) * (-(t : ℂ) * Complex.I / (u : ℂ)) +
          ((α * u + β : ℝ) : ℂ) * ((t : ℂ) * Complex.I / (u : ℂ) ^ 2)) u := by
      simpa using (hlin.mul hinv).const_add (α : ℂ)
    refine (hcoef.mul (hasDerivAt_nitR t hu)).congr_deriv ?_
    simp only [g'']
    field_simp [huC]
    linear_combination (((α * u + β : ℝ) : ℂ) * (t : ℂ) ^ 2 * nitR t u) * Complex.I_sq
  exact ⟨hg, hg'⟩

private lemma trap_sum_decomp (N : ℕ) (hN : 4 ≤ N) (t : ℝ) :
    let a := N / 2
    let b := N
    let c := 2 * N
    let d := 2 * N + N / 2
    let g1 : ℝ → ℂ := fun u ↦ (((1 / ((b - a : ℕ) : ℝ)) * u +
      (-(a : ℝ) / ((b - a : ℕ) : ℝ)) : ℝ) : ℂ) * nitR t u
    let g2 : ℝ → ℂ := fun u ↦ (((0 : ℝ) * u + 1 : ℝ) : ℂ) * nitR t u
    let g3 : ℝ → ℂ := fun u ↦ (((-(1 / ((d - c : ℕ) : ℝ))) * u +
      ((d : ℝ) / ((d - c : ℕ) : ℝ)) : ℝ) : ℂ) * nitR t u
    ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n =
      ((g1 (a : ℝ) + g1 (b : ℝ)) / 2 + ∑ k ∈ Finset.Ioo a b, g1 (k : ℝ)) +
      ((g2 (b : ℝ) + g2 (c : ℝ)) / 2 + ∑ k ∈ Finset.Ioo b c, g2 (k : ℝ)) +
      ((g3 (c : ℝ) + g3 (d : ℝ)) / 2 + ∑ k ∈ Finset.Ioo c d, g3 (k : ℝ)) := by
  intro a b c d g1 g2 g3
  have hab : a < b := by omega
  have hbc : b < c := by omega
  have hcd : c < d := by omega
  have hd3 : d ≤ 3 * N := by omega
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - a)
  have hdc_pos : (0 : ℝ) < ((d - c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - c)
  have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hab)
  have hdc_cast : ((d - c : ℕ) : ℝ) = (d : ℝ) - (c : ℝ) := Nat.cast_sub (le_of_lt hcd)
  have hg1a : g1 (a : ℝ) = 0 := by
    simp only [g1]
    have h0 : 1 / ((b - a : ℕ) : ℝ) * (a : ℝ) + -(a : ℝ) / ((b - a : ℕ) : ℝ) = 0 := by ring
    rw [h0]; simp
  have hg1b : g1 (b : ℝ) = nit t b := by
    simp only [g1, nitR_nat]
    have h1 : 1 / ((b - a : ℕ) : ℝ) * (b : ℝ) + -(a : ℝ) / ((b - a : ℕ) : ℝ) = 1 := by
      field_simp [ne_of_gt hba_pos]; linarith [hba_cast]
    rw [h1]; simp
  have hg2b : g2 (b : ℝ) = nit t b := by simp [g2, nitR_nat]
  have hg2c : g2 (c : ℝ) = nit t c := by simp [g2, nitR_nat]
  have hg3c : g3 (c : ℝ) = nit t c := by
    simp only [g3, nitR_nat]
    have h1 : -(1 / ((d - c : ℕ) : ℝ)) * (c : ℝ) + (d : ℝ) / ((d - c : ℕ) : ℝ) = 1 := by
      field_simp [ne_of_gt hdc_pos]; linarith [hdc_cast]
    rw [h1]; simp
  have hg3d : g3 (d : ℝ) = 0 := by
    simp only [g3]
    have h0 : -(1 / ((d - c : ℕ) : ℝ)) * (d : ℝ) + (d : ℝ) / ((d - c : ℕ) : ℝ) = 0 := by ring
    rw [h0]; simp
  -- Reduce `Icc 1 (3*N)` to `Ioo a d`
  have hreduce : ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n =
      ∑ n ∈ Finset.Ioo a d, (trapWeight N (n : ℝ) : ℂ) * nit t n := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn; rw [Finset.mem_Ioo] at hn; rw [Finset.mem_Icc]; omega
    · intro n hn hnnot
      rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioo] at hnnot
      have h0 : trapWeight N (n : ℝ) = 0 := by
        by_cases hle : n ≤ a
        · exact trapWeight_eq_zero_of_le (by exact_mod_cast hle)
        · have hge : d ≤ n := by omega
          exact trapWeight_eq_zero_of_ge_right (by omega) (by exact_mod_cast hge)
      simp [h0]
  rw [hreduce, hg1a, hg1b, hg2b, hg2c, hg3c, hg3d]
  -- Partition `Ioo a d` into `Ioo a b ∪ {b} ∪ Ioo b c ∪ {c} ∪ Ioo c d`
  have hpart : ∑ n ∈ Finset.Ioo a d, (trapWeight N (n : ℝ) : ℂ) * nit t n =
      (∑ k ∈ Finset.Ioo a b, (trapWeight N (k : ℝ) : ℂ) * nit t k) +
      (trapWeight N (b : ℝ) : ℂ) * nit t b +
      (∑ k ∈ Finset.Ioo b c, (trapWeight N (k : ℝ) : ℂ) * nit t k) +
      (trapWeight N (c : ℝ) : ℂ) * nit t c +
      (∑ k ∈ Finset.Ioo c d, (trapWeight N (k : ℝ) : ℂ) * nit t k) := by
    have h1 : Finset.Ioo a d = Finset.Ioo a b ∪ ({b} ∪ (Finset.Ioo b c ∪ ({c} ∪ Finset.Ioo c d))) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton]; omega
    rw [h1]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton] at hx ⊢; omega)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton] at hx ⊢; omega)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton] at hx ⊢; omega)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioo, Finset.mem_singleton] at hx ⊢; omega)]
    simp only [Finset.sum_singleton]
    ring
  rw [hpart]
  have hwb : trapWeight N (b : ℝ) = 1 :=
    trapWeight_eq_one_of_mem_Icc (by omega) (le_refl _) (by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])
  have hwc : trapWeight N (c : ℝ) = 1 :=
    trapWeight_eq_one_of_mem_Icc (by omega) (by push_cast [c]; linarith) (by push_cast [c]; linarith)
  have hsum1 : ∑ k ∈ Finset.Ioo a b, (trapWeight N (k : ℝ) : ℂ) * nit t k =
      ∑ k ∈ Finset.Ioo a b, g1 (k : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have ha_lt : ((N / 2 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hb_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast hk.2
    have hw : trapWeight N (k : ℝ) =
        1 / ((b - a : ℕ) : ℝ) * (k : ℝ) + -(a : ℝ) / ((b - a : ℕ) : ℝ) := by
      unfold trapWeight
      rw [ite_eq_right (by linarith), ite_eq_left hb_lt]
      simp only [a, b]
      ring
    simp only [g1, nitR_nat, hw]
  have hsum2 : ∑ k ∈ Finset.Ioo b c, (trapWeight N (k : ℝ) : ℂ) * nit t k =
      ∑ k ∈ Finset.Ioo b c, g2 (k : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have hw : trapWeight N (k : ℝ) = 1 :=
      trapWeight_eq_one_of_mem_Icc (by omega) (by exact_mod_cast (le_of_lt hk.1))
        (by exact_mod_cast (le_of_lt hk.2))
    simp [g2, nitR_nat, hw]
  have hsum3 : ∑ k ∈ Finset.Ioo c d, (trapWeight N (k : ℝ) : ℂ) * nit t k =
      ∑ k ∈ Finset.Ioo c d, g3 (k : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have hc_lt : 2 * (N : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    have hd_lt : (k : ℝ) < ((2 * N + N / 2 : ℕ) : ℝ) := by exact_mod_cast hk.2
    have h1 : ((N / 2 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : N / 2 < k)
    have h2 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N ≤ k)
    have hw : trapWeight N (k : ℝ) =
        -(1 / ((d - c : ℕ) : ℝ)) * (k : ℝ) + (d : ℝ) / ((d - c : ℕ) : ℝ) := by
      unfold trapWeight
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (le_of_lt hd_lt)]
      have hdc_eq : d - c = N / 2 := by omega
      simp only [d, hdc_eq]
      ring
    simp only [g3, nitR_nat, hw]
  rw [hwb, hwc, hsum1, hsum2, hsum3]
  simp only [Complex.ofReal_one, one_mul]
  ring

private lemma affine_nitR_trapezoid_err {N : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ)) (t : ℝ)
    {p q : ℕ} {α β : ℝ} (hp_ge : (N : ℝ) / 3 ≤ (p : ℝ)) (hpq : p < q)
    (hα_le : |α| ≤ 3 / (N : ℝ))
    (hlin_le : ∀ u ∈ Set.Icc (p : ℝ) (q : ℝ), |α * u + β| ≤ 1) :
    ‖(((((α * (p : ℝ) + β : ℝ) : ℂ) * nitR t (p : ℝ) +
        ((α * (q : ℝ) + β : ℝ) : ℂ) * nitR t (q : ℝ)) / 2 +
        ∑ k ∈ Finset.Ioo p q, ((α * (k : ℝ) + β : ℝ) : ℂ) * nitR t (k : ℝ)) -
        ∫ u in (p : ℝ)..(q : ℝ), ((α * u + β : ℝ) : ℂ) * nitR t u)‖ ≤
      ((q - p : ℕ) : ℝ) * (((27 * |t| + 9 * t ^ 2) / (N : ℝ) ^ 2) / 2) := by
  let g'' : ℝ → ℂ := fun x ↦
    (2 * (α : ℂ) * (-(t : ℂ) * Complex.I / (x : ℂ)) +
      ((α * x + β : ℝ) : ℂ) * (((t : ℂ) * Complex.I - (t : ℂ) ^ 2) / (x : ℂ) ^ 2)) * nitR t x
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hcont_g'' : ContinuousOn g'' (Set.Icc (p : ℝ) (q : ℝ)) := by
    have hnit_cont : ContinuousOn (nitR t) (Set.Icc (p : ℝ) (q : ℝ)) := by
      refine Complex.continuous_exp.comp_continuousOn ?_
      refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
      exact Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le hp_pos hx.1)
    have hxC : ContinuousOn (fun x : ℝ ↦ (x : ℂ)) (Set.Icc (p : ℝ) (q : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn continuousOn_id
    have hx_ne : ∀ x ∈ Set.Icc (p : ℝ) (q : ℝ), (x : ℂ) ≠ 0 := fun x hx ↦
      Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hp_pos hx.1))
    refine ContinuousOn.mul ?_ hnit_cont
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_const.mul (continuousOn_const.div hxC hx_ne)
    · refine ContinuousOn.mul ?_ ?_
      · exact Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      · exact continuousOn_const.div (hxC.pow 2) (fun x hx ↦ pow_ne_zero 2 (hx_ne x hx))
  refine trapezoid_interval_err hpq (by positivity)
    (fun u hu ↦ (affine_nitR_derivs α β t (ne_of_gt (lt_of_lt_of_le hp_pos hu.1))).1)
    (fun u hu ↦ (affine_nitR_derivs α β t (ne_of_gt (lt_of_lt_of_le hp_pos hu.1))).2)
    hcont_g'' ?_
  intro u hu
  have hu_ge : (N : ℝ) / 3 ≤ u := le_trans hp_ge hu.1
  have hu_pos : 0 < u := by linarith
  have hnorm_it : ‖(t : ℂ) * Complex.I - (t : ℂ) ^ 2‖ ≤ |t| + t ^ 2 := by
    calc ‖(t : ℂ) * Complex.I - (t : ℂ) ^ 2‖
        ≤ ‖(t : ℂ) * Complex.I‖ + ‖(t : ℂ) ^ 2‖ := norm_sub_le _ _
      _ = |t| + t ^ 2 := by simp [Complex.norm_real, sq_abs]
  calc ‖g'' u‖
      = ‖2 * (α : ℂ) * (-(t : ℂ) * Complex.I / (u : ℂ)) +
          ((α * u + β : ℝ) : ℂ) * (((t : ℂ) * Complex.I - (t : ℂ) ^ 2) / (u : ℂ) ^ 2)‖ := by
        simp only [g'', norm_mul, norm_nitR, mul_one]
    _ ≤ ‖2 * (α : ℂ) * (-(t : ℂ) * Complex.I / (u : ℂ))‖ +
          ‖((α * u + β : ℝ) : ℂ) * (((t : ℂ) * Complex.I - (t : ℂ) ^ 2) / (u : ℂ) ^ 2)‖ :=
        norm_add_le _ _
    _ ≤ 2 * (3 / (N : ℝ)) * (|t| / ((N : ℝ) / 3)) + 1 * ((|t| + t ^ 2) / ((N : ℝ) / 3) ^ 2) := by
        apply add_le_add
        · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_real,
            Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hu_pos]
          have h1 : |t| / u ≤ |t| / ((N : ℝ) / 3) := by gcongr
          have h2 : 2 * |α| ≤ 2 * (3 / (N : ℝ)) := by linarith
          exact mul_le_mul h2 h1 (by positivity) (by positivity)
        · simp only [norm_mul, norm_div, Complex.norm_real, norm_pow, Real.norm_eq_abs,
            abs_of_pos hu_pos]
          have h1 : ‖(t : ℂ) * Complex.I - (t : ℂ) ^ 2‖ / u ^ 2 ≤
              (|t| + t ^ 2) / ((N : ℝ) / 3) ^ 2 := by
            have hsq : ((N : ℝ) / 3) ^ 2 ≤ u ^ 2 := by nlinarith
            calc ‖(t : ℂ) * Complex.I - (t : ℂ) ^ 2‖ / u ^ 2
                ≤ (|t| + t ^ 2) / u ^ 2 := by gcongr
              _ ≤ (|t| + t ^ 2) / ((N : ℝ) / 3) ^ 2 := by gcongr
          exact mul_le_mul (hlin_le u hu) h1 (by positivity) (by norm_num)
    _ = (27 * |t| + 9 * t ^ 2) / (N : ℝ) ^ 2 := by
        field_simp [ne_of_gt hN_pos]
        ring

private lemma trap_dirichlet_small_t {N : ℕ} {t : ℝ} (hN : 4 ≤ N) (ht : t ≠ 0)
    (ht_le : |t| ≤ (N : ℝ) ^ ((2 : ℝ) / 3)) :
    ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      108 * ((N : ℝ) / t ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3)) := by
  let a := N / 2
  let b := N
  let c := 2 * N
  let d := 2 * N + N / 2
  let α1 : ℝ := 1 / ((b - a : ℕ) : ℝ)
  let β1 : ℝ := -(a : ℝ) / ((b - a : ℕ) : ℝ)
  let α2 : ℝ := 0
  let β2 : ℝ := 1
  let α3 : ℝ := -(1 / ((d - c : ℕ) : ℝ))
  let β3 : ℝ := (d : ℝ) / ((d - c : ℕ) : ℝ)
  let g1 : ℝ → ℂ := fun u ↦ ((α1 * u + β1 : ℝ) : ℂ) * nitR t u
  let g2 : ℝ → ℂ := fun u ↦ ((α2 * u + β2 : ℝ) : ℂ) * nitR t u
  let g3 : ℝ → ℂ := fun u ↦ ((α3 * u + β3 : ℝ) : ℂ) * nitR t u
  let G2 : ℝ → ℂ := fun u ↦
    (u : ℂ) ^ 2 * nitR t u / ((1 - (t : ℂ) * Complex.I) * (2 - (t : ℂ) * Complex.I))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha_ge : (N : ℝ) / 3 ≤ (a : ℝ) := by
    have : N ≤ 3 * (N / 2) := by omega
    have hR : (N : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast this
    linarith
  have hd_le : (d : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (by omega : d ≤ 3 * N)
  have hba_ge : (N : ℝ) / 3 ≤ ((b - a : ℕ) : ℝ) := by
    have : N ≤ 3 * (b - a) := by omega
    have hR : (N : ℝ) ≤ 3 * ((b - a : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hdc_ge : (N : ℝ) / 3 ≤ ((d - c : ℕ) : ℝ) := by
    have : N ≤ 3 * (d - c) := by omega
    have hR : (N : ℝ) ≤ 3 * ((d - c : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  set M_err : ℝ := (27 * |t| + 9 * t ^ 2) / (N : ℝ) ^ 2 with hMerr_def
  have hα1_le : |α1| ≤ 3 / (N : ℝ) := by
    have hα1_pos : 0 < α1 := div_pos zero_lt_one (by linarith)
    rw [abs_of_pos hα1_pos]
    simp only [α1]
    rw [div_le_div_iff₀ (by linarith) hN_pos]
    linarith
  have hα3_le : |α3| ≤ 3 / (N : ℝ) := by
    have hpos : (0 : ℝ) < 1 / ((d - c : ℕ) : ℝ) := div_pos zero_lt_one (by linarith)
    simp only [α3, abs_neg, abs_of_pos hpos]
    rw [div_le_div_iff₀ (by linarith) hN_pos]
    linarith
  -- Trapezoid remainder on each of the 3 pieces
  have h1_err := affine_nitR_trapezoid_err (α := α1) (β := β1) hN_pos t ha_ge (by omega : a < b) hα1_le (by
    intro u hu
    have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
    have hval : α1 * u + β1 = (u - (a : ℝ)) / ((b - a : ℕ) : ℝ) := by simp only [α1, β1]; ring
    rw [hval, abs_of_nonneg (div_nonneg (by linarith [hu.1]) (by linarith)),
      div_le_one (by linarith), hba_cast]
    linarith [hu.2])
  have h2_err := affine_nitR_trapezoid_err (α := α2) (β := β2) hN_pos t
    (le_trans ha_ge (by exact_mod_cast (by omega : a ≤ b))) (by omega : b < c) (by
    simp only [α2, abs_zero]; positivity) (by
    intro u _; simp [α2, β2])
  have h3_err := affine_nitR_trapezoid_err (α := α3) (β := β3) hN_pos t
    (le_trans ha_ge (by exact_mod_cast (by omega : a ≤ c))) (by omega : c < d) hα3_le (by
    intro u hu
    have hdc_cast : ((d - c : ℕ) : ℝ) = (d : ℝ) - (c : ℝ) := Nat.cast_sub (by omega)
    have hval : α3 * u + β3 = ((d : ℝ) - u) / ((d - c : ℕ) : ℝ) := by simp only [α3, β3]; ring
    rw [hval, abs_of_nonneg (div_nonneg (by linarith [hu.2]) (by linarith)),
      div_le_one (by linarith), hdc_cast]
    linarith [hu.1])
  -- Compute exact sum of the 3 integrals (all `G1` terms cancel!)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := hN_pos
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hint1 := affine_nitR_integral α1 β1 t (q := (b : ℝ)) ha_pos
    (by exact_mod_cast (by omega : a ≤ b))
  have hint2 := affine_nitR_integral α2 β2 t (q := (c : ℝ)) hb_pos
    (by exact_mod_cast (by omega : b ≤ c))
  have hint3 := affine_nitR_integral α3 β3 t (q := (d : ℝ)) hc_pos
    (by exact_mod_cast (by omega : c ≤ d))
  have hlin1a : α1 * (a : ℝ) + β1 = 0 := by simp only [α1, β1]; ring
  have hlin1b : α1 * (b : ℝ) + β1 = 1 := by
    have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
    simp only [α1, β1]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < ((b - a : ℕ) : ℝ))]
    linarith
  have hlin3c : α3 * (c : ℝ) + β3 = 1 := by
    have hdc_cast : ((d - c : ℕ) : ℝ) = (d : ℝ) - (c : ℝ) := Nat.cast_sub (by omega)
    simp only [α3, β3]
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < ((d - c : ℕ) : ℝ))]
    linarith
  have hlin3d : α3 * (d : ℝ) + β3 = 0 := by simp only [α3, β3]; ring
  have hint_total :
      (∫ u in (a : ℝ)..(b : ℝ), g1 u) + (∫ u in (b : ℝ)..(c : ℝ), g2 u) +
        (∫ u in (c : ℝ)..(d : ℝ), g3 u) =
      -(α1 : ℂ) * (G2 (b : ℝ) - G2 (a : ℝ)) - (α3 : ℂ) * (G2 (d : ℝ) - G2 (c : ℝ)) := by
    dsimp only [g1, g2, g3]
    rw [hint1, hint2, hint3, hlin1a, hlin1b, hlin3c, hlin3d]
    simp only [α2, β2, zero_mul, zero_add, Complex.ofReal_zero, Complex.ofReal_one]
    ring
  -- Bound `‖G2 u‖ ≤ 9 * N^2 / t^2` for `0 ≤ u ≤ 3 * N`
  have hG2_bd : ∀ u : ℝ, 0 ≤ u → u ≤ 3 * (N : ℝ) → ‖G2 u‖ ≤ 9 * (N : ℝ) ^ 2 / t ^ 2 := by
    intro u hu0 hu3
    have h1 : |t| ≤ ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((1 : ℂ) - (t : ℂ) * Complex.I)
      simpa using this
    have h2 : |t| ≤ ‖(2 : ℂ) - (t : ℂ) * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((2 : ℂ) - (t : ℂ) * Complex.I)
      simpa using this
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    have hden_ge : t ^ 2 ≤
        ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(2 : ℂ) - (t : ℂ) * Complex.I‖ := by
      rw [← sq_abs]
      nlinarith
    simp only [G2, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hu0, norm_nitR, mul_one]
    calc u ^ 2 / (‖(1 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(2 : ℂ) - (t : ℂ) * Complex.I‖)
        ≤ (3 * (N : ℝ)) ^ 2 / t ^ 2 := by
          apply div_le_div₀ (by positivity) (by nlinarith) (sq_pos_of_ne_zero ht) hden_ge
      _ = 9 * (N : ℝ) ^ 2 / t ^ 2 := by ring
  have hint_bd :
      ‖(∫ u in (a : ℝ)..(b : ℝ), g1 u) + (∫ u in (b : ℝ)..(c : ℝ), g2 u) +
        (∫ u in (c : ℝ)..(d : ℝ), g3 u)‖ ≤ 108 * ((N : ℝ) / t ^ 2) := by
    rw [hint_total]
    have hG2a := hG2_bd (a : ℝ) (by positivity) (by exact_mod_cast (by omega : a ≤ 3 * N))
    have hG2b := hG2_bd (b : ℝ) (by positivity) (by exact_mod_cast (by omega : b ≤ 3 * N))
    have hG2c := hG2_bd (c : ℝ) (by positivity) (by exact_mod_cast (by omega : c ≤ 3 * N))
    have hG2d := hG2_bd (d : ℝ) (by positivity) hd_le
    have hdiff1 : ‖G2 (b : ℝ) - G2 (a : ℝ)‖ ≤ 18 * (N : ℝ) ^ 2 / t ^ 2 := by
      calc ‖G2 (b : ℝ) - G2 (a : ℝ)‖ ≤ ‖G2 (b : ℝ)‖ + ‖G2 (a : ℝ)‖ := norm_sub_le _ _
        _ ≤ 9 * (N : ℝ) ^ 2 / t ^ 2 + 9 * (N : ℝ) ^ 2 / t ^ 2 := add_le_add hG2b hG2a
        _ = 18 * (N : ℝ) ^ 2 / t ^ 2 := by ring
    have hdiff2 : ‖G2 (d : ℝ) - G2 (c : ℝ)‖ ≤ 18 * (N : ℝ) ^ 2 / t ^ 2 := by
      calc ‖G2 (d : ℝ) - G2 (c : ℝ)‖ ≤ ‖G2 (d : ℝ)‖ + ‖G2 (c : ℝ)‖ := norm_sub_le _ _
        _ ≤ 9 * (N : ℝ) ^ 2 / t ^ 2 + 9 * (N : ℝ) ^ 2 / t ^ 2 := add_le_add hG2d hG2c
        _ = 18 * (N : ℝ) ^ 2 / t ^ 2 := by ring
    calc ‖-(α1 : ℂ) * (G2 (b : ℝ) - G2 (a : ℝ)) - (α3 : ℂ) * (G2 (d : ℝ) - G2 (c : ℝ))‖
        ≤ ‖-(α1 : ℂ) * (G2 (b : ℝ) - G2 (a : ℝ))‖ + ‖(α3 : ℂ) * (G2 (d : ℝ) - G2 (c : ℝ))‖ :=
          norm_sub_le _ _
      _ ≤ (3 / (N : ℝ)) * (18 * (N : ℝ) ^ 2 / t ^ 2) + (3 / (N : ℝ)) * (18 * (N : ℝ) ^ 2 / t ^ 2) := by
          apply add_le_add
          · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul hα1_le hdiff1 (norm_nonneg _) (by positivity)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul hα3_le hdiff2 (norm_nonneg _) (by positivity)
      _ = 108 * ((N : ℝ) / t ^ 2) := by
          field_simp [ne_of_gt hN_pos, ht]
          ring
  -- Bound the trapezoid remainder using `|t| ≤ N^(2/3)`
  have hrem_bd : (((b - a : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) + ((d - c : ℕ) : ℝ)) * (M_err / 2) ≤
      36 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    have hlen_le : ((b - a : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) + ((d - c : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : (b - a) + (c - b) + (d - c) ≤ 2 * N := by omega
      exact_mod_cast this
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have ht_div : |t| / (N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      calc |t| / (N : ℝ) ≤ |t| / 1 := by gcongr
        _ = |t| := div_one _
        _ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := ht_le
    have ht2_div : t ^ 2 / (N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have hsq : t ^ 2 ≤ ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg t) ht_le 2
      have hpow : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) / 3)) 2,
          ← Real.rpow_mul (le_of_lt hN_pos)]
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_sub hN_pos]
        norm_num
      have hmono : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      calc t ^ 2 / (N : ℝ) ≤ ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ ((1 : ℝ) / 3) := hpow
        _ ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := hmono
    calc (((b - a : ℕ) : ℝ) + ((c - b : ℕ) : ℝ) + ((d - c : ℕ) : ℝ)) * (M_err / 2)
        ≤ (2 * (N : ℝ)) * (M_err / 2) := mul_le_mul_of_nonneg_right hlen_le (by positivity)
      _ = 27 * (|t| / (N : ℝ)) + 9 * (t ^ 2 / (N : ℝ)) := by
          rw [hMerr_def]; field_simp [ne_of_gt hN_pos]
      _ ≤ 27 * (N : ℝ) ^ ((2 : ℝ) / 3) + 9 * (N : ℝ) ^ ((2 : ℝ) / 3) := by linarith
      _ = 36 * (N : ℝ) ^ ((2 : ℝ) / 3) := by ring
  -- Combine decomposition, integral bound, and 3 remainder bounds
  rw [trap_sum_decomp N hN t]
  set T1 := (g1 (a : ℝ) + g1 (b : ℝ)) / 2 + ∑ k ∈ Finset.Ioo a b, g1 (k : ℝ)
  set T2 := (g2 (b : ℝ) + g2 (c : ℝ)) / 2 + ∑ k ∈ Finset.Ioo b c, g2 (k : ℝ)
  set T3 := (g3 (c : ℝ) + g3 (d : ℝ)) / 2 + ∑ k ∈ Finset.Ioo c d, g3 (k : ℝ)
  set I1 := ∫ u in (a : ℝ)..(b : ℝ), g1 u
  set I2 := ∫ u in (b : ℝ)..(c : ℝ), g2 u
  set I3 := ∫ u in (c : ℝ)..(d : ℝ), g3 u
  have hsplit : T1 + T2 + T3 = (I1 + I2 + I3) + ((T1 - I1) + (T2 - I2) + (T3 - I3)) := by ring
  rw [hsplit]
  have htri : ‖(I1 + I2 + I3) + ((T1 - I1) + (T2 - I2) + (T3 - I3))‖ ≤
      ‖I1 + I2 + I3‖ + (‖T1 - I1‖ + ‖T2 - I2‖ + ‖T3 - I3‖) := by
    calc ‖(I1 + I2 + I3) + ((T1 - I1) + (T2 - I2) + (T3 - I3))‖
        ≤ ‖I1 + I2 + I3‖ + ‖(T1 - I1) + (T2 - I2) + (T3 - I3)‖ := norm_add_le _ _
      _ ≤ ‖I1 + I2 + I3‖ + (‖(T1 - I1) + (T2 - I2)‖ + ‖T3 - I3‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖I1 + I2 + I3‖ + (‖T1 - I1‖ + ‖T2 - I2‖ + ‖T3 - I3‖) := by
          gcongr; exact norm_add_le _ _
  have hpow_nonneg : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  linarith

private lemma iteratedDeriv_two_log {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 2 Real.log x = -(x ^ 2)⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv Real.log =ᶠ[nhds x] (fun u : ℝ ↦ u⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with u hu
    exact (Real.hasDerivAt_log hu).deriv
  rw [heq.deriv_eq]
  exact (hasDerivAt_inv hx).deriv

private lemma trap_dirichlet_large_t {N : ℕ} {t : ℝ} (hN : 4 ≤ N)
    (ht_lo : (N : ℝ) ^ ((2 : ℝ) / 3) < |t|) (ht_hi : |t| ≤ 4 * (N : ℝ)) :
    ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      100000 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  let a := N / 2
  let b := N
  let c := 2 * N
  let d := 2 * N + N / 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have ht_pos : 0 < |t| := lt_of_le_of_lt (by positivity) ht_lo
  have ha_ge : (N : ℝ) / 3 ≤ (a : ℝ) := by
    have : N ≤ 3 * (N / 2) := by omega
    have hR : (N : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast this
    linarith
  have hd_le : (d : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (by omega : d ≤ 3 * N)
  -- Uniform bound on any subinterval `Ioc p q ⊆ Ioc a d` via `vdc_2nd_deriv`
  have hvdc_sub : ∀ p q : ℕ, a ≤ p → p ≤ q → q ≤ d →
      ‖∑ n ∈ Finset.Ioc p q, nit t n‖ ≤ 15552 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    intro p q hap hpq hqd
    let f : ℝ → ℝ := fun u ↦ (-t / (2 * Real.pi)) * Real.log u
    have hcongr : ∑ n ∈ Finset.Ioc p q, nit t n = ∑ n ∈ Finset.Ioc p q, exp2piI (f (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ ↦ nit_eq_exp2piI t n
    rw [hcongr]
    set lam : ℝ := |t| / (18 * Real.pi * (N : ℝ) ^ 2) with hlam_def
    have hlam_pos : 0 < lam := by positivity
    have hvdc := vdc_2nd_deriv hpq f hlam_pos (by norm_num : (1 : ℝ) ≤ 81) (by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (by
        have : (N : ℝ) / 3 ≤ (p : ℝ) := le_trans ha_ge (by exact_mod_cast hap)
        linarith [hx.1])
      exact contDiffAt_const.mul (Real.contDiffAt_log.mpr hx0)) (by
      intro x hx
      have hx_lo : (N : ℝ) / 3 ≤ x := le_trans ha_ge (le_trans (by exact_mod_cast hap) hx.1)
      have hx_hi : x ≤ 3 * (N : ℝ) := le_trans hx.2 (le_trans (by exact_mod_cast hqd) hd_le)
      have hx_pos : 0 < x := by linarith
      have hd2 : iteratedDeriv 2 f x = (-t / (2 * Real.pi)) * (-(x ^ 2)⁻¹) := by
        show iteratedDeriv 2 (fun u ↦ (-t / (2 * Real.pi)) * Real.log u) x = _
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_log (ne_of_gt hx_pos)]
      rw [hd2, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hx_pos)]
      have hsimp : |t| / (2 * Real.pi) * (x ^ 2)⁻¹ = |t| / (2 * Real.pi * x ^ 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [hsimp]
      constructor
      · rw [hlam_def]
        have hsq : x ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by nlinarith
        have hden : 2 * Real.pi * x ^ 2 ≤ 18 * Real.pi * (N : ℝ) ^ 2 := by
          nlinarith [Real.pi_pos]
        exact div_le_div_of_nonneg_left (le_of_lt ht_pos) (by positivity) hden
      · rw [hlam_def]
        have hsq : (N : ℝ) ^ 2 / 9 ≤ x ^ 2 := by nlinarith
        have hden : 2 * Real.pi * ((N : ℝ) ^ 2 / 9) ≤ 2 * Real.pi * x ^ 2 := by
          nlinarith [Real.pi_pos]
        calc |t| / (2 * Real.pi * x ^ 2)
            ≤ |t| / (2 * Real.pi * ((N : ℝ) ^ 2 / 9)) :=
              div_le_div_of_nonneg_left (le_of_lt ht_pos) (by positivity) hden
          _ = 81 * (|t| / (18 * Real.pi * (N : ℝ) ^ 2)) := by
              field_simp [Real.pi_ne_zero, ne_of_gt hN_pos]; ring)
    -- Bound `((q - p) * √lam + 1 / √lam) ≤ 12 * N^(2/3)`
    have hlen_le : ((q - p : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
      have : q - p ≤ 3 * N := by omega
      exact_mod_cast this
    have hN_sqrt_lam : (N : ℝ) * Real.sqrt lam ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : ((N : ℝ) * Real.sqrt lam) ^ 2 ≤ ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hlam_pos), hlam_def]
        have hcancel : (N : ℝ) ^ 2 * (|t| / (18 * Real.pi * (N : ℝ) ^ 2)) = |t| / (18 * Real.pi) := by
          field_simp [Real.pi_ne_zero, ne_of_gt hN_pos]
        rw [hcancel]
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hleN : |t| / (18 * Real.pi) ≤ (N : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hN_le_pow : (N : ℝ) ≤ ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) / 3)) 2,
            ← Real.rpow_mul (le_of_lt hN_pos)]
          conv_lhs => rw [← Real.rpow_one (N : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        linarith
      nlinarith [sq_nonneg ((N : ℝ) * Real.sqrt lam - (N : ℝ) ^ ((2 : ℝ) / 3)),
        Real.sqrt_nonneg lam, Real.rpow_nonneg (le_of_lt hN_pos) ((2 : ℝ) / 3)]
    have hinv_sqrt_lam : 1 / Real.sqrt lam ≤ 9 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h1 : (1 / Real.sqrt lam) ^ 2 ≤ (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hlam_pos), hlam_def, one_div_div]
        have hpow_eq : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ 2 := by
          rw [← pow_succ, ← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) / 3)) 3,
            ← Real.rpow_mul (le_of_lt hN_pos)]
          norm_num
        rw [div_le_iff₀ ht_pos]
        have hmul : (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) = 81 * (N : ℝ) ^ 2 := by
          calc (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3)
              = 81 * (((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3)) := by ring
            _ = 81 * (N : ℝ) ^ 2 := by rw [hpow_eq]
        have hlt_mul : (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) ≤
            (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * |t| := by
          exact mul_le_mul_of_nonneg_left (le_of_lt ht_lo) (by positivity)
        nlinarith [sq_pos_of_pos hN_pos]
      have hpos1 : 0 ≤ 1 / Real.sqrt lam := by positivity
      have hpos2 : 0 ≤ 9 * (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      nlinarith
    calc ‖∑ n ∈ Finset.Ioc p q, exp2piI (f (n : ℝ))‖
        ≤ 16 * 81 * (((q - p : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := hvdc
      _ ≤ 16 * 81 * (3 * (N : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
          have h0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
          nlinarith
      _ ≤ 16 * 81 * (3 * (N : ℝ) ^ ((2 : ℝ) / 3) + 9 * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
          linarith
      _ = 15552 * (N : ℝ) ^ ((2 : ℝ) / 3) := by ring
  -- Split `Icc 1 (3*N)` into `Ioc a b`, `Ioc b c`, `Ioc c d`
  have hsplit : ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n =
      (∑ n ∈ Finset.Ioc a b, (trapWeight N (n : ℝ) : ℂ) * nit t n) +
      (∑ n ∈ Finset.Ioc b c, (trapWeight N (n : ℝ) : ℂ) * nit t n) +
      (∑ n ∈ Finset.Ioc c d, (trapWeight N (n : ℝ) : ℂ) * nit t n) := by
    have hred : ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n =
        ∑ n ∈ Finset.Ioc a d, (trapWeight N (n : ℝ) : ℂ) * nit t n := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
      · intro n hn hnnot
        rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc] at hnnot
        have h0 : trapWeight N (n : ℝ) = 0 := by
          by_cases hle : n ≤ a
          · exact trapWeight_eq_zero_of_le (by exact_mod_cast hle)
          · exact trapWeight_eq_zero_of_ge_right (by omega) (by exact_mod_cast (by omega : d ≤ n))
        simp [h0]
    rw [hred]
    have hu : Finset.Ioc a d = (Finset.Ioc a b ∪ Finset.Ioc b c) ∪ Finset.Ioc c d := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    rw [hu, Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioc, Finset.mem_union] at hx ⊢; omega),
      Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Ioc] at hx ⊢; omega)]
  have hpiece1 : ‖∑ n ∈ Finset.Ioc a b, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      2 * 1 * (15552 * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
    apply abel_summation_Ioc (by omega : a ≤ b) (fun n ↦ trapWeight N (n : ℝ)) (nit t)
      (by norm_num) (by positivity)
      (fun n _ ↦ ⟨trapWeight_nonneg N _, trapWeight_le_one N _⟩)
    · left
      intro m n hm hmn hn
      by_cases hn_eq : n = N
      · rw [hn_eq, trapWeight_eq_one_of_mem_Icc (by omega) (le_refl _) (by linarith)]
        exact trapWeight_le_one N _
      · have hm_lt : (m : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : m < N)
        have hn_lt : (n : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : n < N)
        have hm_gt : ((N / 2 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hn_gt : ((N / 2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N / 2 < n)
        unfold trapWeight
        rw [ite_eq_right (by linarith), ite_eq_left hm_lt, ite_eq_right (by linarith), ite_eq_left hn_lt]
        gcongr
    · intro k hk1 hk2; exact hvdc_sub a k (le_refl _) hk1 (by omega)
  have hpiece2 : ‖∑ n ∈ Finset.Ioc b c, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      2 * 1 * (15552 * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
    apply abel_summation_Ioc (by omega : b ≤ c) (fun n ↦ trapWeight N (n : ℝ)) (nit t)
      (by norm_num) (by positivity)
      (fun n _ ↦ ⟨trapWeight_nonneg N _, trapWeight_le_one N _⟩)
    · left
      intro m n hm hmn hn
      have hwm : trapWeight N (m : ℝ) = 1 :=
        trapWeight_eq_one_of_mem_Icc (by omega) (by exact_mod_cast (by omega : N ≤ m))
          (by exact_mod_cast (by omega : m ≤ 2 * N))
      have hwn : trapWeight N (n : ℝ) = 1 :=
        trapWeight_eq_one_of_mem_Icc (by omega) (by exact_mod_cast (by omega : N ≤ n))
          (by exact_mod_cast hn)
      rw [hwm, hwn]
    · intro k hk1 hk2; exact hvdc_sub b k (by omega) hk1 (by omega)
  have hpiece3 : ‖∑ n ∈ Finset.Ioc c d, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      2 * 1 * (15552 * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
    apply abel_summation_Ioc (by omega : c ≤ d) (fun n ↦ trapWeight N (n : ℝ)) (nit t)
      (by norm_num) (by positivity)
      (fun n _ ↦ ⟨trapWeight_nonneg N _, trapWeight_le_one N _⟩)
    · right
      intro m n hm hmn hn
      have hm_gt : 2 * (N : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hn_gt : 2 * (N : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * N < n)
      have hm_le : (m : ℝ) ≤ ((2 * N + N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ d)
      have hn_le : (n : ℝ) ≤ ((2 * N + N / 2 : ℕ) : ℝ) := by exact_mod_cast hn
      have hhalf_lt : ((N / 2 : ℕ) : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : N / 2 < 2 * N)
      have hN_lt : (N : ℝ) < 2 * (N : ℝ) := by linarith
      unfold trapWeight
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hn_le,
        ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hm_le]
      gcongr
    · intro k hk1 hk2; exact hvdc_sub c k (by omega) hk1 hk2
  rw [hsplit]
  have htri : ‖(∑ n ∈ Finset.Ioc a b, (trapWeight N (n : ℝ) : ℂ) * nit t n) +
      (∑ n ∈ Finset.Ioc b c, (trapWeight N (n : ℝ) : ℂ) * nit t n) +
      (∑ n ∈ Finset.Ioc c d, (trapWeight N (n : ℝ) : ℂ) * nit t n)‖ ≤
      ‖∑ n ∈ Finset.Ioc a b, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ +
      ‖∑ n ∈ Finset.Ioc b c, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ +
      ‖∑ n ∈ Finset.Ioc c d, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ := by
    calc _ ≤ ‖(∑ n ∈ Finset.Ioc a b, (trapWeight N (n : ℝ) : ℂ) * nit t n) +
              (∑ n ∈ Finset.Ioc b c, (trapWeight N (n : ℝ) : ℂ) * nit t n)‖ +
              ‖∑ n ∈ Finset.Ioc c d, (trapWeight N (n : ℝ) : ℂ) * nit t n‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hpow_nonneg : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  linarith

theorem trap_dirichlet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (t : ℝ), 4 ≤ N → t ≠ 0 → |t| ≤ 4 * (N : ℝ) →
      ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
        C * ((N : ℝ) / t ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3)) := by
  refine ⟨100000, by norm_num, ?_⟩
  intro N t hN ht ht_hi
  by_cases hsmall : |t| ≤ (N : ℝ) ^ ((2 : ℝ) / 3)
  · have h := trap_dirichlet_small_t hN ht hsmall
    have hnonneg : 0 ≤ (N : ℝ) / t ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    linarith
  · push Not at hsmall
    have h := trap_dirichlet_large_t hN hsmall ht_hi
    have hnonneg : 0 ≤ (N : ℝ) / t ^ 2 := by positivity
    linarith

/-
## Section 6: Weyl–van der Corput `k`-th derivative test (`vdc_kth_deriv`)
-/

private lemma norm_sq_eq_mul_conj_re (w : ℂ) : ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma van_der_corput_ineq {M N H : ℕ} (hMN : M ≤ N) (hH : 1 ≤ H)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ = 1) :
    ‖∑ n ∈ Finset.Ioc M N, z n‖ ^ 2 ≤
      (((N - M : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) *
        (((N - M : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖) := by
  set I : Finset ℕ := Finset.Ioc M (N + H)
  let g : ℕ → ℕ → ℂ := fun m h ↦ if M + h < m ∧ m ≤ N + h then z (m - h) else 0
  have hI_card : (I.card : ℝ) = ((N - M : ℕ) : ℝ) + (H : ℝ) := by
    have hc : I.card = N - M + H := by simp only [I, Nat.card_Ioc]; omega
    rw [hc]; push_cast; ring
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  -- Step 1: `H * ∑_{Ioc M N} z n = ∑_{m ∈ I} ∑_{h ∈ range H} g m h`
  have hshift : ∀ h ∈ Finset.range H, ∑ m ∈ I, g m h = ∑ n ∈ Finset.Ioc M N, z n := by
    intro h hh
    rw [Finset.mem_range] at hh
    have hfilt : ∑ m ∈ I, g m h =
        ∑ m ∈ I.filter (fun m ↦ M + h < m ∧ m ≤ N + h), z (m - h) := by
      simp only [g, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hfilt]
    have hset : I.filter (fun m ↦ M + h < m ∧ m ≤ N + h) = Finset.Ioc (M + h) (N + h) := by
      ext m; simp only [I, Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hset]
    symm
    refine Finset.sum_nbij (fun n ↦ n + h) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ioc] at hn ⊢; omega
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Ioc] at hm
      exact ⟨m - h, by rw [Finset.mem_coe, Finset.mem_Ioc]; omega, by dsimp only; omega⟩
    · intro n _; simp
  have hH_mul : ((H : ℕ) : ℂ) * ∑ n ∈ Finset.Ioc M N, z n =
      ∑ m ∈ I, ∑ h ∈ Finset.range H, g m h := by
    rw [Finset.sum_comm]
    calc ((H : ℕ) : ℂ) * ∑ n ∈ Finset.Ioc M N, z n
        = ∑ _h ∈ Finset.range H, ∑ n ∈ Finset.Ioc M N, z n := by simp
      _ = ∑ h ∈ Finset.range H, ∑ m ∈ I, g m h :=
          Finset.sum_congr rfl fun h hh ↦ (hshift h hh).symm
  -- Step 2: Cauchy–Schwarz
  have hcs : ((H : ℝ) * ‖∑ n ∈ Finset.Ioc M N, z n‖) ^ 2 ≤
      (I.card : ℝ) * ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 := by
    have hnorm_eq : (H : ℝ) * ‖∑ n ∈ Finset.Ioc M N, z n‖ =
        ‖∑ m ∈ I, ∑ h ∈ Finset.range H, g m h‖ := by
      rw [← hH_mul, norm_mul, Complex.norm_natCast]
    rw [hnorm_eq]
    have htri : ‖∑ m ∈ I, ∑ h ∈ Finset.range H, g m h‖ ≤
        ∑ m ∈ I, (1 : ℝ) * ‖∑ h ∈ Finset.range H, g m h‖ := by
      simpa using norm_sum_le I (fun m ↦ ∑ h ∈ Finset.range H, g m h)
    have hsq : ‖∑ m ∈ I, ∑ h ∈ Finset.range H, g m h‖ ^ 2 ≤
        (∑ m ∈ I, (1 : ℝ) * ‖∑ h ∈ Finset.range H, g m h‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs' := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1 : ℝ))
      (fun m ↦ ‖∑ h ∈ Finset.range H, g m h‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs'
    exact le_trans hsq hcs'
  -- Step 3: Expand `∑ m ∈ I, ‖∑ h ∈ range H, g m h‖ ^ 2`
  let K : ℕ → ℕ → ℂ := fun h₁ h₂ ↦ ∑ m ∈ I, g m h₁ * starRingEnd ℂ (g m h₂)
  have hexpand : ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 =
      ∑ p ∈ Finset.range H ×ˢ Finset.range H, (K p.1 p.2).re := by
    have h1 : ∀ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H, (g m h₁ * starRingEnd ℂ (g m h₂)).re := by
      intro m _
      rw [norm_sq_eq_mul_conj_re, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
      rw [Complex.re_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
    rw [Complex.re_sum]
  -- Evaluate `K h₁ h₂` on diagonal and off-diagonal
  have hK_diag : ∀ h ∈ Finset.range H, (K h h).re = ((N - M : ℕ) : ℝ) := by
    intro h hh
    rw [Finset.mem_range] at hh
    have h1 : K h h = ∑ m ∈ I, (if M + h < m ∧ m ≤ N + h then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [g]
      split_ifs
      · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
      · simp
    rw [h1, Complex.re_sum]
    have h2 : ∑ m ∈ I, (if M + h < m ∧ m ≤ N + h then (1 : ℂ) else 0).re =
        ((I.filter (fun m ↦ M + h < m ∧ m ≤ N + h)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    rw [h2]
    have hset : I.filter (fun m ↦ M + h < m ∧ m ≤ N + h) = Finset.Ioc (M + h) (N + h) := by
      ext m; simp only [I, Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hset, Nat.card_Ioc]
    have : N + h - (M + h) = N - M := by omega
    rw [this]
  have hK_lt : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H, h₁ < h₂ →
      K h₁ h₂ = ∑ n ∈ Finset.Ioc M (N - (h₂ - h₁)),
        z (n + (h₂ - h₁)) * starRingEnd ℂ (z n) := by
    intro h₁ hh₁ h₂ hh₂ hlt
    rw [Finset.mem_range] at hh₁ hh₂
    have h1 : K h₁ h₂ = ∑ m ∈ I.filter (fun m ↦ M + h₂ < m ∧ m ≤ N + h₁),
        z (m - h₁) * starRingEnd ℂ (z (m - h₂)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [g]
      by_cases hc1 : M + h₁ < m ∧ m ≤ N + h₁ <;> by_cases hc2 : M + h₂ < m ∧ m ≤ N + h₂
      · rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left ⟨hc2.1, hc1.2⟩]
      · rw [ite_eq_left hc1, ite_eq_right hc2, map_zero, mul_zero, ite_eq_right (by omega)]
      · rw [ite_eq_right hc1, zero_mul, ite_eq_right (by omega)]
      · rw [ite_eq_right hc1, zero_mul, ite_eq_right (by omega)]
    rw [h1]
    have hset : I.filter (fun m ↦ M + h₂ < m ∧ m ≤ N + h₁) = Finset.Ioc (M + h₂) (N + h₁) := by
      ext m; simp only [I, Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hset]
    refine Finset.sum_nbij (fun m ↦ m - h₂) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ioc] at hm ⊢; omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ioc] at ha hb; dsimp only at hab; omega
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_Ioc] at hn
      exact ⟨n + h₂, by rw [Finset.mem_coe, Finset.mem_Ioc]; omega, by dsimp only; omega⟩
    · intro m hm
      rw [Finset.mem_Ioc] at hm
      have hsub : m - h₁ = m - h₂ + (h₂ - h₁) := by omega
      rw [hsub]
  have hK_symm : ∀ h₁ h₂, (K h₂ h₁).re = (K h₁ h₂).re := by
    intro h₁ h₂
    have hc : K h₂ h₁ = starRingEnd ℂ (K h₁ h₂) := by
      simp only [K, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hc, Complex.conj_re]
  -- Split `range H ×ˢ range H` into diagonal, upper triangle, lower triangle
  set P := Finset.range H ×ˢ Finset.range H
  set Pdiag := P.filter (fun p ↦ p.1 = p.2)
  set Plt := P.filter (fun p ↦ p.1 < p.2)
  set Pgt := P.filter (fun p ↦ p.2 < p.1)
  have hP_union : P = Pdiag ∪ (Plt ∪ Pgt) := by
    ext p
    simp only [Pdiag, Plt, Pgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj1 : Disjoint Pdiag (Plt ∪ Pgt) := by
    rw [Finset.disjoint_left]
    intro p hp; simp only [Pdiag, Plt, Pgt, Finset.mem_filter, Finset.mem_union] at hp ⊢; omega
  have hdisj2 : Disjoint Plt Pgt := by
    rw [Finset.disjoint_left]
    intro p hp; simp only [Plt, Pgt, Finset.mem_filter] at hp ⊢; omega
  have hdiag_sum : ∑ p ∈ Pdiag, (K p.1 p.2).re = (H : ℝ) * ((N - M : ℕ) : ℝ) := by
    have hbij : ∑ p ∈ Pdiag, (K p.1 p.2).re = ∑ h ∈ Finset.range H, (K h h).re := by
      symm
      refine Finset.sum_nbij (fun h ↦ (h, h)) ?_ ?_ ?_ ?_
      · intro h hh; simp [Pdiag, P, hh]
      · intro a _ b _ hab; simpa using hab
      · intro p hp
        simp only [Finset.mem_coe, Pdiag, P, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
      · intro _ _; rfl
    rw [hbij]
    calc ∑ h ∈ Finset.range H, (K h h).re
        = ∑ _h ∈ Finset.range H, ((N - M : ℕ) : ℝ) := Finset.sum_congr rfl hK_diag
      _ = (H : ℝ) * ((N - M : ℕ) : ℝ) := by simp
  have hgt_eq_lt : ∑ p ∈ Pgt, (K p.1 p.2).re = ∑ p ∈ Plt, (K p.1 p.2).re := by
    refine Finset.sum_nbij (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Pgt, Plt, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro a _ b _ hab; exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    · intro p hp
      simp only [Finset.mem_coe, Plt, P, Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_coe, Pgt, P, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _; exact hK_symm p.2 p.1
  have hlt_bd : ∑ p ∈ Plt, (K p.1 p.2).re ≤
      (H : ℝ) * ∑ d ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ := by
    have hmaps : ∀ p ∈ Plt, p.2 - p.1 ∈ Finset.Ico 1 H := by
      intro p hp
      simp only [Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_Ico]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    set F := Plt.filter (fun p ↦ p.2 - p.1 = d)
    have hF_card : (F.card : ℝ) ≤ (H : ℝ) := by
      have hinj : F.card ≤ (Finset.range H).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          simp only [F, Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_coe] at hp ⊢
          exact hp.1.1.1
        · intro a ha b hb hab
          simp only [F, Plt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_coe] at ha hb
          exact Prod.ext hab (by omega)
      simpa using (Nat.cast_le (α := ℝ)).mpr hinj
    calc ∑ p ∈ F, (K p.1 p.2).re
        ≤ ∑ _p ∈ F, ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          simp only [F, Plt, P, Finset.mem_filter, Finset.mem_product] at hp
          rw [hK_lt p.1 hp.1.1.1 p.2 hp.1.1.2 hp.1.2, hp.2]
          exact Complex.re_le_norm _
      _ = (F.card : ℝ) * ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ := by simp
      _ ≤ (H : ℝ) * ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖ :=
          mul_le_mul_of_nonneg_right hF_card (norm_nonneg _)
  have hsum_bd : ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 ≤
      (H : ℝ) * (((N - M : ℕ) : ℝ) +
        2 * ∑ d ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖) := by
    rw [hexpand, hP_union, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
      hdiag_sum, hgt_eq_lt]
    linarith
  have hmain : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc M N, z n‖ ^ 2 ≤
      (((N - M : ℕ) : ℝ) + (H : ℝ)) *
        ((H : ℝ) * (((N - M : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖)) := by
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ioc M N, z n‖ ^ 2
        = ((H : ℝ) * ‖∑ n ∈ Finset.Ioc M N, z n‖) ^ 2 := by ring
      _ ≤ (I.card : ℝ) * ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 := hcs
      _ = (((N - M : ℕ) : ℝ) + (H : ℝ)) * ∑ m ∈ I, ‖∑ h ∈ Finset.range H, g m h‖ ^ 2 := by
          rw [hI_card]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
  have hH2_pos : (0 : ℝ) < (H : ℝ) ^ 2 := sq_pos_of_pos hH_pos
  have hdiv := (le_div_iff₀' hH2_pos).mpr hmain
  refine le_trans hdiv ?_
  have heq : (((N - M : ℕ) : ℝ) + (H : ℝ)) *
      ((H : ℝ) * (((N - M : ℕ) : ℝ) +
        2 * ∑ d ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖)) / (H : ℝ) ^ 2 =
      (((N - M : ℕ) : ℝ) + (H : ℝ)) / (H : ℝ) *
        (((N - M : ℕ) : ℝ) +
          2 * ∑ d ∈ Finset.Ico 1 H,
            ‖∑ n ∈ Finset.Ioc M (N - d), z (n + d) * starRingEnd ℂ (z n)‖) := by
    field_simp [ne_of_gt hH_pos]
  rw [heq]

private lemma sum_rpow_neg_le {H : ℕ} (hH : 1 ≤ H) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 1 / 2) :
    ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α) ≤ 2 * (H : ℝ) ^ (1 - α) := by
  have hstep : ∀ d ∈ Finset.Ico 1 H,
      (1 - α) * (d : ℝ) ^ (-α) ≤ (d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α) := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    have hlt : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - 1 < d)
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Set.Icc ((d - 1 : ℕ) : ℝ) (d : ℝ)) := by
      intro x _
      exact (Real.continuousAt_rpow_const x (1 - α) (Or.inr (by linarith))).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ((d - 1 : ℕ) : ℝ) (d : ℝ),
        HasDerivAt (fun u : ℝ ↦ u ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
      intro x hx
      have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
      have h := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (ne_of_gt hx0))
      refine h.congr_deriv ?_
      have : 1 - α - 1 = -α := by ring
      rw [this]
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (1 - α))
      (fun x ↦ (1 - α) * x ^ (-α)) hlt hcont hderiv
    have hlen : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hd1]
      push_cast
      ring
    rw [hlen, div_one] at hξ_eq
    have hξ_pos : 0 < ξ := lt_of_le_of_lt (by positivity) hξ.1
    have hrpow : (d : ℝ) ^ (-α) ≤ ξ ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos (le_of_lt hξ.2) (by linarith)
    nlinarith
  have htele : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α)) =
      ((H - 1 : ℕ) : ℝ) ^ (1 - α) := by
    have h : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α)) =
        ∑ d ∈ Finset.Ico 0 (H - 1), (((d + 1 : ℕ) : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) := by
      refine Finset.sum_nbij (fun d ↦ d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
      · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k + 1, by rw [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
      · intro d hd
        rw [Finset.mem_Ico] at hd
        have : d - 1 + 1 = d := by omega
        rw [this]
    rw [h, sum_Ico_sub_eq 0 (H - 1) (Nat.zero_le _) (fun d ↦ (d : ℝ) ^ (1 - α))]
    simp [Real.zero_rpow (by linarith : 1 - α ≠ 0)]
  have hsum : (1 - α) * ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α) ≤ (H : ℝ) ^ (1 - α) := by
    calc (1 - α) * ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α)
        = ∑ d ∈ Finset.Ico 1 H, (1 - α) * (d : ℝ) ^ (-α) := Finset.mul_sum _ _ _
      _ ≤ ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) ^ (1 - α) - ((d - 1 : ℕ) : ℝ) ^ (1 - α)) :=
          Finset.sum_le_sum hstep
      _ = ((H - 1 : ℕ) : ℝ) ^ (1 - α) := htele
      _ ≤ (H : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le H 1) (by linarith)
  have hsum_nonneg : 0 ≤ ∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  nlinarith

private lemma vdc_shift_deriv_bounds {k M N d : ℕ} (hMd : M < N - d) (hd : 1 ≤ d)
    {g : ℝ → ℝ} {lam R : ℝ} (hlam : 0 < lam)
    (hg_diff : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ (k + 1) g x)
    (hg_bd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ iteratedDeriv (k + 1) g x ∧ iteratedDeriv (k + 1) g x ≤ R * lam) :
    (∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ), ContDiffAt ℝ k (fun u ↦ g (u + (d : ℝ)) - g u) x) ∧
    (∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ),
      (d : ℝ) * lam ≤ |iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x| ∧
      |iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x| ≤ R * ((d : ℝ) * lam)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsub_eq : ((N - d : ℕ) : ℝ) + (d : ℝ) = (N : ℝ) := by
    have : N - d + d = N := by omega
    exact_mod_cast this
  have hIcc_sub : ∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ),
      Set.Icc x (x + (d : ℝ)) ⊆ Set.Icc (M : ℝ) (N : ℝ) := by
    intro x hx u hu
    exact ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2, hsub_eq]⟩
  have hdiff_shift : ∀ x ∈ Set.Icc (M : ℝ) ((N - d : ℕ) : ℝ),
      ContDiffAt ℝ k (fun u ↦ g (u + (d : ℝ))) x ∧ ContDiffAt ℝ k g x := by
    intro x hx
    have hx1 : x ∈ Set.Icc (M : ℝ) (N : ℝ) := hIcc_sub x hx ⟨le_refl _, by linarith⟩
    have hx2 : x + (d : ℝ) ∈ Set.Icc (M : ℝ) (N : ℝ) := hIcc_sub x hx ⟨by linarith, le_refl _⟩
    have h1 : ContDiffAt ℝ k (fun u ↦ g (u + (d : ℝ))) x :=
      ((hg_diff (x + (d : ℝ)) hx2).comp x (contDiffAt_id.add contDiffAt_const)).of_le
        (by exact_mod_cast Nat.le_succ k)
    have h2 : ContDiffAt ℝ k g x := (hg_diff x hx1).of_le (by exact_mod_cast Nat.le_succ k)
    exact ⟨h1, h2⟩
  refine ⟨fun x hx ↦ (hdiff_shift x hx).1.sub (hdiff_shift x hx).2, ?_⟩
  intro x hx
  have hsub := hIcc_sub x hx
  have ⟨h1, h2⟩ := hdiff_shift x hx
  have hid : iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x =
      iteratedDeriv k g (x + (d : ℝ)) - iteratedDeriv k g x := by
    have h := iteratedDeriv_sub h1 h2
    rw [iteratedDeriv_comp_add_const] at h
    exact h
  have hderiv_k : ∀ u ∈ Set.Icc x (x + (d : ℝ)),
      HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g u) u :=
    fun u hu ↦ hasDerivAt_iteratedDeriv_of_contDiffAt k (hg_diff u (hsub hu))
  have hcont_k : ContinuousOn (iteratedDeriv k g) (Set.Icc x (x + (d : ℝ))) :=
    fun u hu ↦ (hderiv_k u hu).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv k g)
    (iteratedDeriv (k + 1) g) (by linarith : x < x + (d : ℝ)) hcont_k
    (fun u hu ↦ hderiv_k u ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
  have hval : iteratedDeriv k (fun u ↦ g (u + (d : ℝ)) - g u) x =
      (d : ℝ) * iteratedDeriv (k + 1) g ξ := by
    rw [hid]
    have hden : x + (d : ℝ) - x = (d : ℝ) := by ring
    rw [hden, eq_div_iff (ne_of_gt hd_pos)] at hξ_eq
    linarith
  have hξ_bd := hg_bd ξ (hsub ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩)
  rw [hval, abs_of_pos (mul_pos hd_pos (lt_of_lt_of_le hlam hξ_bd.1))]
  exact ⟨mul_le_mul_of_nonneg_left hξ_bd.1 (le_of_lt hd_pos), by nlinarith [hξ_bd.2]⟩

private lemma vdc_kth_deriv_pos_step {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC1 : 1 ≤ C)
    (hC_bd : ∀ (M N : ℕ) (f : ℝ → ℝ) (lam R : ℝ),
      M ≤ N → 0 < lam → 1 ≤ R →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ k f x) →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ R * lam) →
      ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤
        C * R * (((N - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / ((2 : ℝ) ^ k - 2)) +
          ((N - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / (2 : ℝ) ^ (k - 1)) *
            lam ^ (-((1 : ℝ) / ((2 : ℝ) ^ k - 2)))))
    {M N : ℕ} {g : ℝ → ℝ} {lam R : ℝ}
    (hMN : M ≤ N) (hlt : M < N) (hlam : 0 < lam) (hR : 1 ≤ R)
    (hH1 : 1 ≤ lam ^ (-(1 : ℝ) / ((2 : ℝ) ^ k - 1)))
    (hHL : lam ^ (-(1 : ℝ) / ((2 : ℝ) ^ k - 1)) ≤ ((N - M : ℕ) : ℝ))
    (hg_diff : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ (k + 1) g x)
    (hg_bd : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ iteratedDeriv (k + 1) g x ∧ iteratedDeriv (k + 1) g x ≤ R * lam) :
    ‖∑ n ∈ Finset.Ioc M N, exp2piI (g (n : ℝ))‖ ≤
      5 * C * R * (((N - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / (2 * ((2 : ℝ) ^ k - 1))) +
        ((N - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / (2 : ℝ) ^ k) *
          lam ^ (-((1 : ℝ) / (2 * ((2 : ℝ) ^ k - 1))))) := by
  set L : ℝ := ((N - M : ℕ) : ℝ) with hL_def
  have hL_pos : 0 < L := by rw [hL_def]; exact_mod_cast (by omega : 0 < N - M)
  set K : ℝ := (2 : ℝ) ^ k with hK_def
  have hK_ge : 4 ≤ K := by
    rw [hK_def]
    have : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have hK_pos : 0 < K := by linarith
  have hK2_pos : 0 < K - 2 := by linarith
  have hK1_pos : 0 < K - 1 := by linarith
  have hKprev_eq : (2 : ℝ) ^ (k - 1) = K / 2 := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hK_def]
    conv_rhs => rw [hk1, pow_succ]
    ring
  set α : ℝ := 1 / (K - 2) with hα_def
  set β : ℝ := 1 - 2 / (K / 2) with hβ_def
  set α' : ℝ := 1 / (2 * (K - 1)) with hα'_def
  set β' : ℝ := 1 - 2 / K with hβ'_def
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  have hα_le : α ≤ 1 / 2 := by
    rw [hα_def, div_le_div_iff₀ hK2_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hβ_nonneg : 0 ≤ β := by
    rw [hβ_def, sub_nonneg, div_le_one (by linarith)]
    linarith
  set H_real : ℝ := lam ^ (-(1 : ℝ) / (K - 1)) with hHreal_def
  have hHreal_pos : 0 < H_real := Real.rpow_pos_of_pos hlam _
  set H : ℕ := Nat.floor H_real with hH_def
  have hH_ge1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.lt_floor_add_one H_real
    rw [← hH_def, h0] at this
    simp at this
    linarith)
  have hH_le_real : (H : ℝ) ≤ H_real := Nat.floor_le (le_of_lt hHreal_pos)
  have hH_ge_half : H_real / 2 ≤ (H : ℝ) := by
    have hlt1 : H_real < (H : ℝ) + 1 := Nat.lt_floor_add_one H_real
    have hH1R : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge1
    linarith
  have hH_le_L : (H : ℝ) ≤ L := le_trans hH_le_real hHL
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  -- Apply van der Corput A-process
  have hvdc_A := van_der_corput_ineq hMN hH_ge1 (fun n ↦ exp2piI (g (n : ℝ)))
    (fun _ ↦ norm_exp2piI _)
  -- Apply induction hypothesis to each shift `d ∈ Ico 1 H`
  have hSd_bd : ∀ d ∈ Finset.Ico 1 H,
      ‖∑ n ∈ Finset.Ioc M (N - d),
        exp2piI (g ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (exp2piI (g (n : ℝ)))‖ ≤
      C * R * (L * ((d : ℝ) * lam) ^ α + L ^ β * ((d : ℝ) * lam) ^ (-α)) := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    by_cases hMd : N - d ≤ M
    · have hemp : Finset.Ioc M (N - d) = ∅ := Finset.Ioc_eq_empty_of_le hMd
      rw [hemp, Finset.sum_empty, norm_zero]
      positivity
    push Not at hMd
    let gd : ℝ → ℝ := fun x ↦ g (x + (d : ℝ)) - g x
    have hcongr : ∑ n ∈ Finset.Ioc M (N - d),
        exp2piI (g ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (exp2piI (g (n : ℝ))) =
        ∑ n ∈ Finset.Ioc M (N - d), exp2piI (gd (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [gd, Nat.cast_add]
      exact (exp2piI_sub _ _).symm
    rw [hcongr]
    obtain ⟨hgd_diff, hgd_bd⟩ := vdc_shift_deriv_bounds hMd hd.1 hlam hg_diff hg_bd
    have hih_d := hC_bd M (N - d) gd ((d : ℝ) * lam) R (le_of_lt hMd)
      (mul_pos hd_pos hlam) hR hgd_diff hgd_bd
    have hlen_d : ((N - d - M : ℕ) : ℝ) ≤ L := by
      rw [hL_def]
      exact_mod_cast (by omega : N - d - M ≤ N - M)
    rw [hKprev_eq] at hih_d
    refine le_trans hih_d ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hlen_d (by positivity)
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hlen_d hβ_nonneg) (by positivity)
  -- Sum `hSd_bd` over `d ∈ Ico 1 H`
  have hsum_d1 : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ α ≤
      (H : ℝ) * (H_real * lam) ^ α := by
    calc ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ α
        ≤ ∑ _d ∈ Finset.Ico 1 H, (H_real * lam) ^ α := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [Finset.mem_Ico] at hd
          have hd_le : (d : ℝ) ≤ H_real := le_trans (by exact_mod_cast le_of_lt hd.2) hH_le_real
          exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hd_le (le_of_lt hlam))
            (le_of_lt hα_pos)
      _ = ((H - 1 : ℕ) : ℝ) * (H_real * lam) ^ α := by simp
      _ ≤ (H : ℝ) * (H_real * lam) ^ α :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) (by positivity)
  have hsum_d2 : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ (-α) ≤
      4 * (H : ℝ) * (H_real * lam) ^ (-α) := by
    have hfactor : ∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ (-α) =
        (∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α)) * lam ^ (-α) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ Real.mul_rpow (by positivity) (le_of_lt hlam)
    rw [hfactor]
    have hsum_neg := sum_rpow_neg_le hH_ge1 hα_pos hα_le
    have hH_rpow_split : (H : ℝ) ^ (1 - α) = (H : ℝ) * (H : ℝ) ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add hH_pos, Real.rpow_one]
    have hH_neg_le : (H : ℝ) ^ (-α) ≤ 2 * H_real ^ (-α) := by
      have h1 : (H : ℝ) ^ (-α) ≤ (H_real / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hH_ge_half (by linarith)
      have h2 : (H_real / 2) ^ (-α) = 2 ^ α * H_real ^ (-α) := by
        rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt hHreal_pos) (by positivity),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          neg_neg, mul_comm]
      have h2α : (2 : ℝ) ^ α ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (2 : ℝ) ^ α * H_real ^ (-α) ≤ 2 * H_real ^ (-α) :=
        mul_le_mul_of_nonneg_right h2α (by positivity)
      linarith
    have hprod_eq : H_real ^ (-α) * lam ^ (-α) = (H_real * lam) ^ (-α) :=
      (Real.mul_rpow (le_of_lt hHreal_pos) (le_of_lt hlam)).symm
    calc (∑ d ∈ Finset.Ico 1 H, (d : ℝ) ^ (-α)) * lam ^ (-α)
        ≤ (2 * (H : ℝ) ^ (1 - α)) * lam ^ (-α) :=
          mul_le_mul_of_nonneg_right hsum_neg (by positivity)
      _ = 2 * (H : ℝ) * ((H : ℝ) ^ (-α) * lam ^ (-α)) := by rw [hH_rpow_split]; ring
      _ ≤ 2 * (H : ℝ) * ((2 * H_real ^ (-α)) * lam ^ (-α)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hH_neg_le (by positivity)
      _ = 4 * (H : ℝ) * (H_real * lam) ^ (-α) := by rw [← hprod_eq]; ring
  -- Key exponent identities: `(H_real * lam) ^ α = lam ^ (1 / (K - 1))`
  have hHlam_pow : (H_real * lam) ^ α = lam ^ ((1 : ℝ) / (K - 1)) := by
    rw [hHreal_def]
    conv_lhs => arg 1; rhs; rw [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam, ← Real.rpow_mul (le_of_lt hlam)]
    congr 1
    rw [hα_def]
    field_simp [ne_of_gt hK1_pos, ne_of_gt hK2_pos]
    ring
  have hHlam_neg_pow : (H_real * lam) ^ (-α) = lam ^ (-((1 : ℝ) / (K - 1))) := by
    rw [Real.rpow_neg (by positivity), hHlam_pow, ← Real.rpow_neg (le_of_lt hlam)]
  have hHinv : 1 / H_real = lam ^ ((1 : ℝ) / (K - 1)) := by
    rw [hHreal_def, one_div, ← Real.rpow_neg (le_of_lt hlam)]
    congr 1; ring
  have hL_ratio : (L + (H : ℝ)) / (H : ℝ) ≤ 2 * L / (H : ℝ) := by
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hH_pos)
  have hL_ratio_Hreal : 2 * L / (H : ℝ) * L ≤ 4 * L ^ 2 * lam ^ ((1 : ℝ) / (K - 1)) := by
    have h1 : 1 / (H : ℝ) ≤ 2 / H_real := by
      rw [div_le_div_iff₀ hH_pos hHreal_pos]; linarith
    calc 2 * L / (H : ℝ) * L = 2 * L ^ 2 * (1 / (H : ℝ)) := by ring
      _ ≤ 2 * L ^ 2 * (2 / H_real) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * L ^ 2 * (1 / H_real) := by ring
      _ = 4 * L ^ 2 * lam ^ ((1 : ℝ) / (K - 1)) := by rw [hHinv]
  have hsum_Sd_total : ∑ d ∈ Finset.Ico 1 H,
      ‖∑ n ∈ Finset.Ioc M (N - d),
        exp2piI (g ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (exp2piI (g (n : ℝ)))‖ ≤
      C * R * (H : ℝ) * (L * lam ^ ((1 : ℝ) / (K - 1)) +
        4 * L ^ β * lam ^ (-((1 : ℝ) / (K - 1)))) := by
    calc ∑ d ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ioc M (N - d),
            exp2piI (g ((n + d : ℕ) : ℝ)) * starRingEnd ℂ (exp2piI (g (n : ℝ)))‖
        ≤ ∑ d ∈ Finset.Ico 1 H,
            (C * R * (L * ((d : ℝ) * lam) ^ α + L ^ β * ((d : ℝ) * lam) ^ (-α))) :=
          Finset.sum_le_sum hSd_bd
      _ = C * R * (L * (∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ α) +
            L ^ β * (∑ d ∈ Finset.Ico 1 H, ((d : ℝ) * lam) ^ (-α))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C * R * (L * ((H : ℝ) * (H_real * lam) ^ α) +
            L ^ β * (4 * (H : ℝ) * (H_real * lam) ^ (-α))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hsum_d1 (le_of_lt hL_pos)
          · exact mul_le_mul_of_nonneg_left hsum_d2 (by positivity)
      _ = C * R * (H : ℝ) * (L * lam ^ ((1 : ℝ) / (K - 1)) +
            4 * L ^ β * lam ^ (-((1 : ℝ) / (K - 1)))) := by
          rw [hHlam_pow, hHlam_neg_pow]; ring
  have hL_sq_beta : L * L ^ β = (L ^ β') ^ 2 := by
    rw [← Real.rpow_natCast (L ^ β') 2, ← Real.rpow_mul (le_of_lt hL_pos)]
    conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL_pos]
    congr 1
    rw [hβ_def, hβ'_def]
    field_simp [ne_of_gt hK_pos]
    ring
  have hlam_sq1 : lam ^ ((1 : ℝ) / (K - 1)) = (lam ^ α') ^ 2 := by
    rw [← Real.rpow_natCast (lam ^ α') 2, ← Real.rpow_mul (le_of_lt hlam)]
    congr 1; rw [hα'_def]; push_cast; field_simp [ne_of_gt hK1_pos]
  have hlam_sq2 : lam ^ (-((1 : ℝ) / (K - 1))) = (lam ^ (-α')) ^ 2 := by
    rw [← Real.rpow_natCast (lam ^ (-α')) 2, ← Real.rpow_mul (le_of_lt hlam)]
    congr 1; rw [hα'_def]; push_cast; field_simp [ne_of_gt hK1_pos]
  have hsq_bound : ‖∑ n ∈ Finset.Ioc M N, exp2piI (g (n : ℝ))‖ ^ 2 ≤
      (5 * C * R * (L * lam ^ α' + L ^ β' * lam ^ (-α'))) ^ 2 := by
    have hv1 : ‖∑ n ∈ Finset.Ioc M N, exp2piI (g (n : ℝ))‖ ^ 2 ≤
        2 * L / (H : ℝ) * (L + 2 * (C * R * (H : ℝ) *
          (L * lam ^ ((1 : ℝ) / (K - 1)) + 4 * L ^ β * lam ^ (-((1 : ℝ) / (K - 1)))))) := by
      refine le_trans hvdc_A ?_
      apply mul_le_mul hL_ratio
      · linarith
      · positivity
      · positivity
    have hv2 : 2 * L / (H : ℝ) * (L + 2 * (C * R * (H : ℝ) *
          (L * lam ^ ((1 : ℝ) / (K - 1)) + 4 * L ^ β * lam ^ (-((1 : ℝ) / (K - 1)))))) =
        2 * L / (H : ℝ) * L + 4 * C * R * L ^ 2 * lam ^ ((1 : ℝ) / (K - 1)) +
          16 * C * R * (L * L ^ β) * lam ^ (-((1 : ℝ) / (K - 1))) := by
      field_simp [ne_of_gt hH_pos]; ring
    rw [hv2, hL_sq_beta, hlam_sq1, hlam_sq2] at hv1
    have hterm1 : 2 * L / (H : ℝ) * L ≤ 4 * L ^ 2 * (lam ^ α') ^ 2 := by
      rwa [← hlam_sq1]
    have hCR : 1 ≤ C * R := one_le_mul_of_one_le_of_one_le hC1 hR
    have hX_nonneg : 0 ≤ L * lam ^ α' :=
      mul_nonneg (le_of_lt hL_pos) (Real.rpow_nonneg (le_of_lt hlam) _)
    have hY_nonneg : 0 ≤ L ^ β' * lam ^ (-α') :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hL_pos) _) (Real.rpow_nonneg (le_of_lt hlam) _)
    set X : ℝ := L * lam ^ α'
    set Y : ℝ := L ^ β' * lam ^ (-α')
    have hX1 : 4 * L ^ 2 * (lam ^ α') ^ 2 = 4 * X ^ 2 := by simp only [X]; ring
    have hX2 : 4 * C * R * L ^ 2 * (lam ^ α') ^ 2 = 4 * C * R * X ^ 2 := by simp only [X]; ring
    have hY2 : 16 * C * R * (L ^ β') ^ 2 * (lam ^ (-α')) ^ 2 = 16 * C * R * Y ^ 2 := by
      simp only [Y]; ring
    rw [hX2, hY2] at hv1
    rw [hX1] at hterm1
    have h20 : (4 + 4 * C * R) * X ^ 2 + 16 * C * R * Y ^ 2 ≤
        25 * (C * R) ^ 2 * (X + Y) ^ 2 := by
      have h1 : 4 + 4 * C * R ≤ 25 * (C * R) ^ 2 := by nlinarith only [hCR]
      have h2 : 16 * C * R ≤ 25 * (C * R) ^ 2 := by nlinarith only [hCR]
      have hXY : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by nlinarith only [hX_nonneg, hY_nonneg]
      nlinarith only [h1, h2, hXY, hCR, sq_nonneg X, sq_nonneg Y]
    have h5sq : (5 * C * R * (X + Y)) ^ 2 = 25 * (C * R) ^ 2 * (X + Y) ^ 2 := by ring
    rw [h5sq]
    linarith only [hv1, hterm1, h20]
  have hrhs_nonneg : 0 ≤ 5 * C * R * (L * lam ^ α' + L ^ β' * lam ^ (-α')) :=
    mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (le_of_lt hL_pos) (Real.rpow_nonneg (le_of_lt hlam) _))
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hL_pos) _) (Real.rpow_nonneg (le_of_lt hlam) _)))
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hrhs_nonneg hsq_bound

private lemma vdc_kth_deriv_aux (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M N : ℕ) (f : ℝ → ℝ) (lam R : ℝ),
      M ≤ N → 0 < lam → 1 ≤ R →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ k f x) →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ R * lam) →
      ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤
        C * R * (((N - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / ((2 : ℝ) ^ k - 2)) +
          ((N - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / (2 : ℝ) ^ (k - 1)) *
            lam ^ (-((1 : ℝ) / ((2 : ℝ) ^ k - 2)))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨16, by norm_num, ?_⟩
    intro M N f lam R hMN hlam hR hdiff hbd
    have h2 := vdc_2nd_deriv hMN f hlam hR hdiff hbd
    have hexp1 : (1 : ℝ) / ((2 : ℝ) ^ (2 : ℕ) - 2) = 1 / 2 := by norm_num
    have hexp2 : (1 : ℝ) - (2 : ℝ) / (2 : ℝ) ^ ((2 : ℕ) - 1) = 0 := by norm_num
    rw [hexp1, hexp2, Real.rpow_zero, one_mul, ← Real.sqrt_eq_rpow,
      Real.rpow_neg (le_of_lt hlam), ← Real.sqrt_eq_rpow, ← one_div]
    exact h2
  | succ k hk ih =>
    obtain ⟨C, hC1, hC_bd⟩ := ih
    refine ⟨5 * C, by linarith, ?_⟩
    intro M N f lam R hMN hlam hR hdiff hbd
    by_cases heq : M = N
    · subst heq
      simp only [Finset.Ioc_eq_empty_of_le (le_refl M), Finset.sum_empty, norm_zero]
      positivity
    have hlt : M < N := by omega
    set L : ℝ := ((N - M : ℕ) : ℝ) with hL_def
    have hL1 : 1 ≤ L := by rw [hL_def]; exact_mod_cast (by omega : 1 ≤ N - M)
    have hL_pos : 0 < L := by linarith
    set K : ℝ := (2 : ℝ) ^ k with hK_def
    have hK_ge : 4 ≤ K := by
      rw [hK_def]
      have : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    have hK_pos : 0 < K := by linarith
    have hK1_pos : 0 < K - 1 := by linarith
    have h2K2_eq : (2 : ℝ) ^ (k + 1) - 2 = 2 * (K - 1) := by
      rw [pow_succ]; ring
    set α' : ℝ := 1 / (2 * (K - 1)) with hα'_def
    set β' : ℝ := 1 - 2 / K with hβ'_def
    have htarget_rw :
        L * lam ^ ((1 : ℝ) / ((2 : ℝ) ^ (k + 1) - 2)) +
          L ^ (1 - (2 : ℝ) / (2 : ℝ) ^ (k + 1 - 1)) *
            lam ^ (-((1 : ℝ) / ((2 : ℝ) ^ (k + 1) - 2))) =
        L * lam ^ α' + L ^ β' * lam ^ (-α') := by
      rw [h2K2_eq, Nat.add_sub_cancel]
    rw [htarget_rw]
    have htriv_S : ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤ L := by
      calc ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖
          ≤ ∑ n ∈ Finset.Ioc M N, ‖exp2piI (f (n : ℝ))‖ := norm_sum_le _ _
        _ = L := by simp [norm_exp2piI, hL_def]
    set H_real : ℝ := lam ^ (-(1 : ℝ) / (K - 1)) with hHreal_def
    -- Edge case 1: `H_real < 1` (so `lam > 1`)
    by_cases hH1 : H_real < 1
    · have hlam_gt1 : 1 ≤ lam := by
        by_contra hlt1
        push Not at hlt1
        have hge1 : 1 ≤ lam ^ (-(1 : ℝ) / (K - 1)) := by
          have hneg_exp : -(1 : ℝ) / (K - 1) ≤ 0 := by
            rw [neg_div]; exact neg_nonpos.mpr (by positivity)
          have h1 := Real.rpow_le_rpow_of_nonpos hlam (le_of_lt hlt1) hneg_exp
          rwa [Real.one_rpow] at h1
        linarith
      have hpow_ge1 : 1 ≤ lam ^ α' := Real.one_le_rpow hlam_gt1 (by positivity)
      have hL_le : L ≤ L * lam ^ α' := le_mul_of_one_le_right (le_of_lt hL_pos) hpow_ge1
      have h2_nonneg : 0 ≤ L ^ β' * lam ^ (-α') := by positivity
      have h5CR : 1 ≤ 5 * C * R := by nlinarith
      nlinarith
    push Not at hH1
    -- Edge case 2: `L < H_real`
    by_cases hHL : L < H_real
    · have hsqrt_H : H_real ^ ((1 : ℝ) / 2) = lam ^ (-α') := by
        rw [hHreal_def, ← Real.rpow_mul (le_of_lt hlam)]
        congr 1
        rw [hα'_def]
        field_simp [ne_of_gt hK1_pos]
      have hLhalf_le : L ^ ((1 : ℝ) / 2) ≤ lam ^ (-α') := by
        rw [← hsqrt_H]
        exact Real.rpow_le_rpow (le_of_lt hL_pos) (le_of_lt hHL) (by norm_num)
      have hexp_ge1 : 1 ≤ β' + 1 / 2 := by
        rw [hβ'_def]
        have h2K : 2 / K ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
      have hL_le : L ≤ L ^ β' * lam ^ (-α') := by
        calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
          _ ≤ L ^ (β' + 1 / 2) := Real.rpow_le_rpow_of_exponent_le hL1 hexp_ge1
          _ = L ^ β' * L ^ ((1 : ℝ) / 2) := Real.rpow_add hL_pos _ _
          _ ≤ L ^ β' * lam ^ (-α') := mul_le_mul_of_nonneg_left hLhalf_le (by positivity)
      have h1_nonneg : 0 ≤ L * lam ^ α' := by positivity
      have h5CR : 1 ≤ 5 * C * R := by nlinarith
      nlinarith
    push Not at hHL
    -- Main interior case: `1 ≤ H_real ≤ L`
    -- First reduce to positive `(k + 1)`-th derivative via `constant_sign_on_Icc`
    suffices hpos_case : ∀ (g : ℝ → ℝ),
        (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ (k + 1) g x) →
        (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
          lam ≤ iteratedDeriv (k + 1) g x ∧ iteratedDeriv (k + 1) g x ≤ R * lam) →
        ‖∑ n ∈ Finset.Ioc M N, exp2piI (g (n : ℝ))‖ ≤
          5 * C * R * (L * lam ^ α' + L ^ β' * lam ^ (-α')) by
      have hcont : ContinuousOn (iteratedDeriv (k + 1) f) (Set.Icc (M : ℝ) (N : ℝ)) :=
        fun x hx ↦ (continuousAt_iteratedDeriv_of_contDiffAt (hdiff x hx)).continuousWithinAt
      rcases constant_sign_on_Icc (Nat.cast_le.mpr hMN) hcont hlam (fun x hx ↦ (hbd x hx).1) with
        hpos | hneg
      · refine hpos_case f hdiff fun x hx ↦ ⟨hpos x hx, ?_⟩
        have := (hbd x hx).2
        rwa [abs_of_pos (lt_of_lt_of_le hlam (hpos x hx))] at this
      · have hconj : ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ =
            ‖∑ n ∈ Finset.Ioc M N, exp2piI ((-f) (n : ℝ))‖ := by
          have h1 : ∑ n ∈ Finset.Ioc M N, exp2piI ((-f) (n : ℝ)) =
              starRingEnd ℂ (∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun n _ ↦ exp2piI_neg (f (n : ℝ))
          rw [h1, Complex.norm_conj]
        rw [hconj]
        refine hpos_case (-f) (fun x hx ↦ (hdiff x hx).neg) fun x hx ↦ ?_
        rw [iteratedDeriv_neg]
        refine ⟨hneg x hx, ?_⟩
        have := (hbd x hx).2
        rwa [← abs_neg, abs_of_pos (lt_of_lt_of_le hlam (hneg x hx))] at this
    intro g hg_diff hg_bd
    exact vdc_kth_deriv_pos_step hk hC1 hC_bd hMN hlt hlam hR hH1 hHL hg_diff hg_bd

/-- Elementary Weyl–van der Corput `k`-th derivative test for `k ≥ 2`, proved by
induction on `k` via the Weyl A-process Cauchy–Schwarz step and the `k = 2` base case. -/
theorem vdc_kth_deriv (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (f : ℝ → ℝ) (lam R : ℝ),
      M ≤ N → 0 < lam → 1 ≤ R →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ k f x) →
      (∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ R * lam) →
      ‖∑ n ∈ Finset.Ioc M N, exp2piI (f (n : ℝ))‖ ≤
        C * R * (((N - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / ((2 : ℝ) ^ k - 2)) +
          ((N - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / (2 : ℝ) ^ (k - 1)) *
            lam ^ (-((1 : ℝ) / ((2 : ℝ) ^ k - 2)))) := by
  obtain ⟨C, hC1, hC_bd⟩ := vdc_kth_deriv_aux k hk
  exact ⟨C, by linarith, hC_bd⟩

/-
## Section 7: Polynomial-range power saving (`zeta_poly_power_saving`)
-/

private lemma iteratedDeriv_log (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv k Real.log x =
      (-1 : ℝ) ^ (k - 1) * ((Nat.factorial (k - 1) : ℕ) : ℝ) / x ^ k := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    simp only [iteratedDeriv_one, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, pow_one, one_div]
    exact (Real.hasDerivAt_log hx).deriv
  | succ m hm ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m Real.log =ᶠ[nhds x]
        (fun u : ℝ ↦ (-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ) / u ^ m) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with u hu
      exact ih hu
    rw [heq.deriv_eq]
    have hpow : HasDerivAt (fun u : ℝ ↦ (u ^ m)⁻¹) (-(m : ℝ) * x ^ (m - 1) / (x ^ m) ^ 2) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ m) ((m : ℝ) * x ^ (m - 1)) x := hasDerivAt_pow m x
      have h2 := h1.inv (pow_ne_zero m hx)
      refine h2.congr_deriv ?_
      ring
    have hconst := hpow.const_mul ((-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ))
    have hfn : (fun u : ℝ ↦ (-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ) / u ^ m) =
        (fun u : ℝ ↦ (-1 : ℝ) ^ (m - 1) * ((Nat.factorial (m - 1) : ℕ) : ℝ) * (u ^ m)⁻¹) := by
      ext u; rw [div_eq_mul_inv]
    rw [hfn, hconst.deriv]
    have hm1 : m = (m - 1) + 1 := by omega
    have hfac : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
      have hm1R : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast hm1
      conv_lhs => rw [hm1, Nat.factorial_succ]
      push_cast
      rw [hm1R]
    simp only [Nat.add_sub_cancel]
    rw [hfac]
    have hpow_simp : x ^ (m - 1) / (x ^ m) ^ 2 = 1 / x ^ (m + 1) := by
      have h1 : x ^ (m + 1) * x ^ (m - 1) = (x ^ m) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      field_simp [pow_ne_zero m hx, pow_ne_zero (m + 1) hx]
      linarith
    have hsign : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1) * (-1) := by
      conv_lhs => rw [hm1, pow_succ]
    rw [hsign]
    have hx_ne : x ^ m ≠ 0 := pow_ne_zero m hx
    have hx1_ne : x ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hx
    calc (-1 : ℝ) ^ (m - 1) * (Nat.factorial (m - 1) : ℝ) * (-(m : ℝ) * x ^ (m - 1) / (x ^ m) ^ 2)
        = (-1 : ℝ) ^ (m - 1) * (-1) * ((m : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
            (x ^ (m - 1) / (x ^ m) ^ 2) := by ring
      _ = (-1 : ℝ) ^ (m - 1) * (-1) * ((m : ℝ) * (Nat.factorial (m - 1) : ℝ)) *
            (1 / x ^ (m + 1)) := by rw [hpow_simp]
      _ = _ := by ring

private lemma exists_interval_cover (K : ℕ) (hK : 2 ≤ K) {A t_abs : ℝ} (hA : 1 ≤ A)
    (ht_lo : A ^ ((1 : ℝ) / 2) ≤ t_abs) (ht_hi : t_abs ≤ A ^ K) :
    ∃ k ∈ Finset.Icc 2 (K + 1),
      A ^ ((k : ℝ) - 3 / 2) ≤ t_abs ∧ t_abs ≤ A ^ ((k : ℝ) - 1 / 2) := by
  induction K, hK using Nat.le_induction with
  | base =>
    by_cases h1 : t_abs ≤ A ^ ((3 : ℝ) / 2)
    · refine ⟨2, by simp, ?_, ?_⟩
      · rw [show ((2 : ℕ) : ℝ) - 3 / 2 = 1 / 2 by norm_num]; exact ht_lo
      · rw [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num]; exact h1
    · push Not at h1
      refine ⟨3, by simp, ?_, ?_⟩
      · rw [show ((3 : ℕ) : ℝ) - 3 / 2 = 3 / 2 by norm_num]; exact le_of_lt h1
      · have hle : A ^ (2 : ℕ) ≤ A ^ ((3 : ℝ) - 1 / 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
        exact le_trans ht_hi hle
  | succ m hm ih =>
    by_cases hle : t_abs ≤ A ^ m
    · obtain ⟨k, hk, h1, h2⟩ := ih hle
      exact ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ _)⟩, h1, h2⟩
    · push Not at hle
      by_cases hmid : t_abs ≤ A ^ ((m : ℝ) + 1 / 2)
      · refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
        · have h1 : A ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) ≤ A ^ m := by
            rw [← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le hA
            push_cast; linarith
          exact le_trans h1 (le_of_lt hle)
        · have heq : ((m + 1 : ℕ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
          rw [heq]; exact hmid
      · push Not at hmid
        refine ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
        · have heq : ((m + 2 : ℕ) : ℝ) - 3 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
          rw [heq]; exact le_of_lt hmid
        · have h1 : A ^ (m + 1) ≤ A ^ (((m + 2 : ℕ) : ℝ) - 1 / 2) := by
            rw [← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le hA
            push_cast; linarith
          exact le_trans ht_hi h1

private lemma zeta_poly_power_saving_for_k (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A M N : ℕ) (t : ℝ),
      4 ≤ A → A ≤ M → M ≤ N → N ≤ 2 * A →
      (A : ℝ) ^ ((k : ℝ) - 3 / 2) ≤ |t| → |t| ≤ (A : ℝ) ^ ((k : ℝ) - 1 / 2) →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤
        B * (A : ℝ) ^ (-((1 : ℝ) / (4 * (2 : ℝ) ^ (k - 1)))) := by
  obtain ⟨Ck, hCk_pos, hCk_bd⟩ := vdc_kth_deriv k hk
  set Q : ℝ := (2 : ℝ) ^ (k - 1) with hQ_def
  have hQ_ge2 : 2 ≤ Q := by
    rw [hQ_def]
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hQ_pos : 0 < Q := by linarith
  have h2Q_eq : (2 : ℝ) ^ k - 2 = 2 * Q - 2 := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ]
    rw [hQ_def]; ring
  have h2Q2_pos : 0 < 2 * Q - 2 := by linarith
  set γ : ℝ := (Nat.factorial (k - 1) : ℝ) / (2 * Real.pi * (2 : ℝ) ^ k) with hγ_def
  have hγ_pos : 0 < γ := by
    have hfac : 0 < (Nat.factorial (k - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  set B : ℝ := 2 * Ck * (2 : ℝ) ^ k *
    (γ ^ ((1 : ℝ) / (2 * Q - 2)) + γ ^ (-((1 : ℝ) / (2 * Q - 2)))) with hB_def
  refine ⟨B, by positivity, ?_⟩
  intro A M N t hA hAM hMN hN2A ht_lo ht_hi
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
  have ht_pos : 0 < |t| := lt_of_lt_of_le (Real.rpow_pos_of_pos hA_pos _) ht_lo
  -- Bound partial sums `∑_{n ∈ Ioc M r} nit t n` for all `M ≤ r ≤ N`
  have hpartial : ∀ r : ℕ, M ≤ r → r ≤ N →
      ‖∑ n ∈ Finset.Ioc M r, nit t n‖ ≤
        (B / 2) * (A : ℝ) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
    intro r hMr hrN
    let f : ℝ → ℝ := fun u ↦ (-t / (2 * Real.pi)) * Real.log u
    have hcongr : ∑ n ∈ Finset.Ioc M r, nit t n = ∑ n ∈ Finset.Ioc M r, exp2piI (f (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ ↦ nit_eq_exp2piI t n
    rw [hcongr]
    set lam : ℝ := γ * (|t| / (A : ℝ) ^ k) with hlam_def
    have hlam_pos : 0 < lam := by positivity
    have hR_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    have hdiff : ∀ x ∈ Set.Icc (M : ℝ) (r : ℝ), ContDiffAt ℝ k f x := by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hA_pos (le_trans (by exact_mod_cast hAM) hx.1))
      exact contDiffAt_const.mul (Real.contDiffAt_log.mpr hx0)
    have hbd : ∀ x ∈ Set.Icc (M : ℝ) (r : ℝ),
        lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ (2 : ℝ) ^ k * lam := by
      intro x hx
      have hx_lo : (A : ℝ) ≤ x := le_trans (by exact_mod_cast hAM) hx.1
      have hx_hi : x ≤ 2 * (A : ℝ) :=
        le_trans hx.2 (le_trans (Nat.cast_le.mpr hrN) (by exact_mod_cast hN2A))
      have hx_pos : 0 < x := lt_of_lt_of_le hA_pos hx_lo
      have hdk : iteratedDeriv k f x =
          (-t / (2 * Real.pi)) *
            ((-1 : ℝ) ^ (k - 1) * ((Nat.factorial (k - 1) : ℕ) : ℝ) / x ^ k) := by
        show iteratedDeriv k (fun u ↦ (-t / (2 * Real.pi)) * Real.log u) x = _
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_log k (by omega) (ne_of_gt hx_pos)]
      rw [hdk, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _) : (0 : ℝ) < (Nat.factorial (k - 1) : ℝ)),
        abs_of_pos (pow_pos hx_pos k)]
      have hsimp : |t| / (2 * Real.pi) * ((Nat.factorial (k - 1) : ℝ) / x ^ k) =
          (Nat.factorial (k - 1) : ℝ) * |t| / (2 * Real.pi * x ^ k) := by ring
      rw [hsimp]
      have hpow_lo : (A : ℝ) ^ k ≤ x ^ k := pow_le_pow_left₀ (le_of_lt hA_pos) hx_lo k
      have hpow_hi : x ^ k ≤ (2 : ℝ) ^ k * (A : ℝ) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (le_of_lt hx_pos) hx_hi k
      constructor
      · rw [hlam_def, hγ_def]
        have hden : 2 * Real.pi * x ^ k ≤ 2 * Real.pi * ((2 : ℝ) ^ k * (A : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hpow_hi (by positivity)
        have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (Nat.factorial (k - 1) : ℝ) * |t|)
          (by positivity) hden
        refine le_trans ?_ h1
        apply le_of_eq
        field_simp [Real.pi_ne_zero, ne_of_gt hA_pos]
      · rw [hlam_def, hγ_def]
        have hden : 2 * Real.pi * (A : ℝ) ^ k ≤ 2 * Real.pi * x ^ k :=
          mul_le_mul_of_nonneg_left hpow_lo (by positivity)
        have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (Nat.factorial (k - 1) : ℝ) * |t|)
          (by positivity) hden
        refine le_trans h1 ?_
        apply le_of_eq
        field_simp [Real.pi_ne_zero, ne_of_gt hA_pos]
    have hvdc := hCk_bd M r f lam ((2 : ℝ) ^ k) hMr hlam_pos hR_ge1 hdiff hbd
    rw [h2Q_eq] at hvdc
    have hlen_le : ((r - M : ℕ) : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast (by omega : r - M ≤ A)
    have hratio_lo : (A : ℝ) ^ (-(3 : ℝ) / 2) ≤ |t| / (A : ℝ) ^ k := by
      rw [le_div_iff₀ (pow_pos hA_pos k), ← Real.rpow_natCast (A : ℝ) k, ← Real.rpow_add hA_pos]
      have : -(3 : ℝ) / 2 + (k : ℝ) = (k : ℝ) - 3 / 2 := by ring
      rw [this]; exact ht_lo
    have hratio_hi : |t| / (A : ℝ) ^ k ≤ (A : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [div_le_iff₀ (pow_pos hA_pos k), ← Real.rpow_natCast (A : ℝ) k, ← Real.rpow_add hA_pos]
      have : -(1 : ℝ) / 2 + (k : ℝ) = (k : ℝ) - 1 / 2 := by ring
      rw [this]; exact ht_hi
    -- Bound term 1: `(r - M) * lam^(1/(2Q-2)) ≤ A * γ^(1/(2Q-2)) * A^(-1/(4Q))`
    have hterm1 : ((r - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / (2 * Q - 2)) ≤
        (A : ℝ) * γ ^ ((1 : ℝ) / (2 * Q - 2)) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
      have hlam_hi : lam ^ ((1 : ℝ) / (2 * Q - 2)) ≤
          γ ^ ((1 : ℝ) / (2 * Q - 2)) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
        rw [hlam_def, Real.mul_rpow (le_of_lt hγ_pos) (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (|t| / (A : ℝ) ^ k) ^ ((1 : ℝ) / (2 * Q - 2))
            ≤ ((A : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / (2 * Q - 2)) :=
              Real.rpow_le_rpow (by positivity) hratio_hi (by positivity)
          _ = (A : ℝ) ^ ((-(1 : ℝ) / 2) * ((1 : ℝ) / (2 * Q - 2))) :=
              (Real.rpow_mul (le_of_lt hA_pos) _ _).symm
          _ ≤ (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
              apply Real.rpow_le_rpow_of_exponent_le hA1
              have h1 : (-(1 : ℝ) / 2) * ((1 : ℝ) / (2 * Q - 2)) = -((1 : ℝ) / (4 * Q - 4)) := by
                field_simp [ne_of_gt h2Q2_pos]; ring
              rw [h1, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      calc ((r - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / (2 * Q - 2))
          ≤ (A : ℝ) * (γ ^ ((1 : ℝ) / (2 * Q - 2)) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q)))) :=
            mul_le_mul hlen_le hlam_hi (by positivity) (le_of_lt hA_pos)
        _ = (A : ℝ) * γ ^ ((1 : ℝ) / (2 * Q - 2)) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by ring
    -- Bound term 2: `(r - M)^(1 - 2/Q) * lam^(-1/(2Q-2)) ≤ A * γ^(-1/(2Q-2)) * A^(-1/(4Q))`
    have hterm2 : ((r - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / Q) * lam ^ (-((1 : ℝ) / (2 * Q - 2))) ≤
        (A : ℝ) * γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
      have hexp_nonneg : 0 ≤ 1 - (2 : ℝ) / Q := by
        rw [sub_nonneg, div_le_one hQ_pos]; exact hQ_ge2
      have hlen_pow : ((r - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / Q) ≤ (A : ℝ) ^ (1 - (2 : ℝ) / Q) :=
        Real.rpow_le_rpow (by positivity) hlen_le hexp_nonneg
      have hlam_lo : lam ^ (-((1 : ℝ) / (2 * Q - 2))) ≤
          γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ ((3 : ℝ) / (4 * Q - 4)) := by
        rw [hlam_def, Real.mul_rpow (le_of_lt hγ_pos) (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (|t| / (A : ℝ) ^ k) ^ (-((1 : ℝ) / (2 * Q - 2)))
            ≤ ((A : ℝ) ^ (-(3 : ℝ) / 2)) ^ (-((1 : ℝ) / (2 * Q - 2))) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hA_pos _) hratio_lo
                (neg_nonpos.mpr (by positivity))
          _ = (A : ℝ) ^ ((-(3 : ℝ) / 2) * (-((1 : ℝ) / (2 * Q - 2)))) :=
              (Real.rpow_mul (le_of_lt hA_pos) _ _).symm
          _ = (A : ℝ) ^ ((3 : ℝ) / (4 * Q - 4)) := by
              congr 1; field_simp [ne_of_gt h2Q2_pos]; ring
      have hexp_comb : 1 - (2 : ℝ) / Q + (3 : ℝ) / (4 * Q - 4) ≤ 1 - (1 : ℝ) / (4 * Q) := by
        have h4Q4 : 0 < 4 * Q - 4 := by linarith
        have hQ1 : 0 < Q - 1 := by linarith
        have hdiff_eq : (1 - (1 : ℝ) / (4 * Q)) - (1 - (2 : ℝ) / Q + (3 : ℝ) / (4 * Q - 4)) =
            (4 * Q - 7) / (4 * Q * (Q - 1)) := by
          field_simp [ne_of_gt hQ_pos, ne_of_gt h4Q4, ne_of_gt hQ1]; ring
        have hpos_diff : 0 ≤ (4 * Q - 7) / (4 * Q * (Q - 1)) :=
          div_nonneg (by linarith) (by nlinarith)
        linarith
      calc ((r - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / Q) * lam ^ (-((1 : ℝ) / (2 * Q - 2)))
          ≤ (A : ℝ) ^ (1 - (2 : ℝ) / Q) *
              (γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ ((3 : ℝ) / (4 * Q - 4))) :=
            mul_le_mul hlen_pow hlam_lo (by positivity) (by positivity)
        _ = γ ^ (-((1 : ℝ) / (2 * Q - 2))) *
              ((A : ℝ) ^ (1 - (2 : ℝ) / Q) * (A : ℝ) ^ ((3 : ℝ) / (4 * Q - 4))) := by ring
        _ = γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ (1 - (2 : ℝ) / Q + (3 : ℝ) / (4 * Q - 4)) := by
            rw [← Real.rpow_add hA_pos]
        _ ≤ γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ (1 - (1 : ℝ) / (4 * Q)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA1 hexp_comb) (by positivity)
        _ = (A : ℝ) * γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
            rw [show (1 : ℝ) - (1 : ℝ) / (4 * Q) = 1 + (-((1 : ℝ) / (4 * Q))) by ring,
              Real.rpow_add hA_pos, Real.rpow_one]; ring
    calc ‖∑ n ∈ Finset.Ioc M r, exp2piI (f (n : ℝ))‖
        ≤ Ck * (2 : ℝ) ^ k * (((r - M : ℕ) : ℝ) * lam ^ ((1 : ℝ) / (2 * Q - 2)) +
            ((r - M : ℕ) : ℝ) ^ (1 - (2 : ℝ) / Q) * lam ^ (-((1 : ℝ) / (2 * Q - 2)))) := hvdc
      _ ≤ Ck * (2 : ℝ) ^ k *
            ((A : ℝ) * γ ^ ((1 : ℝ) / (2 * Q - 2)) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) +
             (A : ℝ) * γ ^ (-((1 : ℝ) / (2 * Q - 2))) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q)))) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ = (B / 2) * (A : ℝ) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))) := by
          rw [hB_def]; ring
  -- Apply Abel summation with `w n = 1 / n` (antitone, `0 ≤ 1/n ≤ 1/A`)
  have hcast : ∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n =
      ∑ n ∈ Finset.Ioc M N, (((1 / (n : ℝ) : ℝ) : ℂ)) * nit t n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  rw [hcast]
  have habel := abel_summation_Ioc hMN (fun n ↦ 1 / (n : ℝ)) (nit t)
    (W := 1 / (A : ℝ)) (B := (B / 2) * (A : ℝ) * (A : ℝ) ^ (-((1 : ℝ) / (4 * Q))))
    (by positivity) (by positivity)
    (by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn_ge : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : A ≤ n)
      exact ⟨by positivity, one_div_le_one_div_of_le hA_pos hn_ge⟩)
    (Or.inr fun m n hm hmn _ ↦
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmn))
    hpartial
  refine le_trans habel ?_
  apply le_of_eq
  field_simp [ne_of_gt hA_pos]

/-- Power saving for `∑_{n ∈ Ioc M N} (1 / n) * n^{-it}` in the polynomial range
`A^(1/2) ≤ |t| ≤ A^K` (`K ≥ 2`). -/
theorem zeta_poly_power_saving (K : ℕ) (hK : 2 ≤ K) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ (A M N : ℕ) (t : ℝ),
      4 ≤ A → A ≤ M → M ≤ N → N ≤ 2 * A →
      (A : ℝ) ^ ((1 : ℝ) / 2) ≤ |t| → |t| ≤ (A : ℝ) ^ K →
      ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤ C * (A : ℝ) ^ (-δ) := by
  open scoped Classical in
  have hex : ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧
      (2 ≤ k → ∀ (A M N : ℕ) (t : ℝ),
        4 ≤ A → A ≤ M → M ≤ N → N ≤ 2 * A →
        (A : ℝ) ^ ((k : ℝ) - 3 / 2) ≤ |t| → |t| ≤ (A : ℝ) ^ ((k : ℝ) - 1 / 2) →
        ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤
          B * (A : ℝ) ^ (-((1 : ℝ) / (4 * (2 : ℝ) ^ (k - 1))))) := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨B, hB_pos, hB_bd⟩ := zeta_poly_power_saving_for_k k hk
      exact ⟨B, hB_pos, fun _ ↦ hB_bd⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hk⟩
  choose B hB_pos hB_bd using hex
  set δ : ℝ := 1 / (4 * (2 : ℝ) ^ K) with hδ_def
  set C : ℝ := ∑ k ∈ Finset.Icc 2 (K + 1), B k with hC_def
  have hC_pos : 0 < C := by
    have h2mem : 2 ∈ Finset.Icc 2 (K + 1) := Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩
    calc 0 < B 2 := hB_pos 2
      _ ≤ ∑ k ∈ Finset.Icc 2 (K + 1), B k :=
          Finset.single_le_sum (fun k _ ↦ le_of_lt (hB_pos k)) h2mem
  refine ⟨δ, C, by positivity, hC_pos, ?_⟩
  intro A M N t hA hAM hMN hN2A ht_lo ht_hi
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
  obtain ⟨k, hk_mem, hkt_lo, hkt_hi⟩ := exists_interval_cover K hK hA1 ht_lo ht_hi
  have hk_bounds := Finset.mem_Icc.mp hk_mem
  have h1 := hB_bd k hk_bounds.1 A M N t hA hAM hMN hN2A hkt_lo hkt_hi
  have hBk_le_C : B k ≤ C :=
    Finset.single_le_sum (fun j _ ↦ le_of_lt (hB_pos j)) hk_mem
  have hpow_le : (A : ℝ) ^ (-((1 : ℝ) / (4 * (2 : ℝ) ^ (k - 1)))) ≤ (A : ℝ) ^ (-δ) := by
    apply Real.rpow_le_rpow_of_exponent_le hA1
    rw [hδ_def, neg_le_neg_iff]
    have h2pow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : k - 1 ≤ K)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc ‖∑ n ∈ Finset.Ioc M N, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖
      ≤ B k * (A : ℝ) ^ (-((1 : ℝ) / (4 * (2 : ℝ) ^ (k - 1)))) := h1
    _ ≤ C * (A : ℝ) ^ (-δ) :=
        mul_le_mul hBk_le_C hpow_le (by positivity) (le_of_lt hC_pos)

end Erdos1201.Ws54
