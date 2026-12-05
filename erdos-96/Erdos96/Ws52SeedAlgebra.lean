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

public import Erdos96.Defs

/-!
# Seed-Point Algebra and Edge Rotation for Erdős Problem 96

Algebraic identities, asymptotic limits, and edge-rotation bounds for the two-sided
parabolic seed construction used in the disproof of Erdős Problem 96.
-/

@[expose] public section

namespace Erdos96

/-- Quadratic-plus-linear vertical perturbation for the lower seed class. -/
noncomputable def seedC (x t : ℝ) : ℝ := x ^ 2 + t / 2

/-- Negative-quadratic-plus-linear vertical perturbation for the upper seed class. -/
noncomputable def seedD (x t : ℝ) : ℝ := -(x ^ 2) + t / 2

/-- Lower seed point parameterized by scale `ε` and coordinates `(x, t)`. -/
noncomputable def seedA (ε x t : ℝ) : ℂ := ⟨ε * x, -1 / 2 + ε ^ 2 * seedC x t⟩

/-- Upper seed point parameterized by scale `ε` and coordinates `(y, u)`. -/
noncomputable def seedB (ε y u : ℝ) : ℂ := ⟨-ε * y, 1 / 2 + ε ^ 2 * seedD y u⟩

/-- Squared Euclidean norm of a lower seed point `seedA ε x t`. -/
theorem seedA_normSq (ε x t : ℝ) :
    ‖seedA ε x t‖ ^ 2 = 1 / 4 - (1 / 2) * ε ^ 2 * t + ε ^ 4 * (seedC x t) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [seedA, seedC]
  ring

/-- Squared Euclidean norm of an upper seed point `seedB ε y u`. -/
theorem seedB_normSq (ε y u : ℝ) :
    ‖seedB ε y u‖ ^ 2 = 1 / 4 + (1 / 2) * ε ^ 2 * u + ε ^ 4 * (seedD y u) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [seedB, seedD]
  ring

/-- Support inner product between two lower seed points. -/
theorem seedA_support_seedA (ε x t y u : ℝ) :
    (seedA ε x t * star (seedA ε y u - seedA ε x t)).re =
      ε ^ 2 * (-((y - x) ^ 2) / 2 - (u - t) / 4) +
        ε ^ 4 * seedC x t * (seedC y u - seedC x t) := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, seedA, seedC]
  ring

/-- Support inner product between two upper seed points. -/
theorem seedB_support_seedB (ε x t y u : ℝ) :
    (seedB ε x t * star (seedB ε y u - seedB ε x t)).re =
      ε ^ 2 * (-((y - x) ^ 2) / 2 + (u - t) / 4) +
        ε ^ 4 * seedD x t * (seedD y u - seedD x t) := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, seedB, seedD]
  ring

/-- Continuity of the lower seed map `ε ↦ seedA ε x t`. -/
theorem continuous_seedA (x t : ℝ) : Continuous (fun ε => seedA ε x t) := by
  have hEq :
      (fun ε : ℝ => seedA ε x t) =
        fun ε : ℝ => ((ε * x : ℝ) : ℂ) + ((-1 / 2 + ε ^ 2 * seedC x t : ℝ) : ℂ) * Complex.I := by
    funext ε
    apply Complex.ext
    · simp only [seedA, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · simp only [seedA, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
  rw [hEq]
  fun_prop

/-- Continuity of the upper seed map `ε ↦ seedB ε y u`. -/
theorem continuous_seedB (y u : ℝ) : Continuous (fun ε => seedB ε y u) := by
  have hEq :
      (fun ε : ℝ => seedB ε y u) =
        fun ε : ℝ => ((-ε * y : ℝ) : ℂ) + ((1 / 2 + ε ^ 2 * seedD y u : ℝ) : ℂ) * Complex.I := by
    funext ε
    apply Complex.ext
    · simp only [seedB, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · simp only [seedB, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
  rw [hEq]
  fun_prop

/-- As `ε → 0`, the support inner product from a lower seed to an upper seed tends to `-1 / 2`. -/
theorem seedA_support_seedB_tendsto (x t y u : ℝ) :
    Filter.Tendsto (fun ε => (seedA ε x t * star (seedB ε y u - seedA ε x t)).re)
      (nhds 0) (nhds (-1 / 2)) := by
  have hcont :
      Continuous (fun ε => (seedA ε x t * star (seedB ε y u - seedA ε x t)).re) := by
    have hA := continuous_seedA x t
    have hB := continuous_seedB y u
    fun_prop
  have hval : (seedA 0 x t * star (seedB 0 y u - seedA 0 x t)).re = -1 / 2 := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, seedA, seedB]
    ring
  rw [← hval]
  exact hcont.tendsto 0

/-- As `ε → 0`, the support inner product from an upper seed to a lower seed tends to `-1 / 2`. -/
theorem seedB_support_seedA_tendsto (x t y u : ℝ) :
    Filter.Tendsto (fun ε => (seedB ε y u * star (seedA ε x t - seedB ε y u)).re)
      (nhds 0) (nhds (-1 / 2)) := by
  have hcont :
      Continuous (fun ε => (seedB ε y u * star (seedA ε x t - seedB ε y u)).re) := by
    have hA := continuous_seedA x t
    have hB := continuous_seedB y u
    fun_prop
  have hval : (seedB 0 y u * star (seedA 0 x t - seedB 0 y u)).re = -1 / 2 := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, seedA, seedB]
    ring
  rw [← hval]
  exact hcont.tendsto 0

/-- As `ε → 0`, the norm of `seedA ε x t` tends to `1 / 2`. -/
theorem seedA_norm_tendsto (x t : ℝ) :
    Filter.Tendsto (fun ε => ‖seedA ε x t‖) (nhds 0) (nhds (1 / 2)) := by
  have hcont : Continuous (fun ε => ‖seedA ε x t‖) := (continuous_seedA x t).norm
  have hval : ‖seedA 0 x t‖ = 1 / 2 := by
    have hsq : ‖seedA 0 x t‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [seedA_normSq]
      ring
    nlinarith [norm_nonneg (seedA 0 x t)]
  rw [← hval]
  exact hcont.tendsto 0

/-- As `ε → 0`, the norm of `seedB ε y u` tends to `1 / 2`. -/
theorem seedB_norm_tendsto (y u : ℝ) :
    Filter.Tendsto (fun ε => ‖seedB ε y u‖) (nhds 0) (nhds (1 / 2)) := by
  have hcont : Continuous (fun ε => ‖seedB ε y u‖) := (continuous_seedB y u).norm
  have hval : ‖seedB 0 y u‖ = 1 / 2 := by
    have hsq : ‖seedB 0 y u‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [seedB_normSq]
      ring
    nlinarith [norm_nonneg (seedB 0 y u)]
  rw [← hval]
  exact hcont.tendsto 0

/-- Exact squared distance between `seedB ε y u` and `seedA ε x t` along an incidence edge
`u - t = (y - x)^2`. -/
theorem seed_edge_distSq (ε x t y u : ℝ) (h : u - t = (y - x) ^ 2) :
    ‖seedB ε y u - seedA ε x t‖ ^ 2 = 1 + ε ^ 4 * (seedD y u - seedC x t) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, seedA, seedB, seedC, seedD]
  have hu : u = t + (y - x) ^ 2 := by linarith
  rw [hu]
  ring

/-- Polarization identity for the squared norm of a complex difference. -/
theorem complex_norm_sub_sq (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The Euclidean norm of a complex number is bounded by the sum of absolute values of its
real and imaginary parts. -/
theorem complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : z.re * z.re = |z.re| ^ 2 := by rw [sq_abs]; ring
    have h2 : z.im * z.im = |z.im| ^ 2 := by rw [sq_abs]; ring
    nlinarith only [h1, h2, abs_nonneg z.re, abs_nonneg z.im]
  nlinarith only [hsq, norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

/-- For any incidence edge with `0 < y - x` and `u - t = (y - x)^2`, there is a unit complex
rotation `w` within `O(ε^3)` of `1` that restores exact unit distance between `seedA ε x t`
and `seedB ε y u * w` while keeping `(star (seedA ε x t) * seedB ε y u * w).im < 0`. -/
theorem exists_edge_rotation (x t y u : ℝ) (hxy : 0 < y - x) (h : u - t = (y - x) ^ 2) :
    ∃ ε₀ > 0, ∃ K > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∃ w : ℂ,
        ‖w‖ = 1 ∧
        ‖seedA ε x t - seedB ε y u * w‖ = 1 ∧
        (star (seedA ε x t) * seedB ε y u * w).im < 0 ∧
        ‖w - 1‖ ≤ K * ε ^ 3 := by
  let C : ℝ := seedC x t
  let D : ℝ := seedD y u
  let M : ℝ := D - C
  let Z : ℝ → ℂ := fun ε => star (seedA ε x t) * seedB ε y u
  let ξ : ℝ → ℝ := fun ε => (Z ε).re
  let τ : ℝ → ℝ := fun ε => (x - y) / 2 + ε ^ 2 * (x * D + y * C)
  let F : ℝ → ℝ := fun ε => (τ ε) ^ 2 - ε ^ 2 * M ^ 2 * ξ ε - (1 / 4) * ε ^ 6 * M ^ 4
  have hZim : ∀ ε, (Z ε).im = ε * τ ε := by
    intro ε
    simp only [Z, τ, C, D, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      seedA, seedB]
    ring
  have hZcont : Continuous Z := by
    have hA := continuous_seedA x t
    have hB := continuous_seedB y u
    fun_prop
  have hξcont : Continuous ξ := Complex.continuous_re.comp hZcont
  have hτcont : Continuous τ := by fun_prop
  have hFcont : Continuous F := by fun_prop
  have hZ0 : Z 0 = (-1 / 4 : ℂ) := by
    apply Complex.ext
    · simp only [Z, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        seedA, seedB, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re]
      ring
    · simp only [Z, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        seedA, seedB, Complex.div_ofNat_im, Complex.neg_im, Complex.one_im]
      ring
  have hξ0 : ξ 0 = -1 / 4 := by
    simp only [ξ, hZ0, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re]
  have hτ0 : τ 0 = (x - y) / 2 := by
    simp only [τ]
    ring
  have hF0 : F 0 = ((x - y) / 2) ^ 2 := by
    simp only [F, hτ0]
    ring
  have hZnorm0 : ‖Z 0‖ = 1 / 4 := by
    rw [hZ0]
    norm_num
  have hF_ev : ∀ᶠ ε in nhds (0 : ℝ), 0 < F ε := by
    have hpos : (0 : ℝ) < F 0 := by
      rw [hF0]
      have hne : (x - y) / 2 ≠ 0 := by linarith only [hxy]
      positivity
    exact (hFcont.tendsto 0).eventually (lt_mem_nhds hpos)
  have hτ_ev : ∀ᶠ ε in nhds (0 : ℝ), τ ε < -(y - x) / 4 := by
    have hlt : τ 0 < -(y - x) / 4 := by
      rw [hτ0]
      linarith only [hxy]
    exact (hτcont.tendsto 0).eventually (gt_mem_nhds hlt)
  have hξ_ev : ∀ᶠ ε in nhds (0 : ℝ), |ξ ε| < 1 := by
    have hlt : |ξ 0| < 1 := by
      rw [hξ0]
      norm_num
    exact (hξcont.abs.tendsto 0).eventually (gt_mem_nhds hlt)
  have hZnorm_ev : ∀ᶠ ε in nhds (0 : ℝ), (1 / 8 : ℝ) < ‖Z ε‖ := by
    have hgt : (1 / 8 : ℝ) < ‖Z 0‖ := by
      rw [hZnorm0]
      norm_num
    exact (hZcont.norm.tendsto 0).eventually (lt_mem_nhds hgt)
  have hε_ev : ∀ᶠ ε in nhds (0 : ℝ), |ε| < 1 := by
    have hcont : Continuous (fun ε : ℝ => |ε|) := continuous_abs
    have hlt : |(0 : ℝ)| < 1 := by norm_num
    exact (hcont.tendsto 0).eventually (gt_mem_nhds hlt)
  have hall :
      ∀ᶠ ε in nhds (0 : ℝ),
        0 < F ε ∧ τ ε < -(y - x) / 4 ∧ |ξ ε| < 1 ∧ (1 / 8 : ℝ) < ‖Z ε‖ ∧ |ε| < 1 :=
    hF_ev.and (hτ_ev.and (hξ_ev.and (hZnorm_ev.and hε_ev)))
  rcases Metric.eventually_nhds_iff.mp hall with ⟨ε₀, hε₀_pos, hε₀⟩
  set B : ℝ := (1 / 2) * M ^ 2 + (M ^ 2 + (1 / 4) * M ^ 4) / ((y - x) / 4)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  let K : ℝ := 8 * B + 1
  have hK_pos : 0 < K := by linarith only [hB_nonneg]
  refine ⟨ε₀, hε₀_pos, K, hK_pos, ?_⟩
  intro ε hε_pos hε_lt
  have hdist : dist ε 0 < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact hε_lt
  rcases hε₀ hdist with ⟨hF_pos, hτ_lt, hξ_abs, hZnorm_gt, hε_abs⟩
  have hε_lt_one : ε < 1 := by
    rwa [abs_of_pos hε_pos] at hε_abs
  have hZ_ne : Z ε ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hZnorm_gt
    linarith only [hZnorm_gt]
  let W : ℂ := ⟨ξ ε + (1 / 2) * ε ^ 4 * M ^ 2, -ε * Real.sqrt (F ε)⟩
  let w : ℂ := W / Z ε
  have hW_normSq : ‖W‖ ^ 2 = ‖Z ε‖ ^ 2 := by
    calc
      ‖W‖ ^ 2 = (ξ ε + (1 / 2) * ε ^ 4 * M ^ 2) ^ 2 + ε ^ 2 * Real.sqrt (F ε) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        dsimp [W]
        ring
      _ = (ξ ε + (1 / 2) * ε ^ 4 * M ^ 2) ^ 2 + ε ^ 2 * F ε := by
        rw [Real.sq_sqrt (le_of_lt hF_pos)]
      _ = (ξ ε) ^ 2 + (ε * τ ε) ^ 2 := by
        dsimp [F]
        ring
      _ = ‖Z ε‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hZim ε]
        dsimp [ξ]
        ring
  have hW_norm : ‖W‖ = ‖Z ε‖ := by
    nlinarith only [norm_nonneg W, norm_nonneg (Z ε), hW_normSq]
  have hw_norm : ‖w‖ = 1 := by
    rw [show w = W / Z ε from rfl, norm_div, hW_norm, div_self (norm_ne_zero_iff.mpr hZ_ne)]
  have hZw : star (seedA ε x t) * seedB ε y u * w = W := by
    change Z ε * (W / Z ε) = W
    exact mul_div_cancel₀ W hZ_ne
  have hdist_sq : ‖seedA ε x t - seedB ε y u * w‖ ^ 2 = 1 := by
    have h1 := complex_norm_sub_sq (seedA ε x t) (seedB ε y u * w)
    have h2 := complex_norm_sub_sq (seedB ε y u) (seedA ε x t)
    have hBw : ‖seedB ε y u * w‖ = ‖seedB ε y u‖ := by
      rw [norm_mul, hw_norm, mul_one]
    have hre_symm : (star (seedB ε y u) * seedA ε x t).re = ξ ε := by
      dsimp [ξ, Z]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hre_W : (star (seedA ε x t) * (seedB ε y u * w)).re = ξ ε + (1 / 2) * ε ^ 4 * M ^ 2 := by
      rw [← mul_assoc, hZw]
    have hedge : ‖seedB ε y u - seedA ε x t‖ ^ 2 = 1 + ε ^ 4 * M ^ 2 :=
      seed_edge_distSq ε x t y u h
    rw [hBw, hre_W] at h1
    rw [hre_symm, hedge] at h2
    linarith only [h1, h2]
  have hdist_one : ‖seedA ε x t - seedB ε y u * w‖ = 1 := by
    nlinarith only [norm_nonneg (seedA ε x t - seedB ε y u * w), hdist_sq]
  have him_neg : (star (seedA ε x t) * seedB ε y u * w).im < 0 := by
    rw [hZw]
    have hsqrt_pos : 0 < Real.sqrt (F ε) := Real.sqrt_pos.mpr hF_pos
    dsimp [W]
    nlinarith only [hε_pos, hsqrt_pos]
  have hw_bound : ‖w - 1‖ ≤ K * ε ^ 3 := by
    have hw_sub : w - 1 = (W - Z ε) / Z ε := by
      dsimp [w]
      field_simp [hZ_ne]
    have hre_diff : |(W - Z ε).re| ≤ (1 / 2) * M ^ 2 * ε ^ 3 := by
      have hre : (W - Z ε).re = (1 / 2) * ε ^ 4 * M ^ 2 := by
        simp only [Complex.sub_re, W, ξ]
        ring
      rw [hre, abs_of_nonneg (by positivity)]
      have hε4 : ε ^ 4 ≤ ε ^ 3 := by
        have hpow : ε ^ 3 * ε ≤ ε ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt hε_lt_one) (by positivity)
        linarith only [hpow]
      nlinarith only [hε4, sq_nonneg M]
    have hdenom_gt : (y - x) / 4 < Real.sqrt (F ε) - τ ε := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt (F ε) := Real.sqrt_nonneg _
      linarith only [hsqrt_nonneg, hτ_lt]
    have hdenom_pos : 0 < Real.sqrt (F ε) - τ ε := by linarith only [hxy, hdenom_gt]
    have him_diff :
        |(W - Z ε).im| ≤ ((M ^ 2 + (1 / 4) * M ^ 4) / ((y - x) / 4)) * ε ^ 3 := by
      have him : (W - Z ε).im = -ε * (Real.sqrt (F ε) + τ ε) := by
        simp only [Complex.sub_im, W, hZim ε]
        ring
      have hprod :
          (Real.sqrt (F ε) + τ ε) * (Real.sqrt (F ε) - τ ε) =
            -ε ^ 2 * M ^ 2 * ξ ε - (1 / 4) * ε ^ 6 * M ^ 4 := by
        calc
          (Real.sqrt (F ε) + τ ε) * (Real.sqrt (F ε) - τ ε) =
              Real.sqrt (F ε) ^ 2 - (τ ε) ^ 2 := by ring
          _ = F ε - (τ ε) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hF_pos)]
          _ = -ε ^ 2 * M ^ 2 * ξ ε - (1 / 4) * ε ^ 6 * M ^ 4 := by
            dsimp [F]
            ring
      have hquot :
          Real.sqrt (F ε) + τ ε =
            (-ε ^ 2 * M ^ 2 * ξ ε - (1 / 4) * ε ^ 6 * M ^ 4) / (Real.sqrt (F ε) - τ ε) :=
        (eq_div_iff (ne_of_gt hdenom_pos)).mpr hprod
      have hnum_le :
          |-ε ^ 2 * M ^ 2 * ξ ε - (1 / 4) * ε ^ 6 * M ^ 4| ≤
            (M ^ 2 + (1 / 4) * M ^ 4) * ε ^ 2 := by
        have htri :
            |-ε ^ 2 * M ^ 2 * ξ ε - (1 / 4) * ε ^ 6 * M ^ 4| ≤
              |-ε ^ 2 * M ^ 2 * ξ ε| + |(1 / 4) * ε ^ 6 * M ^ 4| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (-ε ^ 2 * M ^ 2 * ξ ε) (-((1 / 4) * ε ^ 6 * M ^ 4))
        have hterm1 : |-ε ^ 2 * M ^ 2 * ξ ε| ≤ M ^ 2 * ε ^ 2 := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (sq_nonneg M)]
          have h1 : ε ^ 2 * M ^ 2 * |ξ ε| ≤ ε ^ 2 * M ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt hξ_abs) (by positivity)
          linarith only [h1]
        have hterm2 : |(1 / 4) * ε ^ 6 * M ^ 4| ≤ (1 / 4) * M ^ 4 * ε ^ 2 := by
          rw [abs_of_nonneg (by positivity)]
          have hε2_le : ε ^ 2 ≤ 1 := by nlinarith only [hε_pos, hε_lt_one]
          have hε4_le : ε ^ 4 ≤ 1 := by nlinarith only [sq_nonneg ε, hε2_le]
          have hε6_le : ε ^ 6 ≤ ε ^ 2 := by nlinarith only [sq_nonneg ε, hε4_le]
          have hM4_nonneg : 0 ≤ M ^ 4 := by positivity
          nlinarith only [hε6_le, hM4_nonneg]
        linarith only [htri, hterm1, hterm2]
      have hsum_le :
          |Real.sqrt (F ε) + τ ε| ≤
            ((M ^ 2 + (1 / 4) * M ^ 4) / ((y - x) / 4)) * ε ^ 2 := by
        rw [hquot, abs_div, abs_of_pos hdenom_pos]
        have h1 :
            |-ε ^ 2 * M ^ 2 * ξ ε - (1 / 4) * ε ^ 6 * M ^ 4| / (Real.sqrt (F ε) - τ ε) ≤
              ((M ^ 2 + (1 / 4) * M ^ 4) * ε ^ 2) / (Real.sqrt (F ε) - τ ε) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hdenom_pos)
        have h2 :
            ((M ^ 2 + (1 / 4) * M ^ 4) * ε ^ 2) / (Real.sqrt (F ε) - τ ε) ≤
              ((M ^ 2 + (1 / 4) * M ^ 4) * ε ^ 2) / ((y - x) / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith only [hxy]) (le_of_lt hdenom_gt)
        have h3 :
            ((M ^ 2 + (1 / 4) * M ^ 4) * ε ^ 2) / ((y - x) / 4) =
              ((M ^ 2 + (1 / 4) * M ^ 4) / ((y - x) / 4)) * ε ^ 2 := by
          ring
        linarith only [h1, h2, h3]
      rw [him, abs_mul, abs_neg, abs_of_pos hε_pos]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hε_pos)
      linarith only [hmul]
    have hWZ_le : ‖W - Z ε‖ ≤ B * ε ^ 3 := by
      have hl1 := complex_norm_le_abs_re_add_abs_im (W - Z ε)
      have hBeq :
          (1 / 2) * M ^ 2 * ε ^ 3 + ((M ^ 2 + (1 / 4) * M ^ 4) / ((y - x) / 4)) * ε ^ 3 =
            B * ε ^ 3 := by
        dsimp [B]
        ring
      linarith only [hl1, hre_diff, him_diff, hBeq]
    rw [hw_sub, norm_div]
    have hdiv1 : ‖W - Z ε‖ / ‖Z ε‖ ≤ (B * ε ^ 3) / ‖Z ε‖ :=
      div_le_div_of_nonneg_right hWZ_le (norm_nonneg (Z ε))
    have hdiv2 : (B * ε ^ 3) / ‖Z ε‖ ≤ (B * ε ^ 3) / (1 / 8) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hZnorm_gt)
    have hK_eq : (B * ε ^ 3) / (1 / 8) = (K - 1) * ε ^ 3 := by
      dsimp [K]
      ring
    have hε3_pos : 0 < ε ^ 3 := by positivity
    linarith only [hdiv1, hdiv2, hK_eq, hε3_pos]
  exact ⟨w, hw_norm, hdist_one, him_neg, hw_bound⟩

end Erdos96
