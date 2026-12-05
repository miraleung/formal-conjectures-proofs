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
public import Erdos995.Defs

/-!
# $L^2$ Series and Pointwise Convergence on $[0, 1]$

General $L^2$ series, $L^1$ / pointwise convergence, and dyadic dilation null-set pullback lemmas
on `Set.Icc (0 : ℝ) 1`.
-/


@[expose] public section

namespace Ws50Series

open MeasureTheory

private lemma restrict_Icc_eq_Ioc :
    volume.restrict (Set.Icc (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

private lemma intervalIntegral_eq_restrict_Icc (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, restrict_Icc_eq_Ioc]

private lemma eLpNorm_two_eq_ofReal_sqrt {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {c : ℝ} (hc : 0 ≤ c) (hsq : ∫ x in (0 : ℝ)..1, (g x) ^ 2 = c) :
    eLpNorm g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) = ENNReal.ofReal (Real.sqrt c) := by
  have h_eq : eLpNorm g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    simp
  rw [h_eq]
  have h_enorm : ∀ x, ‖g x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((g x) ^ 2) := by
    intro x
    rw [Real.enorm_eq_ofReal_abs]
    norm_cast
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [h_enorm]
  have hint : Integrable (fun x => (g x) ^ 2) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa [sq] using hg.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun x => sq_nonneg _))]
  rw [← intervalIntegral_eq_restrict_Icc, hsq]
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hc (by norm_num)]

private lemma summable_two_pow_neg_add_two :
    Summable (fun k : ℕ => (2 : ℝ) ^ (-(k + 2 : ℤ))) := by
  have h : (fun k : ℕ => (2 : ℝ) ^ (-(k + 2 : ℤ))) = fun k => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [show (-(k + 2 : ℤ)) = -((k : ℤ) + 2) by ring, zpow_neg, zpow_add₀ (by norm_num),
      zpow_natCast]
    norm_num
    rw [← inv_pow, one_div]
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma tsum_two_pow_neg_add_two :
    ∑' k : ℕ, (2 : ℝ) ^ (-(k + 2 : ℤ)) = 1 / 2 := by
  have h : (fun k : ℕ => (2 : ℝ) ^ (-(k + 2 : ℤ))) = fun k => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [show (-(k + 2 : ℤ)) = -((k : ℤ) + 2) by ring, zpow_neg, zpow_add₀ (by norm_num),
      zpow_natCast]
    norm_num
    rw [← inv_pow, one_div]
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_sqrt_two_pow_neg_add_two :
    Summable (fun k : ℕ => Real.sqrt ((2 : ℝ) ^ (-(k + 2 : ℤ)))) := by
  have h_sqrt_pow : ∀ k : ℕ, Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
    intro k
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have h : (fun k : ℕ => Real.sqrt ((2 : ℝ) ^ (-(k + 2 : ℤ)))) =
      fun k => (1 / 2 : ℝ) * (1 / Real.sqrt 2) ^ k := by
    ext k
    rw [show (-(k + 2 : ℤ)) = -((k : ℤ) + 2) by ring, zpow_neg, zpow_add₀ (by norm_num),
      zpow_natCast, mul_inv, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_inv,
      h_sqrt_pow]
    norm_num
    ring
  rw [h]
  refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
  rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- For a sequence `F : ℕ → ℝ → ℝ` in `L^2([0, 1])` with `∫_{[0,1]} (F k)^2 = 2^{-(k+2)}`,
the `L^2` norms are summable in `ℝ≥0∞`. -/
theorem tsum_eLpNorm_two_ne_top {F : ℕ → ℝ → ℝ}
    (hMem : ∀ k, MemLp (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hSq : ∀ k, ∫ x in (0 : ℝ)..1, (F k x) ^ 2 = (2 : ℝ) ^ (-(k + 2 : ℤ))) :
    ∑' k, eLpNorm (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≠ ⊤ := by
  have h_eq : ∀ k, eLpNorm (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (-(k + 2 : ℤ)))) :=
    fun k => eLpNorm_two_eq_ofReal_sqrt (hMem k) (by positivity) (hSq k)
  simp_rw [h_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => Real.sqrt_nonneg _)
    summable_sqrt_two_pow_neg_add_two]
  exact ENNReal.ofReal_ne_top

private lemma eLpNorm_one_le_eLpNorm_two_Icc {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    eLpNorm g 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
      eLpNorm g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hg
  have huniv : (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by
    simp
  simpa [huniv] using h

/-- For a sequence `F : ℕ → ℝ → ℝ` in `L^2([0, 1])` with `∫_{[0,1]} (F k)^2 = 2^{-(k+2)}`,
the `L^1` norms `∫_{[0,1]} |F k|` are summable. -/
theorem summable_integral_abs {F : ℕ → ℝ → ℝ}
    (hMem : ∀ k, MemLp (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hSq : ∀ k, ∫ x in (0 : ℝ)..1, (F k x) ^ 2 = (2 : ℝ) ^ (-(k + 2 : ℤ))) :
    Summable (fun k => ∫ x in (0 : ℝ)..1, |F k x|) := by
  refine Summable.of_nonneg_of_le
    (fun k => intervalIntegral.integral_nonneg zero_le_one (fun x _ => abs_nonneg _))
    (fun k => ?_) summable_sqrt_two_pow_neg_add_two
  have hint_abs : Integrable (fun x => |F k x|) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ((hMem k).integrable (by norm_num)).abs
  have h1 : ENNReal.ofReal (∫ x in (0 : ℝ)..1, |F k x|) =
      eLpNorm (F k) 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [intervalIntegral_eq_restrict_Icc,
      ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ (fun x => abs_nonneg _)),
      eLpNorm_one_eq_lintegral_enorm (hMem k).aestronglyMeasurable]
    simp_rw [Real.enorm_eq_ofReal_abs]
  have h2 : eLpNorm (F k) 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (-(k + 2 : ℤ)))) := by
    calc eLpNorm (F k) 1 (volume.restrict (Set.Icc (0 : ℝ) 1))
        ≤ eLpNorm (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
          eLpNorm_one_le_eLpNorm_two_Icc (hMem k).aestronglyMeasurable
      _ = ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (-(k + 2 : ℤ)))) :=
          eLpNorm_two_eq_ofReal_sqrt (hMem k) (by positivity) (hSq k)
  rw [← h1] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp h2

/-- The pointwise sum `fun x => ∑' k, F k x` belongs to `L^2([0, 1])`. -/
theorem memLp_tsum_two {F : ℕ → ℝ → ℝ}
    (hMem : ∀ k, MemLp (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hSq : ∀ k, ∫ x in (0 : ℝ)..1, (F k x) ^ 2 = (2 : ℝ) ^ (-(k + 2 : ℤ))) :
    MemLp (fun x => ∑' k, F k x) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let g : ℕ → Lp ℝ 2 μ := fun k => (hMem k).toLp (F k)
  have hg_ne_top : ∑' k, ‖g k‖ₑ ≠ ⊤ := by
    have h_enorm : ∀ k, ‖g k‖ₑ = eLpNorm (F k) 2 μ := by
      intro k
      rw [Lp.enorm_def]
      exact eLpNorm_congr_ae (hMem k).coeFn_toLp
    simp_rw [h_enorm]
    exact tsum_eLpNorm_two_ne_top hMem hSq
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  have h_coe : ⇑(∑' k, g k) =ᵐ[μ] fun x => ∑' k, ⇑(g k) x := Lp.coeFn_tsum hg_ne_top
  have h_ae_eq : ∀ᵐ x ∂μ, ∀ k, ⇑(g k) x = F k x :=
    ae_all_iff.mpr (fun k => (hMem k).coeFn_toLp)
  have h_tsum_eq : (fun x => ∑' k, ⇑(g k) x) =ᵐ[μ] fun x => ∑' k, F k x := by
    filter_upwards [h_ae_eq] with x hx
    simp_rw [hx]
  exact (Lp.memLp (∑' k, g k)).ae_eq (h_coe.trans h_tsum_eq)

/-- The integral of the pointwise sum `fun x => ∑' k, F k x` over `[0, 1]` is `0`. -/
theorem integral_tsum_eq_zero {F : ℕ → ℝ → ℝ}
    (hMem : ∀ k, MemLp (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hInt : ∀ k, ∫ x in (0 : ℝ)..1, F k x = 0)
    (hSq : ∀ k, ∫ x in (0 : ℝ)..1, (F k x) ^ 2 = (2 : ℝ) ^ (-(k + 2 : ℤ))) :
    ∫ x in (0 : ℝ)..1, (∑' k, F k x) = 0 := by
  rw [intervalIntegral_eq_restrict_Icc]
  have h_ne_top : ∑' k, ∫⁻ x, ‖F k x‖ₑ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≠ ⊤ := by
    have h_le : ∑' k, ∫⁻ x, ‖F k x‖ₑ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
        ∑' k, eLpNorm (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      gcongr with k
      rw [← eLpNorm_one_eq_lintegral_enorm (hMem k).aestronglyMeasurable]
      exact eLpNorm_one_le_eLpNorm_two_Icc (hMem k).aestronglyMeasurable
    exact ne_top_of_le_ne_top (tsum_eLpNorm_two_ne_top hMem hSq) h_le
  rw [integral_tsum (fun k => (hMem k).aestronglyMeasurable) h_ne_top]
  simp_rw [← intervalIntegral_eq_restrict_Icc, hInt, tsum_zero]

/-- Almost everywhere on `[0, 1]`, the series `∑' k, F k x` is summable and satisfies the uniform
lower bounds `-1 ≤ ∑' k, F k x` and `∀ k, -1 ≤ (∑' j, F j x) - F k x`. -/
theorem ae_summable_and_lower_bound {F : ℕ → ℝ → ℝ}
    (hMem : ∀ k : ℕ, MemLp (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hSq : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, (F k x) ^ 2 = (2 : ℝ) ^ (-(k + 2 : ℤ)))
    (hLower : ∀ (k : ℕ) x, -((2 : ℝ) ^ (-(k + 2 : ℤ)) / (4 * 100)) ≤ F k x) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Summable (fun k => F k x) ∧ -1 ≤ (∑' k, F k x) ∧ ∀ k, -1 ≤ (∑' j, F j x) - F k x := by
  have h_ae_norm : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), Summable (fun k => ‖F k x‖) :=
    summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) (tsum_eLpNorm_two_ne_top hMem hSq)
  let c : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(k + 2 : ℤ)) / (4 * 100)
  have hc_sum : Summable c := summable_two_pow_neg_add_two.div_const _
  have hc_tsum : ∑' k, c k ≤ 1 := by
    rw [tsum_div_const, tsum_two_pow_neg_add_two]
    norm_num
  filter_upwards [h_ae_norm] with x hx_norm
  have hx : Summable (fun k => F k x) := hx_norm.of_norm
  refine ⟨hx, ?_, ?_⟩
  · have h_nonneg : 0 ≤ ∑' k, (F k x + c k) :=
      tsum_nonneg (fun k => by dsimp [c]; linarith [hLower k x])
    rw [hx.tsum_add hc_sum] at h_nonneg
    linarith
  · intro k
    have h_sub : HasSum (fun j => if j = k then 0 else F j x) ((∑' j, F j x) - F k x) := by
      have h1 : HasSum (fun j => F j x) (∑' j, F j x) := hx.hasSum
      have h2 : HasSum (fun j => if j = k then F k x else 0) (F k x) := hasSum_ite_eq k (F k x)
      have h_eq : (fun j => if j = k then 0 else F j x) =
          fun j => F j x - (if j = k then F k x else 0) := by
        ext j
        split_ifs with hjk
        · subst hjk; ring
        · ring
      rw [h_eq]
      exact h1.sub h2
    have h_sum_sub : Summable (fun j => if j = k then 0 else F j x) := h_sub.summable
    have h_nonneg : 0 ≤ ∑' j, ((if j = k then 0 else F j x) + c j) := by
      refine tsum_nonneg (fun j => ?_)
      split_ifs
      · positivity
      · dsimp [c]; linarith [hLower j x]
    rw [h_sum_sub.tsum_add hc_sum, h_sub.tsum_eq] at h_nonneg
    linarith

/-- Bundled $L^2$ series and pointwise convergence theorem on `[0, 1]`. -/
theorem l2_series_convergence {F : ℕ → ℝ → ℝ}
    (hMem : ∀ k : ℕ, MemLp (F k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hInt : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, F k x = 0)
    (hSq : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, (F k x) ^ 2 = (2 : ℝ) ^ (-(k + 2 : ℤ)))
    (hLower : ∀ (k : ℕ) x, -((2 : ℝ) ^ (-(k + 2 : ℤ)) / (4 * 100)) ≤ F k x) :
    let f : ℝ → ℝ := fun x => ∑' k, F k x
    Summable (fun k => ∫ x in (0 : ℝ)..1, |F k x|) ∧
    MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    ∫ x in (0 : ℝ)..1, f x = 0 ∧
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Summable (fun k => F k x) ∧ -1 ≤ f x ∧ ∀ k, -1 ≤ f x - F k x :=
  ⟨summable_integral_abs hMem hSq, memLp_tsum_two hMem hSq,
    integral_tsum_eq_zero hMem hInt hSq, ae_summable_and_lower_bound hMem hSq hLower⟩

private lemma volume_preimage_two_pow_mul_sub (k : ℕ) (i : ℕ) {S : Set ℝ} (hS : volume S = 0) :
    volume ((fun x : ℝ => (2 : ℝ) ^ k * x - (i : ℝ)) ⁻¹' S) = 0 := by
  have h1 : volume ((fun x : ℝ => x - (i : ℝ)) ⁻¹' S) = 0 := by
    simpa [sub_eq_add_neg] using
      (measure_preimage_add_right volume (-(i : ℝ)) S).trans hS
  have h2 : (fun x : ℝ => (2 : ℝ) ^ k * x - (i : ℝ)) ⁻¹' S =
      (fun x : ℝ => (2 : ℝ) ^ k • x) ⁻¹' ((fun x : ℝ => x - (i : ℝ)) ⁻¹' S) := by
    ext x
    simp [smul_eq_mul]
  rw [h2, Measure.addHaar_preimage_smul volume (by positivity : (2 : ℝ) ^ k ≠ 0), h1, mul_zero]

/-- Pullback of an a.e. property on `[0, 1]` under `x ↦ Int.fract (2^k * x)`. -/
theorem ae_fract_two_pow_mul {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), P y) (k : ℕ) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), P (Int.fract ((2 : ℝ) ^ k * x)) := by
  let S : Set ℝ := {y | ¬ P y} ∩ Set.Icc (0 : ℝ) 1
  have hS : volume S = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Icc]
    exact ae_iff.mp hP
  have h_sub : {x | ¬ P (Int.fract ((2 : ℝ) ^ k * x))} ∩ Set.Icc (0 : ℝ) 1 ⊆
      ({1} : Set ℝ) ∪ ⋃ i ∈ Finset.range (2 ^ k),
        (fun x : ℝ => (2 : ℝ) ^ k * x - (i : ℝ)) ⁻¹' S := by
    intro x ⟨hxP, hx0, hx1⟩
    by_cases hx_eq : x = 1
    · exact Or.inl hx_eq
    · right
      have hx_lt : x < 1 := lt_of_le_of_ne hx1 hx_eq
      have h_mul_nonneg : 0 ≤ (2 : ℝ) ^ k * x := by positivity
      have h_mul_lt : (2 : ℝ) ^ k * x < ((2 ^ k : ℕ) : ℝ) := by
        simpa [Nat.cast_pow] using
          mul_lt_of_lt_one_right (pow_pos (by norm_num) k : (0 : ℝ) < (2 : ℝ) ^ k) hx_lt
      let i : ℕ := ⌊(2 : ℝ) ^ k * x⌋.toNat
      have hi_lt : i < 2 ^ k := by
        rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.floor_nonneg.mpr h_mul_nonneg)]
        exact Int.floor_lt.mpr (by simpa [Nat.cast_pow] using h_mul_lt)
      have hi_cast : (i : ℝ) = ⌊(2 : ℝ) ^ k * x⌋ := by
        dsimp [i]
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr h_mul_nonneg)]
      have h_fract : Int.fract ((2 : ℝ) ^ k * x) = (2 : ℝ) ^ k * x - (i : ℝ) := by
        rw [Int.fract, hi_cast]
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi_lt, ?_⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [← h_fract] using hxP
      · dsimp only
        rw [← h_fract]
        exact Int.fract_nonneg _
      · dsimp only
        rw [← h_fract]
        exact (Int.fract_lt_one _).le
  have h_null : volume (({1} : Set ℝ) ∪ ⋃ i ∈ Finset.range (2 ^ k),
      (fun x : ℝ => (2 : ℝ) ^ k * x - (i : ℝ)) ⁻¹' S) = 0 := by
    refine measure_union_null (by simp) ?_
    exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
      (fun i _ => volume_preimage_two_pow_mul_sub k i hS)
  rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null h_sub h_null

/-- Countable pullback of an a.e. property on `[0, 1]` under `x ↦ Int.fract (2^(m j) * x)`. -/
theorem ae_forall_fract_two_pow_mul {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), P y) (m : ℕ → ℕ) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ j, P (Int.fract ((2 : ℝ) ^ (m j) * x)) :=
  ae_all_iff.mpr (fun j => ae_fract_two_pow_mul hP (m j))

/-- Null-set pullback lemma on `[0, 1]` under `x ↦ Int.fract (2^(m j) * x)`. -/
theorem null_set_pullback_fract_two_pow_mul {S : Set ℝ} (hS : volume S = 0) (m : ℕ → ℕ) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ j, Int.fract ((2 : ℝ) ^ (m j) * x) ∉ S := by
  refine ae_forall_fract_two_pow_mul (P := fun y => y ∉ S) ?_ m
  rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null Set.inter_subset_left (by simpa using hS)

end Ws50Series
