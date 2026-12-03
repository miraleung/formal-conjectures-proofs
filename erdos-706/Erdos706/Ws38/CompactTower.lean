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
public import Erdos706.Ws38.TowerDefs

/-!
# Compact Towers (Lemma 3.1)

Implements Section 3.2 (Lemma 3.1) of Howe et al. (2026) for Erdős Problem 706:
construction of a compact tower factor `Y` (`IsCompactTowerFactor μ Y`) such that the
conditional product `relProdMeasure μ Y.m` is ergodic under the diagonal `KAlg`-action
(`IsDiagKAlgErgodicTower (relProdMeasure μ Y.m)`).
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

@[expose] public section

open Complex MeasureTheory Filter Topology ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise

namespace Erdos706.Ws38

lemma separableSpace_lp_D (μ : Measure D) [IsProbabilityMeasure μ] :
    SeparableSpace (Lp ℂ 2 μ) := by
  have : SeparableSpace C(D, ℂ) := inferInstance
  exact (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) μ ℂ (by norm_num)).separableSpace
    (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).continuous

lemma countable_of_orthonormal_lp {μ : Measure D} [IsProbabilityMeasure μ]
    {ι : Type*} {f : ι → Lp ℂ 2 μ} (hf : Orthonormal ℂ f) : Countable ι := by
  have := separableSpace_lp_D μ
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense (Lp ℂ 2 μ)
  have hS_ball : ∀ i : ι, ∃ s ∈ S, dist (f i) s < (1 : ℝ) / 2 := fun i ↦ by
    have hmem : (Metric.ball (f i) ((1 : ℝ) / 2) ∩ S).Nonempty :=
      hS_dense.inter_open_nonempty _ Metric.isOpen_ball ⟨f i, Metric.mem_ball_self (by norm_num)⟩
    obtain ⟨s, hs_ball, hsS⟩ := hmem
    exact ⟨s, hsS, by simpa [dist_comm] using hs_ball⟩
  choose g hgS hgd using hS_ball
  have hg_inj : Function.Injective (fun i ↦ (⟨g i, hgS i⟩ : S)) := by
    intro i j hij
    by_contra hne
    have hdist_lt : dist (f i) (f j) < 1 := by
      have hge : g i = g j := congrArg Subtype.val hij
      calc dist (f i) (f j)
          ≤ dist (f i) (g i) + dist (g i) (f j) := dist_triangle _ _ _
        _ = dist (f i) (g i) + dist (f j) (g j) := by rw [hge, dist_comm (g j)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hgd i) (hgd j)
        _ = 1 := by norm_num
    have hsq : dist (f i) (f j) ^ 2 = 2 := by
      rw [dist_eq_norm]
      have h1 : ‖f i - f j‖ ^ 2 = (⟪f i - f j, f i - f j⟫_ℂ).re := by
        have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f i - f j)
        exact_mod_cast congrArg Complex.re this.symm
      have hii : ⟪f i, f i⟫_ℂ = 1 := by
        simp [hf.1 i]
      have hjj : ⟪f j, f j⟫_ℂ = 1 := by
        simp [hf.1 j]
      rw [h1, inner_sub_left, inner_sub_right, inner_sub_right,
        hii, hjj, hf.2 hne, hf.2 (Ne.symm hne)]
      norm_num
    nlinarith [dist_nonneg (x := f i) (y := f j)]
  have : Countable S := hS_count.to_subtype
  exact hg_inj.countable

lemma sqrt_mem_FAlg {r : ℝ} (hr : r ∈ FAlg) (hr0 : 0 ≤ r) : Real.sqrt r ∈ FAlg := by
  change ((Real.sqrt r : ℝ) : ℂ) ∈ EAlg
  let c : EAlg := ⟨(r : ℂ), hr⟩
  have hc_deg : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial EAlg).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) c]
    simp
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C c) hc_deg
  have hw_sq : (w : ℂ) ^ 2 = (r : ℂ) := by
    have h0 := congrArg EAlg.subtype hw
    simpa [c, Polynomial.IsRoot, sub_eq_zero] using h0
  have hsq_eq : (w : ℂ) ^ 2 = ((Real.sqrt r : ℝ) : ℂ) ^ 2 := by
    rw [hw_sq]
    exact_mod_cast (Real.sq_sqrt hr0).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
  · rw [← hpos]; exact w.2
  · have : ((Real.sqrt r : ℝ) : ℂ) = -(w : ℂ) := by rw [hneg, neg_neg]
    rw [this]; exact EAlg.neg_mem w.2

lemma ae_eq_const_of_kAlg_ergodic {μ : Measure D} (hμ : IsKAlgErgodic μ)
    {f : D → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f μ)
    (hf_inv : ∀ u : KAlg, (fun d ↦ f (u • d)) =ᵐ[μ] f) :
    ∀ᵐ d ∂μ, f d = ∫ x, f x ∂μ := by
  have := hμ.1
  have h_all : ∀ᵐ d ∂μ, ∀ u : KAlg, f (u • d) = f d := ae_all_iff.mpr hf_inv
  let G : Set D := {d | ∀ u : KAlg, f (u • d) = f d}
  have hG_meas : MeasurableSet G := by
    have h_eq : G = ⋂ u : KAlg, {d | f (u • d) = f d} := by
      ext d; simp [G]
    rw [h_eq]
    exact MeasurableSet.iInter fun u ↦
      measurableSet_eq_fun (hf_meas.comp (continuous_const_smul u).measurable) hf_meas
  have hG_inv : ∀ u : KAlg, (fun d ↦ u • d) ⁻¹' G = G := by
    intro u
    ext d
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, G]
    constructor
    · intro h v
      have h1 : f ((v * u⁻¹) • (u • d)) = f (u • d) := h (v * u⁻¹)
      have h2 : f (u⁻¹ • (u • d)) = f (u • d) := h u⁻¹
      rw [mul_smul, inv_smul_smul] at h1
      rw [inv_smul_smul] at h2
      rw [h1, ← h2]
    · intro h v
      rw [← mul_smul, h (v * u), h u]
  have hG_ae : ∀ᵐ d ∂μ, d ∈ G := h_all
  let c : ℝ := ∫ x, f x ∂μ
  have h_upper : ∀ q : ℚ, c < (q : ℝ) → ∀ᵐ d ∂μ, f d ≤ (q : ℝ) := by
    intro q hcq
    let S : Set D := G ∩ {d | f d ≤ (q : ℝ)}
    have hS_meas : MeasurableSet S := hG_meas.inter (hf_meas measurableSet_Iic)
    have hS_inv : ∀ u : KAlg, (fun d ↦ u • d) ⁻¹' S = S := by
      intro u
      ext d
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, S]
      have hGu : u • d ∈ G ↔ d ∈ G := by
        simpa [Set.mem_preimage] using congrArg (d ∈ ·) (hG_inv u)
      constructor
      · rintro ⟨hdG, hdq⟩
        have hGd : d ∈ G := hGu.mp hdG
        exact ⟨hGd, by rwa [← hGd u]⟩
      · rintro ⟨hdG, hdq⟩
        exact ⟨hGu.mpr hdG, by rwa [hdG u]⟩
    rcases hμ.2 S hS_meas hS_inv with h0 | h1
    · exfalso
      have h_gt : ∀ᵐ d ∂μ, (q : ℝ) < f d := by
        have hSc_ae : ∀ᵐ d ∂μ, d ∈ Sᶜ := ae_iff.mpr (by simpa using h0)
        filter_upwards [hSc_ae, hG_ae] with d hdSc hdG
        by_contra hle
        rw [not_lt] at hle
        exact hdSc ⟨hdG, hle⟩
      have h_le_int : (q : ℝ) ≤ c := by
        have hq_int : Integrable (fun _ : D ↦ (q : ℝ)) μ := integrable_const _
        simpa [c] using integral_mono_ae hq_int hf_int (h_gt.mono fun d hd ↦ hd.le)
      linarith
    · have hS_ae : ∀ᵐ d ∂μ, d ∈ S := ae_iff.mpr (by
        change μ Sᶜ = 0; rw [measure_compl hS_meas (measure_ne_top μ S), h1]; simp)
      filter_upwards [hS_ae] with d hd
      exact hd.2
  have h_lower : ∀ q : ℚ, (q : ℝ) < c → ∀ᵐ d ∂μ, (q : ℝ) < f d := by
    intro q hqc
    let S : Set D := G ∩ {d | f d ≤ (q : ℝ)}
    have hS_meas : MeasurableSet S := hG_meas.inter (hf_meas measurableSet_Iic)
    have hS_inv : ∀ u : KAlg, (fun d ↦ u • d) ⁻¹' S = S := by
      intro u
      ext d
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, S]
      have hGu : u • d ∈ G ↔ d ∈ G := by
        simpa [Set.mem_preimage] using congrArg (d ∈ ·) (hG_inv u)
      constructor
      · rintro ⟨hdG, hdq⟩
        have hGd : d ∈ G := hGu.mp hdG
        exact ⟨hGd, by rwa [← hGd u]⟩
      · rintro ⟨hdG, hdq⟩
        exact ⟨hGu.mpr hdG, by rwa [hdG u]⟩
    rcases hμ.2 S hS_meas hS_inv with h0 | h1
    · have hSc_ae : ∀ᵐ d ∂μ, d ∈ Sᶜ := ae_iff.mpr (by simpa using h0)
      filter_upwards [hSc_ae, hG_ae] with d hdSc hdG
      by_contra hle
      rw [not_lt] at hle
      exact hdSc ⟨hdG, hle⟩
    · exfalso
      have h_le : ∀ᵐ d ∂μ, f d ≤ (q : ℝ) := by
        have hS_ae : ∀ᵐ d ∂μ, d ∈ S := ae_iff.mpr (by
          change μ Sᶜ = 0; rw [measure_compl hS_meas (measure_ne_top μ S), h1]; simp)
        filter_upwards [hS_ae] with d hd
        exact hd.2
      have h_int_le : c ≤ (q : ℝ) := by
        have hq_int : Integrable (fun _ : D ↦ (q : ℝ)) μ := integrable_const _
        simpa [c] using integral_mono_ae hf_int hq_int h_le
      linarith
  have h_up_all : ∀ᵐ d ∂μ, ∀ q : ℚ, c < (q : ℝ) → f d ≤ (q : ℝ) :=
    ae_all_iff.mpr fun q ↦ by
      by_cases h : c < (q : ℝ)
      · exact (h_upper q h).mono fun d hd _ ↦ hd
      · exact ae_of_all μ fun d hc ↦ (h hc).elim
  have h_lo_all : ∀ᵐ d ∂μ, ∀ q : ℚ, (q : ℝ) < c → (q : ℝ) < f d :=
    ae_all_iff.mpr fun q ↦ by
      by_cases h : (q : ℝ) < c
      · exact (h_lower q h).mono fun d hd _ ↦ hd
      · exact ae_of_all μ fun d hc ↦ (h hc).elim
  filter_upwards [h_up_all, h_lo_all] with d hdu hdl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact (not_lt.mpr hq1.le) (hdl q hq2)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
    exact (not_lt.mpr (hdu q hq1)) hq2

lemma condExpKernel_idem_ae (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor) :
    ∀ᵐ z ∂μ, ∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z),
      @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m x =
        @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z := by
  let κ : @ProbabilityTheory.Kernel D D Y.m borelD :=
    @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have h_each : ∀ a : EAlg,
      ∀ᵐ z ∂μ, ∀ᵐ x ∂(κ z),
        (∫ d, ψ a d ∂(κ x)) = ∫ d, ψ a d ∂(κ z) := by
    intro a
    let f : D → ℂ := fun z ↦ ∫ d, ψ a d ∂(κ z)
    have hf_meas : StronglyMeasurable[Y.m] f :=
      ((ψ a).continuous.measurable.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
    have hf_bd : ∀ z, ‖f z‖ ≤ 1 := fun z ↦ by
      calc ‖∫ d, ψ a d ∂(κ z)‖
          ≤ ∫ d, ‖ψ a d‖ ∂(κ z) := norm_integral_le_integral_norm _
        _ = ∫ _, (1 : ℝ) ∂(κ z) := by
          refine integral_congr_ae (ae_of_all _ fun d ↦ ?_)
          exact mem_sphere_zero_iff_norm.mp (d a).2
        _ = 1 := by simp
    have hf_int_mu : Integrable f μ :=
      Integrable.of_bound (hf_meas.mono Y.le).aestronglyMeasurable 1 (ae_of_all μ hf_bd)
    have h_ce : μ[f | Y.m] =ᵐ[μ] f :=
      ae_of_all μ (congrFun (condExp_of_stronglyMeasurable Y.le hf_meas hf_int_mu))
    have h_ker : μ[f | Y.m] =ᵐ[μ] fun z ↦ ∫ x, f x ∂(κ z) :=
      ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hf_int_mu
    have h_fz : ∀ᵐ z ∂μ, (∫ x, f x ∂(κ z)) = f z := by
      filter_upwards [h_ce, h_ker] with z hz1 hz2
      rw [← hz2, hz1]
    have h_sq_int : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
      Integrable.of_bound
        ((hf_meas.mono Y.le).norm.pow 2).aestronglyMeasurable 1
        (ae_of_all μ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (f x), hf_bd x])
    have h_int_sq_eq : ∫ z, ∫ x, ‖f x‖ ^ 2 ∂(κ z) ∂μ = ∫ z, ‖f z‖ ^ 2 ∂μ := by
      rw [← integral_congr_ae
        (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le h_sq_int),
        integral_condExp Y.le]
    have h_diff_int : ∀ z, ∫ x, ‖f x - f z‖ ^ 2 ∂(κ z) =
        (∫ x, ‖f x‖ ^ 2 ∂(κ z)) - 2 * (star (f z) * ∫ x, f x ∂(κ z)).re + ‖f z‖ ^ 2 := by
      intro z
      have h_int1 : Integrable (fun x ↦ ‖f x‖ ^ 2) (κ z) :=
        Integrable.of_bound
          ((hf_meas.mono Y.le).norm.pow 2).aestronglyMeasurable 1
          (ae_of_all (κ z) fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            nlinarith [norm_nonneg (f x), hf_bd x])
      have h_int2 : Integrable (fun x ↦ 2 * (star (f z) * f x).re) (κ z) :=
        Integrable.of_bound
          (((Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ (star (f z))).restrictScalars ℝ)).continuous.comp_stronglyMeasurable
            (hf_meas.mono Y.le)).const_mul 2).aestronglyMeasurable
          2 (ae_of_all (κ z) fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_two]
            have hle : |(star (f z) * f x).re| ≤ 1 := by
              calc |(star (f z) * f x).re|
                  ≤ ‖star (f z) * f x‖ := Complex.abs_re_le_norm _
                _ = ‖f z‖ * ‖f x‖ := by rw [norm_mul, norm_star]
                _ ≤ 1 * 1 := mul_le_mul (hf_bd z) (hf_bd x) (norm_nonneg _) zero_le_one
                _ = 1 := mul_one 1
            linarith)
      have h_eq_fn : (fun x ↦ ‖f x - f z‖ ^ 2) =
          fun x ↦ (‖f x‖ ^ 2 - 2 * (star (f z) * f x).re) + ‖f z‖ ^ 2 := by
        ext x
        have h1 : ‖f x - f z‖ ^ 2 = Complex.normSq (f x - f z) := (Complex.normSq_eq_norm_sq _).symm
        have h2 : ‖f x‖ ^ 2 = Complex.normSq (f x) := (Complex.normSq_eq_norm_sq _).symm
        have h3 : ‖f z‖ ^ 2 = Complex.normSq (f z) := (Complex.normSq_eq_norm_sq _).symm
        rw [h1, h2, h3, Complex.normSq_sub]
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      have h_re_int : (star (f z) * ∫ x, f x ∂(κ z)).re = ∫ x, (star (f z) * f x).re ∂(κ z) := by
        have h_int_f : Integrable f (κ z) :=
          Integrable.of_bound (hf_meas.mono Y.le).aestronglyMeasurable 1 (ae_of_all (κ z) hf_bd)
        let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
          ((ContinuousLinearMap.mul ℂ ℂ (star (f z))).restrictScalars ℝ)
        simpa [L] using (L.integral_comp_comm h_int_f).symm
      rw [h_eq_fn, integral_add (f := fun x ↦ ‖f x‖ ^ 2 - 2 * (star (f z) * f x).re)
        (g := fun _ ↦ ‖f z‖ ^ 2) (h_int1.sub h_int2) (integrable_const _),
        integral_sub (f := fun x ↦ ‖f x‖ ^ 2) (g := fun x ↦ 2 * (star (f z) * f x).re)
        h_int1 h_int2, integral_const_mul, h_re_int, integral_const]
      simp
    have h_outer_eq : ∫ z, ∫ x, ‖f x - f z‖ ^ 2 ∂(κ z) ∂μ = 0 := by
      have h_ae_eq : (fun z ↦ ∫ x, ‖f x - f z‖ ^ 2 ∂(κ z)) =ᵐ[μ]
          fun z ↦ (∫ x, ‖f x‖ ^ 2 ∂(κ z)) - ‖f z‖ ^ 2 := by
        filter_upwards [h_fz] with z hz
        rw [h_diff_int z, hz]
        have h_mul : (star (f z) * f z).re = ‖f z‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [h_mul]
        ring
      have h_int_left : Integrable (fun z ↦ ∫ x, ‖f x‖ ^ 2 ∂(κ z)) μ := by
        have h_ae_ker := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le h_sq_int
        exact integrable_condExp.congr h_ae_ker
      rw [integral_congr_ae h_ae_eq, integral_sub h_int_left h_sq_int, h_int_sq_eq, sub_self]
    have h_outer_nonneg : ∀ᵐ z ∂μ, 0 ≤ ∫ x, ‖f x - f z‖ ^ 2 ∂(κ z) :=
      ae_of_all μ fun z ↦ integral_nonneg fun x ↦ sq_nonneg _
    have h_outer_int : Integrable (fun z ↦ ∫ x, ‖f x - f z‖ ^ 2 ∂(κ z)) μ := by
      refine Integrable.of_bound ?_ 4 (ae_of_all μ fun z ↦ ?_)
      · have h_ae_eq : (fun z ↦ ∫ x, ‖f x - f z‖ ^ 2 ∂(κ z)) =ᵐ[μ]
            fun z ↦ (∫ x, ‖f x‖ ^ 2 ∂(κ z)) - 2 * (star (f z) * f z).re + ‖f z‖ ^ 2 := by
          filter_upwards [h_fz] with z hz
          rw [h_diff_int z, hz]
        have h_int_left : Integrable (fun z ↦ ∫ x, ‖f x‖ ^ 2 ∂(κ z)) μ :=
          integrable_condExp.congr
            (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le h_sq_int)
        have h_int_rhs : Integrable (fun z ↦ (∫ x, ‖f x‖ ^ 2 ∂(κ z)) -
            2 * (star (f z) * f z).re + ‖f z‖ ^ 2) μ := by
          have : (fun z ↦ (∫ x, ‖f x‖ ^ 2 ∂(κ z)) - 2 * (star (f z) * f z).re + ‖f z‖ ^ 2) =
              fun z ↦ (∫ x, ‖f x‖ ^ 2 ∂(κ z)) - ‖f z‖ ^ 2 := by
            ext z
            have h_mul : (star (f z) * f z).re = ‖f z‖ ^ 2 := by
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
            rw [h_mul]
            ring
          rw [this]
          exact h_int_left.sub h_sq_int
        exact h_int_rhs.aestronglyMeasurable.congr h_ae_eq.symm
      · rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ sq_nonneg _)]
        calc ∫ x, ‖f x - f z‖ ^ 2 ∂(κ z)
            ≤ ∫ _, (4 : ℝ) ∂(κ z) := integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _)
              (integrable_const _) (ae_of_all _ fun x ↦ by
                have hle : ‖f x - f z‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf_bd x, hf_bd z])
                nlinarith [norm_nonneg (f x - f z)])
          _ = 4 := by simp
    have h_inner_zero : ∀ᵐ z ∂μ, ∫ x, ‖f x - f z‖ ^ 2 ∂(κ z) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h_outer_nonneg h_outer_int).mp h_outer_eq
    filter_upwards [h_inner_zero] with z hz
    have h_int_z : Integrable (fun x ↦ ‖f x - f z‖ ^ 2) (κ z) :=
      Integrable.of_bound
        (((hf_meas.mono Y.le).sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable 4
        (ae_of_all (κ z) fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle : ‖f x - f z‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf_bd x, hf_bd z])
          nlinarith [norm_nonneg (f x - f z)])
    have h_ae_x := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all (κ z) fun x ↦ sq_nonneg _) h_int_z).mp hz
    filter_upwards [h_ae_x] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  have h_all_ae : ∀ᵐ z ∂μ, ∀ a : EAlg, ∀ᵐ x ∂(κ z),
      (∫ d, ψ a d ∂(κ x)) = ∫ d, ψ a d ∂(κ z) :=
    ae_all_iff.mpr h_each
  filter_upwards [h_all_ae] with z hz
  have hz' : ∀ᵐ x ∂(κ z), ∀ a : EAlg, (∫ d, ψ a d ∂(κ x)) = ∫ d, ψ a d ∂(κ z) :=
    ae_all_iff.mpr hz
  filter_upwards [hz'] with x hx
  exact measure_ext_psi _ _ hx

lemma exists_invariant_zero_mean_kernel {μ : Measure D} [IsProbabilityMeasure μ]
    (hμ : IsKAlgErgodic μ)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (hnot : ¬ IsKAlgErgodic (relProdMeasure μ Y.m)) :
    ∃ L : D × D → ℝ, Measurable L ∧ (∀ p, |L p| ≤ 1) ∧
      (∀ u : KAlg, ∀ p : D × D, L (u • p.1, u • p.2) = L p) ∧
      0 < (∫ p, (L p) ^ 2 ∂(relProdMeasure μ Y.m)) ∧
      (∀ᵐ z ∂μ, ∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z),
        (∫ y, L (x, y) ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)) = 0) ∧
      (∀ᵐ z ∂μ, ∀ᵐ y ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z),
        (∫ x, L (x, y) ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)) = 0) := by
  have hprob : IsProbabilityMeasure (relProdMeasure μ Y.m) :=
    isProbabilityMeasure_relProdMeasure μ Y.m
  simp only [IsKAlgErgodic, not_and, not_forall, not_or] at hnot
  obtain ⟨A, hA_meas, hA_inv, hA_ne0, hA_ne1⟩ := hnot hprob
  let pA : ℝ := (relProdMeasure μ Y.m).real A
  have hpA_pos : 0 < pA := by
    dsimp only [pA]
    rw [Measure.real_def, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr hA_ne0, measure_lt_top _ _⟩
  have hpA_lt1 : pA < 1 := by
    have hle : relProdMeasure μ Y.m A ≤ 1 := by
      calc relProdMeasure μ Y.m A ≤ relProdMeasure μ Y.m Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hlt : relProdMeasure μ Y.m A < 1 := lt_of_le_of_ne hle hA_ne1
    dsimp only [pA]
    rw [Measure.real_def]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt |>.trans_eq
      ENNReal.toReal_one
  let L : D × D → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p - pA
  have hL_meas : Measurable L :=
    (measurable_const.indicator hA_meas).sub measurable_const
  have hL_bd : ∀ p, |L p| ≤ 1 := fun p ↦ by
    dsimp only [L]
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp, abs_le]; constructor <;> linarith
    · rw [Set.indicator_of_notMem hp, abs_le]; constructor <;> linarith
  have hL_inv : ∀ u : KAlg, ∀ p : D × D, L (u • p.1, u • p.2) = L p := by
    intro u p
    dsimp only [L]
    have hmem : (u • p.1, u • p.2) ∈ A ↔ p ∈ A := by
      have := hA_inv u
      change p ∈ (fun q : D × D ↦ u • q) ⁻¹' A ↔ p ∈ A
      rw [this]
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem (hmem.mpr hp), Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (mt hmem.mp hp), Set.indicator_of_notMem hp]
  have hL_sq_pos : 0 < ∫ p, (L p) ^ 2 ∂(relProdMeasure μ Y.m) := by
    let δ : ℝ := min (1 - pA) pA
    have hδ_pos : 0 < δ := lt_min (by linarith) hpA_pos
    have h_ge : ∀ p, δ ^ 2 ≤ (L p) ^ 2 := fun p ↦ by
      dsimp only [L]
      by_cases hp : p ∈ A
      · rw [Set.indicator_of_mem hp]
        exact sq_le_sq' (by linarith [min_le_left (1 - pA) pA]) (min_le_left _ _)
      · rw [Set.indicator_of_notMem hp, zero_sub]
        have : δ ≤ pA := min_le_right _ _
        nlinarith [hδ_pos]
    have h_int_sq : Integrable (fun p ↦ (L p) ^ 2) (relProdMeasure μ Y.m) :=
      Integrable.of_bound (hL_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have := abs_le.mp (hL_bd p)
        nlinarith)
    calc 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      _ = ∫ _, δ ^ 2 ∂(relProdMeasure μ Y.m) := by simp
      _ ≤ ∫ p, (L p) ^ 2 ∂(relProdMeasure μ Y.m) :=
        integral_mono (integrable_const _) h_int_sq h_ge
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have hL_int_rel : Integrable L (relProdMeasure μ Y.m) :=
    Integrable.of_bound hL_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact hL_bd p)
  have hL_int_0 : ∫ p, L p ∂(relProdMeasure μ Y.m) = 0 := by
    rw [integral_sub (Integrable.indicator (integrable_const 1) hA_meas) (integrable_const _),
      integral_indicator hA_meas]
    simp [pA, Measure.real_def]
  -- Marginal in y: g(x) = ∫ y, L (x, y) ∂(κ x)
  let κB : @ProbabilityTheory.Kernel D D borelD borelD :=
    κ.comap id (fun _ hs ↦ Y.le _ hs)
  have : ProbabilityTheory.IsMarkovKernel κB := ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (κ x))⟩
  let g : D → ℝ := fun x ↦ ∫ y, L (x, y) ∂(κ x)
  have hg_meas : Measurable g :=
    (hL_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := κB)).measurable
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x ↦ by
    calc |∫ y, L (x, y) ∂(κ x)|
        ≤ ∫ y, |L (x, y)| ∂(κ x) := abs_integral_le_integral_abs
      _ ≤ ∫ _, (1 : ℝ) ∂(κ x) := integral_mono_of_nonneg (ae_of_all _ fun y ↦ abs_nonneg _)
          (integrable_const _) (ae_of_all _ fun y ↦ hL_bd (x, y))
      _ = 1 := by simp
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hg_bd x)
  have hg_inv : ∀ u : KAlg, (fun x ↦ g (u • x)) =ᵐ[μ] g := by
    intro u
    filter_upwards [condExpKernel_smul_ae hmp Y u] with x hx
    dsimp only [g]
    rw [← hx, integral_map (f := fun y ↦ L (u • x, y)) (continuous_const_smul u).aemeasurable
      ((hL_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ hL_inv u (x, y))
  have hg_const := ae_eq_const_of_kAlg_ergodic hμ hg_meas hg_int hg_inv
  have hg_int_0 : ∫ x, g x ∂μ = 0 := by
    rw [← hL_int_0, integral_relProdMeasure μ Y hL_int_rel]
    have h_ae : (fun z ↦ ∫ x, ∫ y, L (x, y) ∂(κ z) ∂(κ z)) =ᵐ[μ] fun z ↦ ∫ x, g x ∂(κ z) := by
      filter_upwards [condExpKernel_idem_ae μ Y] with z hz
      refine integral_congr_ae ?_
      filter_upwards [hz] with x hx
      dsimp only [g]
      rw [hx]
    rw [integral_congr_ae h_ae,
      ← integral_congr_ae (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hg_int),
      integral_condExp Y.le]
  have hg_zero : ∀ᵐ x ∂μ, g x = 0 := by
    filter_upwards [hg_const] with x hx
    rwa [hg_int_0] at hx
  -- Marginal in x: h(y) = ∫ x, L (x, y) ∂(κ y)
  let h : D → ℝ := fun y ↦ ∫ x, L (x, y) ∂(κ y)
  have hh_meas : Measurable h :=
    ((hL_meas.comp measurable_swap).stronglyMeasurable.integral_kernel_prod_right'
      (κ := κB)).measurable
  have hh_bd : ∀ y, |h y| ≤ 1 := fun y ↦ by
    calc |∫ x, L (x, y) ∂(κ y)|
        ≤ ∫ x, |L (x, y)| ∂(κ y) := abs_integral_le_integral_abs
      _ ≤ ∫ _, (1 : ℝ) ∂(κ y) := integral_mono_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg _)
          (integrable_const _) (ae_of_all _ fun x ↦ hL_bd (x, y))
      _ = 1 := by simp
  have hh_int : Integrable h μ :=
    Integrable.of_bound hh_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact hh_bd y)
  have hh_inv : ∀ u : KAlg, (fun y ↦ h (u • y)) =ᵐ[μ] h := by
    intro u
    filter_upwards [condExpKernel_smul_ae hmp Y u] with y hy
    dsimp only [h]
    rw [← hy, integral_map (f := fun x ↦ L (x, u • y)) (continuous_const_smul u).aemeasurable
      ((hL_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ hL_inv u (x, y))
  have hh_const := ae_eq_const_of_kAlg_ergodic hμ hh_meas hh_int hh_inv
  have hh_int_0 : ∫ y, h y ∂μ = 0 := by
    rw [← hL_int_0, integral_relProdMeasure μ Y hL_int_rel]
    have h_ae : (fun z ↦ ∫ x, ∫ y, L (x, y) ∂(κ z) ∂(κ z)) =ᵐ[μ] fun z ↦ ∫ y, h y ∂(κ z) := by
      filter_upwards [condExpKernel_idem_ae μ Y] with z hz
      have h_fub : Integrable (fun p : D × D ↦ L p) ((κ z).prod (κ z)) :=
        Integrable.of_bound hL_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs]; exact hL_bd p)
      rw [integral_integral_swap h_fub]
      refine integral_congr_ae ?_
      filter_upwards [hz] with y hy
      dsimp only [h]
      rw [hy]
    rw [integral_congr_ae h_ae,
      ← integral_congr_ae (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hh_int),
      integral_condExp Y.le]
  have hh_zero : ∀ᵐ y ∂μ, h y = 0 := by
    filter_upwards [hh_const] with y hy
    rwa [hh_int_0] at hy
  refine ⟨L, hL_meas, hL_bd, hL_inv, hL_sq_pos, ?_, ?_⟩
  · have hg_abs_int : ∫ x, |g x| ∂μ = 0 := by
      rw [integral_eq_zero_of_ae (hg_zero.mono fun x hx ↦ by simp [hx])]
    have h_kern_abs : ∫ z, ∫ x, |g x| ∂(κ z) ∂μ = 0 := by
      rw [← integral_congr_ae
        (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hg_int.abs),
        integral_condExp Y.le, hg_abs_int]
    have hg_z_zero : (fun z ↦ ∫ x, |g x| ∂(κ z)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (f := fun z ↦ ∫ x, |g x| ∂(κ z))
        (ae_of_all μ fun z ↦ integral_nonneg fun x ↦ abs_nonneg _)
        (integrable_condExp.congr
          (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hg_int.abs))).mp h_kern_abs
    filter_upwards [hg_z_zero, condExpKernel_idem_ae μ Y] with z hz1 hz2
    have hz1' : ∫ x, |g x| ∂(κ z) = 0 := hz1
    have hx0 : ∀ᵐ x ∂(κ z), g x = 0 := by
      have h_int_z : Integrable (fun x ↦ |g x|) (κ z) :=
        Integrable.of_bound hg_meas.abs.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hg_bd x)
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x ↦ abs_nonneg _) h_int_z).mp hz1'] with x hx
      exact abs_eq_zero.mp hx
    filter_upwards [hx0, hz2] with x hx_g hx_k
    dsimp only [g] at hx_g
    rwa [← hx_k]
  · have hh_abs_int : ∫ y, |h y| ∂μ = 0 := by
      rw [integral_eq_zero_of_ae (hh_zero.mono fun y hy ↦ by simp [hy])]
    have h_kern_abs : ∫ z, ∫ y, |h y| ∂(κ z) ∂μ = 0 := by
      rw [← integral_congr_ae
        (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hh_int.abs),
        integral_condExp Y.le, hh_abs_int]
    have hh_z_zero : (fun z ↦ ∫ y, |h y| ∂(κ z)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (f := fun z ↦ ∫ y, |h y| ∂(κ z))
        (ae_of_all μ fun z ↦ integral_nonneg fun y ↦ abs_nonneg _)
        (integrable_condExp.congr
          (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hh_int.abs))).mp h_kern_abs
    filter_upwards [hh_z_zero, condExpKernel_idem_ae μ Y] with z hz1 hz2
    have hz1' : ∫ y, |h y| ∂(κ z) = 0 := hz1
    have hy0 : ∀ᵐ y ∂(κ z), h y = 0 := by
      have h_int_z : Integrable (fun y ↦ |h y|) (κ z) :=
        Integrable.of_bound hh_meas.abs.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hh_bd y)
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun y ↦ abs_nonneg _) h_int_z).mp hz1'] with y hy
      exact abs_eq_zero.mp hy
    filter_upwards [hy0, hz2] with y hy_h hy_k
    dsimp only [h] at hy_h
    rwa [← hy_k]

/- ### 2a. Hilbert-Schmidt integral operators and spectral sections -/

lemma lp_norm_sq_eq {ν : Measure D} [IsFiniteMeasure ν] (f : Lp ℂ 2 ν) :
    ‖f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂ν := by
  have h2 : (‖f‖ ^ 2 : ℂ) = ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
  have h_re := congrArg Complex.re h2
  rw [MeasureTheory.L2.inner_def, ← Complex.ofReal_pow, Complex.ofReal_re] at h_re
  have h_int : Integrable (fun y ↦ ⟪f y, f y⟫_ℂ) ν := MeasureTheory.L2.integrable_inner f f
  have h_re_int : (∫ y, ⟪f y, f y⟫_ℂ ∂ν).re = ∫ y, (⟪f y, f y⟫_ℂ).re ∂ν :=
    (Complex.reCLM.integral_comp_comm h_int).symm
  rw [h_re, h_re_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f y))
  dsimp only
  rw [h]
  norm_cast

lemma lp_norm_abs_eq {ν : Measure D} [IsFiniteMeasure ν] (f : Lp ℂ 2 ν) :
    ‖(Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖)‖ = ‖f‖ := by
  let gf : Lp ℝ 2 ν := (Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖)
  have hgf_ae : (gf : D → ℝ) =ᵐ[ν] fun y ↦ ‖f y‖ := MemLp.coeFn_toLp _
  have h1 : (‖gf‖ ^ 2 : ℝ) = ⟪gf, gf⟫_ℝ := (inner_self_eq_norm_sq_to_K (𝕜 := ℝ) gf).symm
  have hgf_sq : ‖gf‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [h1, MeasureTheory.L2.inner_def, lp_norm_sq_eq f]
    refine integral_congr_ae ?_
    filter_upwards [hgf_ae] with y hy
    simp [hy, sq]
  nlinarith [norm_nonneg gf, norm_nonneg f, hgf_sq]

lemma integral_norm_le_lp_norm {ν : Measure D} [IsProbabilityMeasure ν] (f : Lp ℂ 2 ν) :
    ∫ y, ‖f y‖ ∂ν ≤ ‖f‖ := by
  let g1 : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  let gf : Lp ℝ 2 ν := (Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖)
  have hg1_ae : (g1 : D → ℝ) =ᵐ[ν] fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp _
  have hgf_ae : (gf : D → ℝ) =ᵐ[ν] fun y ↦ ‖f y‖ := MemLp.coeFn_toLp _
  have hg1_norm : ‖g1‖ = 1 := by
    have h1 : (‖g1‖ ^ 2 : ℝ) = ⟪g1, g1⟫_ℝ := (inner_self_eq_norm_sq_to_K (𝕜 := ℝ) g1).symm
    rw [MeasureTheory.L2.inner_def] at h1
    have h2 : ∫ y, ⟪g1 y, g1 y⟫_ℝ ∂ν = 1 := by
      have : (fun y ↦ ⟪g1 y, g1 y⟫_ℝ) =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hg1_ae] with y hy; simp [hy]
      rw [integral_congr_ae this, integral_const]; simp
    rw [h2] at h1
    nlinarith [norm_nonneg g1]
  have hgf_norm : ‖gf‖ = ‖f‖ := lp_norm_abs_eq f
  have h_inner : ∫ y, ‖f y‖ ∂ν = ⟪g1, gf⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg1_ae, hgf_ae] with y hy1 hy2
    simp [hy1, hy2]
  rw [h_inner]
  calc ⟪g1, gf⟫_ℝ ≤ |⟪g1, gf⟫_ℝ| := le_abs_self _
    _ ≤ ‖g1‖ * ‖gf‖ := abs_real_inner_le_norm g1 gf
    _ = ‖f‖ := by rw [hg1_norm, hgf_norm, one_mul]

lemma integral_mul_norm_le_lp_norm_sq {ν : Measure D} [IsProbabilityMeasure ν]
    {g : D → ℝ} (hg_meas : Measurable g) (hg_bd : ∃ M, ∀ y, |g y| ≤ M) (f : Lp ℂ 2 ν) :
    ‖∫ y, (g y : ℂ) * f y ∂ν‖ ^ 2 ≤ (∫ y, (g y) ^ 2 ∂ν) * ‖f‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hg_bd
  let gLp : Lp ℝ 2 ν :=
    (MemLp.of_bound hg_meas.abs.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ by simpa using hM y)).toLp (fun y ↦ |g y|)
  let gf : Lp ℝ 2 ν := (Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖)
  have hg_ae : (gLp : D → ℝ) =ᵐ[ν] fun y ↦ |g y| := MemLp.coeFn_toLp _
  have hgf_ae : (gf : D → ℝ) =ᵐ[ν] fun y ↦ ‖f y‖ := MemLp.coeFn_toLp _
  have hg_norm_sq : ‖gLp‖ ^ 2 = ∫ y, (g y) ^ 2 ∂ν := by
    have h1 : (‖gLp‖ ^ 2 : ℝ) = ⟪gLp, gLp⟫_ℝ := (inner_self_eq_norm_sq_to_K (𝕜 := ℝ) gLp).symm
    rw [MeasureTheory.L2.inner_def] at h1
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with y hy
    simp [hy, sq]
  have hgf_norm : ‖gf‖ = ‖f‖ := lp_norm_abs_eq f
  have h_le : ‖∫ y, (g y : ℂ) * f y ∂ν‖ ≤ |⟪gLp, gf⟫_ℝ| := by
    have h_int_norm : ‖∫ y, (g y : ℂ) * f y ∂ν‖ ≤ ∫ y, ‖(g y : ℂ) * f y‖ ∂ν :=
      norm_integral_le_integral_norm _
    have h_eq : ∫ y, ‖(g y : ℂ) * f y‖ ∂ν = ⟪gLp, gf⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae, hgf_ae] with y hy1 hy2
      simp [hy1, hy2, mul_comm]
    rw [h_eq] at h_int_norm
    exact h_int_norm.trans (le_abs_self _)
  have hcs := abs_real_inner_le_norm gLp gf
  have h_sq : ‖∫ y, (g y : ℂ) * f y ∂ν‖ ^ 2 ≤ (‖gLp‖ * ‖gf‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h_le.trans hcs) 2
  rw [mul_pow, hg_norm_sq, hgf_norm] at h_sq
  exact h_sq

noncomputable def kernelOp (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hK_meas : Measurable K) (hK_bd : ∃ M, ∀ p, |K p| ≤ M) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  let M : ℝ := max hK_bd.choose 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hK_le : ∀ p, |K p| ≤ M := fun p ↦ (hK_bd.choose_spec p).trans (le_max_left _ _)
  have h_mem : ∀ f : Lp ℂ 2 ν, MemLp (fun x ↦ ∫ y, (K (x, y) : ℂ) * f y ∂ν) 2 ν := fun f ↦ by
    have hF_meas : AEStronglyMeasurable (fun x ↦ ∫ y, (K (x, y) : ℂ) * f y ∂ν) ν :=
      ((Complex.continuous_ofReal.measurable.comp hK_meas).aestronglyMeasurable.mul
        ((Lp.memLp f).aestronglyMeasurable.comp_snd)).integral_prod_right'
    refine MemLp.of_bound hF_meas (M * ‖f‖) (ae_of_all _ fun x ↦ ?_)
    calc ‖∫ y, (K (x, y) : ℂ) * f y ∂ν‖
        ≤ ∫ y, ‖(K (x, y) : ℂ) * f y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y, M * ‖f y‖ ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ norm_nonneg _)
            ((Lp.memLp f).norm.integrable one_le_two |>.const_mul M) (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hK_le (x, y)) (norm_nonneg _)
      _ = M * ∫ y, ‖f y‖ ∂ν := integral_const_mul _ _
      _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_left (integral_norm_le_lp_norm f) hM_nn
  have h_int_mul : ∀ (x : D) (f : Lp ℂ 2 ν), Integrable (fun y ↦ (K (x, y) : ℂ) * f y) ν :=
    fun x f ↦ by
      refine ((Lp.memLp f).norm.integrable one_le_two |>.const_mul M).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
          (hK_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mul
          (Lp.memLp f).aestronglyMeasurable
      · refine ae_of_all _ fun y ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hK_le (x, y)) (norm_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun f ↦ (h_mem f).toLp _
      map_add' := fun f g ↦ by
        ext1
        refine (MemLp.coeFn_toLp (h_mem (f + g))).trans ?_
        refine EventuallyEq.trans ?_
          ((Lp.coeFn_add ((h_mem f).toLp _) ((h_mem g).toLp _)).symm)
        have h_add_fn : (fun x ↦ ∫ y, (K (x, y) : ℂ) * (f + g) y ∂ν) =
            fun x ↦ (∫ y, (K (x, y) : ℂ) * f y ∂ν) + ∫ y, (K (x, y) : ℂ) * g y ∂ν := by
          ext x
          rw [← integral_add (h_int_mul x f) (h_int_mul x g)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f g] with y hy
          rw [hy]
          simp [mul_add]
        rw [h_add_fn]
        exact (EventuallyEq.add (MemLp.coeFn_toLp (h_mem f)) (MemLp.coeFn_toLp (h_mem g))).symm
      map_smul' := fun c f ↦ by
        ext1
        refine (MemLp.coeFn_toLp (h_mem (c • f))).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul c ((h_mem f).toLp _)).symm
        have h_smul_fn : (fun x ↦ ∫ y, (K (x, y) : ℂ) * (c • f) y ∂ν) =
            fun x ↦ c * ∫ y, (K (x, y) : ℂ) * f y ∂ν := by
          ext x
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with y hy
          simp [hy, mul_left_comm]
        rw [h_smul_fn]
        exact (EventuallyEq.const_smul (MemLp.coeFn_toLp (h_mem f)) c).symm }
    M fun f ↦ by
      have h_ae : (fun x ↦ ‖((h_mem f).toLp _ : D → ℂ) x‖ ^ 2) =ᵐ[ν]
          fun x ↦ ‖∫ y, (K (x, y) : ℂ) * f y ∂ν‖ ^ 2 := by
        filter_upwards [MemLp.coeFn_toLp (h_mem f)] with x hx
        rw [hx]
      have h_sq : ‖(h_mem f).toLp _‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
        rw [lp_norm_sq_eq, integral_congr_ae h_ae]
        calc ∫ x, ‖∫ y, (K (x, y) : ℂ) * f y ∂ν‖ ^ 2 ∂ν
            ≤ ∫ _, (M * ‖f‖) ^ 2 ∂ν := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
                (integrable_const _) (ae_of_all _ fun x ↦ ?_)
              exact pow_le_pow_left₀ (norm_nonneg _) (by
                calc ‖∫ y, (K (x, y) : ℂ) * f y ∂ν‖
                    ≤ ∫ y, ‖(K (x, y) : ℂ) * f y‖ ∂ν := norm_integral_le_integral_norm _
                  _ ≤ ∫ y, M * ‖f y‖ ∂ν := by
                      refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ norm_nonneg _)
                        ((Lp.memLp f).norm.integrable one_le_two |>.const_mul M)
                        (ae_of_all _ fun y ↦ ?_)
                      dsimp only
                      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                      exact mul_le_mul_of_nonneg_right (hK_le (x, y)) (norm_nonneg _)
                  _ = M * ∫ y, ‖f y‖ ∂ν := integral_const_mul _ _
                  _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_left (integral_norm_le_lp_norm f) hM_nn) 2
          _ = (M * ‖f‖) ^ 2 := by simp
      change ‖(h_mem f).toLp _‖ ≤ M * ‖f‖
      nlinarith [norm_nonneg ((h_mem f).toLp _), mul_nonneg hM_nn (norm_nonneg f)]

lemma kernelOp_ae_eq (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hK_meas : Measurable K) (hK_bd : ∃ M, ∀ p, |K p| ≤ M)
    (f : Lp ℂ 2 ν) :
    (kernelOp ν K hK_meas hK_bd f : D → ℂ) =ᵐ[ν] fun x ↦ ∫ y, (K (x, y) : ℂ) * f y ∂ν := by
  unfold kernelOp
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

lemma kernelOp_sub (ν : Measure D) [IsProbabilityMeasure ν]
    (K₁ K₂ : D × D → ℝ) (h1m : Measurable K₁) (h1b : ∃ M, ∀ p, |K₁ p| ≤ M)
    (h2m : Measurable K₂) (h2b : ∃ M, ∀ p, |K₂ p| ≤ M) :
    kernelOp ν K₁ h1m h1b - kernelOp ν K₂ h2m h2b =
      kernelOp ν (K₁ - K₂) (h1m.sub h2m)
        ⟨h1b.choose + h2b.choose, fun p ↦ (abs_sub _ _).trans
          (add_le_add (h1b.choose_spec p) (h2b.choose_spec p))⟩ := by
  ext1 f
  ext1
  have h1 := kernelOp_ae_eq ν K₁ h1m h1b f
  have h2 := kernelOp_ae_eq ν K₂ h2m h2b f
  have h12 := kernelOp_ae_eq ν (K₁ - K₂) (h1m.sub h2m)
    ⟨h1b.choose + h2b.choose, fun p ↦ (abs_sub _ _).trans
      (add_le_add (h1b.choose_spec p) (h2b.choose_spec p))⟩ f
  have hs := Lp.coeFn_sub (kernelOp ν K₁ h1m h1b f) (kernelOp ν K₂ h2m h2b f)
  filter_upwards [hs, h1, h2, h12] with x hxs hx1 hx2 hx12
  simp only [sub_apply]
  rw [hxs, Pi.sub_apply, hx1, hx2, hx12]
  have hint1 : Integrable (fun y ↦ (K₁ (x, y) : ℂ) * f y) ν := by
    refine ((Lp.memLp f).norm.integrable one_le_two |>.const_mul h1b.choose).mono' ?_ ?_
    · exact (Complex.continuous_ofReal.measurable.comp
        (h1m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable.mul
        (Lp.memLp f).aestronglyMeasurable
    · refine ae_of_all _ fun y ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h1b.choose_spec (x, y)) (norm_nonneg _)
  have hint2 : Integrable (fun y ↦ (K₂ (x, y) : ℂ) * f y) ν := by
    refine ((Lp.memLp f).norm.integrable one_le_two |>.const_mul h2b.choose).mono' ?_ ?_
    · exact (Complex.continuous_ofReal.measurable.comp
        (h2m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable.mul
        (Lp.memLp f).aestronglyMeasurable
    · refine ae_of_all _ fun y ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h2b.choose_spec (x, y)) (norm_nonneg _)
  rw [← integral_sub hint1 hint2]
  congr 1; ext y; simp [sub_mul]

lemma kernelOp_norm_le_hs (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hK_meas : Measurable K) (hK_bd : ∃ M, ∀ p, |K p| ≤ M) :
    ‖kernelOp ν K hK_meas hK_bd‖ ^ 2 ≤ ∫ p, (K p) ^ 2 ∂(ν.prod ν) := by
  have h_nonneg : 0 ≤ ∫ p, (K p) ^ 2 ∂(ν.prod ν) := integral_nonneg fun p ↦ sq_nonneg _
  have h_op : ‖kernelOp ν K hK_meas hK_bd‖ ≤ Real.sqrt (∫ p, (K p) ^ 2 ∂(ν.prod ν)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
    have h_sq : ‖kernelOp ν K hK_meas hK_bd f‖ ^ 2 ≤
        (∫ p, (K p) ^ 2 ∂(ν.prod ν)) * ‖f‖ ^ 2 := by
      rw [lp_norm_sq_eq]
      have h_ae : (fun x ↦ ‖(kernelOp ν K hK_meas hK_bd f : D → ℂ) x‖ ^ 2) =ᵐ[ν]
          fun x ↦ ‖∫ y, (K (x, y) : ℂ) * f y ∂ν‖ ^ 2 := by
        filter_upwards [kernelOp_ae_eq ν K hK_meas hK_bd f] with x hx
        rw [hx]
      rw [integral_congr_ae h_ae]
      have h_int_sq : Integrable (fun x ↦ ∫ y, (K (x, y)) ^ 2 ∂ν) ν := by
        have h_prod : Integrable (fun p : D × D ↦ (K p) ^ 2) (ν.prod ν) :=
          Integrable.of_bound (hK_meas.pow_const 2).aestronglyMeasurable (hK_bd.choose ^ 2)
            (ae_of_all _ fun p ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact sq_le_sq' (by linarith [abs_le.mp (hK_bd.choose_spec p)])
                (abs_le.mp (hK_bd.choose_spec p)).2)
        exact h_prod.integral_prod_left
      calc ∫ x, ‖∫ y, (K (x, y) : ℂ) * f y ∂ν‖ ^ 2 ∂ν
          ≤ ∫ x, (∫ y, (K (x, y)) ^ 2 ∂ν) * ‖f‖ ^ 2 ∂ν := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
              (h_int_sq.mul_const _) (ae_of_all _ fun x ↦ ?_)
            exact integral_mul_norm_le_lp_norm_sq
              (hK_meas.comp (measurable_const.prodMk measurable_id))
              ⟨hK_bd.choose, fun y ↦ hK_bd.choose_spec (x, y)⟩ f
        _ = (∫ x, ∫ y, (K (x, y)) ^ 2 ∂ν ∂ν) * ‖f‖ ^ 2 := integral_mul_const _ _
        _ = (∫ p, (K p) ^ 2 ∂(ν.prod ν)) * ‖f‖ ^ 2 := by
            have h_prod : Integrable (fun p : D × D ↦ (K p) ^ 2) (ν.prod ν) :=
              Integrable.of_bound (hK_meas.pow_const 2).aestronglyMeasurable (hK_bd.choose ^ 2)
                (ae_of_all _ fun p ↦ by
                  rw [Real.norm_of_nonneg (sq_nonneg _)]
                  exact sq_le_sq' (by linarith [abs_le.mp (hK_bd.choose_spec p)])
                    (abs_le.mp (hK_bd.choose_spec p)).2)
            rw [← integral_prod _ h_prod]
    nlinarith [norm_nonneg (kernelOp ν K hK_meas hK_bd f),
      Real.sq_sqrt h_nonneg, norm_nonneg f,
      mul_nonneg (Real.sqrt_nonneg (∫ p, (K p) ^ 2 ∂(ν.prod ν))) (norm_nonneg f)]
  calc ‖kernelOp ν K hK_meas hK_bd‖ ^ 2
      ≤ (Real.sqrt (∫ p, (K p) ^ 2 ∂(ν.prod ν))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h_op 2
    _ = ∫ p, (K p) ^ 2 ∂(ν.prod ν) := Real.sq_sqrt h_nonneg

lemma isCompactOperator_rankOne (ν : Measure D) [IsProbabilityMeasure ν]
    (g h : C(D, ℝ)) :
    IsCompactOperator (kernelOp ν (fun p ↦ g p.1 * h p.2)
      ((g.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd)).measurable
      ⟨‖g‖ * ‖h‖, fun p ↦ by
        rw [abs_mul]
        exact mul_le_mul (g.norm_coe_le_norm p.1) (h.norm_coe_le_norm p.2)
          (abs_nonneg _) (norm_nonneg _)⟩) := by
  let gC : D → ℂ := fun x ↦ (g x : ℂ)
  let hC : D → ℂ := fun y ↦ (h y : ℂ)
  have hg_mem : MemLp gC 2 ν :=
    MemLp.of_bound (Complex.continuous_ofReal.comp g.continuous).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun x ↦ by simpa [gC] using g.norm_coe_le_norm x)
  have hh_mem : MemLp hC 2 ν :=
    MemLp.of_bound (Complex.continuous_ofReal.comp h.continuous).aestronglyMeasurable ‖h‖
      (ae_of_all _ fun y ↦ by simpa [hC] using h.norm_coe_le_norm y)
  let gLp : Lp ℂ 2 ν := hg_mem.toLp gC
  let hLp : Lp ℂ 2 ν := hh_mem.toLp hC
  let φ : Lp ℂ 2 ν →L[ℂ] ℂ := innerSL ℂ hLp
  let ψ_op : ℂ →L[ℂ] Lp ℂ 2 ν := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) gLp
  have hφ_comp : IsCompactOperator φ := isCompactOperator_of_locallyCompactSpace_dom φ
  have h_comp : IsCompactOperator (ψ_op.comp φ) := hφ_comp.clm_comp ψ_op
  have h_eq : kernelOp ν (fun p ↦ g p.1 * h p.2)
      ((g.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd)).measurable
      ⟨‖g‖ * ‖h‖, fun p ↦ by
        rw [abs_mul]
        exact mul_le_mul (g.norm_coe_le_norm p.1) (h.norm_coe_le_norm p.2)
          (abs_nonneg _) (norm_nonneg _)⟩ = ψ_op.comp φ := by
    ext1 f
    ext1
    have h1 := kernelOp_ae_eq ν (fun p ↦ g p.1 * h p.2)
      ((g.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd)).measurable
      ⟨‖g‖ * ‖h‖, fun p ↦ by
        rw [abs_mul]
        exact mul_le_mul (g.norm_coe_le_norm p.1) (h.norm_coe_le_norm p.2)
          (abs_nonneg _) (norm_nonneg _)⟩ f
    have h2 : ((ψ_op.comp φ f : Lp ℂ 2 ν) : D → ℂ) =ᵐ[ν] fun x ↦ (φ f) * g x := by
      have hψφ : ψ_op.comp φ f = (φ f) • gLp := by
        simp [ψ_op, ContinuousLinearMap.smulRight_apply]
      rw [hψφ]
      filter_upwards [Lp.coeFn_smul (φ f) gLp, MemLp.coeFn_toLp hg_mem] with x hx1 hx2
      dsimp only [gLp] at hx1
      rw [hx1]
      simp only [Pi.smul_apply, smul_eq_mul, hx2, gC]
    have hφ : φ f = ∫ y, (h y : ℂ) * f y ∂ν := by
      change ⟪hLp, f⟫_ℂ = ∫ y, (h y : ℂ) * f y ∂ν
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hh_mem] with y hy
      dsimp only [hLp]
      rw [hy]
      simp [hC, mul_comm]
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, hφ]
    have hint : Integrable (fun y ↦ (h y : ℂ) * f y) ν := by
      refine ((Lp.memLp f).norm.integrable one_le_two |>.const_mul ‖h‖).mono' ?_ ?_
      · exact (Complex.continuous_ofReal.comp h.continuous).aestronglyMeasurable.mul
          (Lp.memLp f).aestronglyMeasurable
      · refine ae_of_all _ fun y ↦ ?_
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm y) (norm_nonneg _)
    rw [mul_comm, ← integral_const_mul]
    congr 1; ext y; push_cast; ring
  rwa [h_eq]

lemma isCompactOperator_finSum (ν : Measure D) [IsProbabilityMeasure ν]
    {k : ℕ} (g h : Fin k → C(D, ℝ)) :
    IsCompactOperator (kernelOp ν (fun p ↦ ∑ i, g i p.1 * h i p.2)
      (Finset.measurable_sum _ fun i _ ↦
        ((g i).continuous.comp continuous_fst).mul ((h i).continuous.comp continuous_snd)
          |>.measurable)
      ⟨∑ i, ‖g i‖ * ‖h i‖, fun p ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul ((g i).norm_coe_le_norm p.1) ((h i).norm_coe_le_norm p.2)
            (abs_nonneg _) (norm_nonneg _))⟩) := by
  induction k with
  | zero =>
    have hm0 : Measurable (fun p : D × D ↦ ∑ i : Fin 0, g i p.1 * h i p.2) := measurable_const
    have hb0 : ∃ M, ∀ p : D × D, |∑ i : Fin 0, g i p.1 * h i p.2| ≤ M :=
      ⟨0, fun _ ↦ by simp⟩
    have h_zero : kernelOp ν (fun p ↦ ∑ i : Fin 0, g i p.1 * h i p.2) hm0 hb0 = 0 := by
      ext1 f; ext1
      filter_upwards [kernelOp_ae_eq ν _ hm0 hb0 f,
        Lp.coeFn_zero (E := ℂ) (p := 2) ν] with x hx1 hx2
      have h_int0 : (∫ y, ((∑ i : Fin 0, g i (x, y).1 * h i (x, y).2 : ℝ) : ℂ) * f y ∂ν) = 0 := by
        simp
      rw [hx1, h_int0]
      exact hx2.symm.trans (by simp)
    rw [h_zero]
    exact isCompactOperator_zero
  | succ k ih =>
    let K_head : D × D → ℝ := fun p ↦ ∑ i : Fin k, g i.castSucc p.1 * h i.castSucc p.2
    let K_last : D × D → ℝ := fun p ↦ g (Fin.last k) p.1 * h (Fin.last k) p.2
    have h_head_m : Measurable K_head := Finset.measurable_sum _ fun i _ ↦
      ((g i.castSucc).continuous.comp continuous_fst).mul
        ((h i.castSucc).continuous.comp continuous_snd) |>.measurable
    have h_head_b : ∃ M, ∀ p, |K_head p| ≤ M :=
      ⟨∑ i : Fin k, ‖g i.castSucc‖ * ‖h i.castSucc‖, fun p ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul ((g i.castSucc).norm_coe_le_norm p.1)
            ((h i.castSucc).norm_coe_le_norm p.2) (abs_nonneg _) (norm_nonneg _))⟩
    have h_last_m : Measurable K_last :=
      ((g (Fin.last k)).continuous.comp continuous_fst).mul
        ((h (Fin.last k)).continuous.comp continuous_snd) |>.measurable
    have h_last_b : ∃ M, ∀ p, |K_last p| ≤ M :=
      ⟨‖g (Fin.last k)‖ * ‖h (Fin.last k)‖, fun p ↦ by
        rw [abs_mul]
        exact mul_le_mul ((g (Fin.last k)).norm_coe_le_norm p.1)
          ((h (Fin.last k)).norm_coe_le_norm p.2) (abs_nonneg _) (norm_nonneg _)⟩
    have h_all_m : Measurable (fun p : D × D ↦ ∑ i : Fin (k + 1), g i p.1 * h i p.2) :=
      Finset.measurable_sum _ fun i _ ↦
        ((g i).continuous.comp continuous_fst).mul ((h i).continuous.comp continuous_snd)
          |>.measurable
    have h_all_b : ∃ M, ∀ p : D × D, |∑ i : Fin (k + 1), g i p.1 * h i p.2| ≤ M :=
      ⟨∑ i, ‖g i‖ * ‖h i‖, fun p ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul ((g i).norm_coe_le_norm p.1) ((h i).norm_coe_le_norm p.2)
            (abs_nonneg _) (norm_nonneg _))⟩
    have h_eq : kernelOp ν (fun p ↦ ∑ i : Fin (k + 1), g i p.1 * h i p.2) h_all_m h_all_b =
        kernelOp ν K_head h_head_m h_head_b + kernelOp ν K_last h_last_m h_last_b := by
      have h_sub := kernelOp_sub ν (fun p ↦ ∑ i : Fin (k + 1), g i p.1 * h i p.2) K_head
        h_all_m h_all_b h_head_m h_head_b
      have h_diff_eq : ∀ hm hb,
          kernelOp ν ((fun p ↦ ∑ i : Fin (k + 1), g i p.1 * h i p.2) - K_head) hm hb =
            kernelOp ν K_last h_last_m h_last_b := fun hm hb ↦ by
        congr 1
        ext p
        simp [K_head, K_last, Fin.sum_univ_castSucc]
      rw [h_diff_eq _ _] at h_sub
      exact eq_add_of_sub_eq' h_sub
    rw [h_eq]
    exact (ih (fun i ↦ g i.castSucc) (fun i ↦ h i.castSucc)).add
      (isCompactOperator_rankOne ν (g (Fin.last k)) (h (Fin.last k)))

lemma isCompactOperator_kernelOp (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hK_meas : Measurable K) (hK_bd : ∃ M, ∀ p, |K p| ≤ M) :
    IsCompactOperator (kernelOp ν K hK_meas hK_bd) := by
  let 𝒜 : Subalgebra ℝ C(D × D, ℝ) := Algebra.adjoin ℝ
    (Set.range (fun g : C(D, ℝ) ↦ g.comp ContinuousMap.fst) ∪
      Set.range (fun h : C(D, ℝ) ↦ h.comp ContinuousMap.snd))
  have h𝒜_sep : 𝒜.SeparatesPoints := by
    intro p₁ p₂ hne
    have h_or : p₁.1 ≠ p₂.1 ∨ p₁.2 ≠ p₂.2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    rcases h_or with h1 | h2
    · obtain ⟨a, ha⟩ : ∃ a : EAlg, p₁.1 a ≠ p₂.1 a := by
        by_contra h
        push Not at h
        exact h1 (DFunLike.ext _ _ h)
      have hc : (ψ a p₁.1 : ℂ) ≠ (ψ a p₂.1 : ℂ) := fun h ↦ ha (Circle.coe_injective h)
      have h_re_im : (ψ a p₁.1).re ≠ (ψ a p₂.1).re ∨ (ψ a p₁.1).im ≠ (ψ a p₂.1).im := by
        by_contra h
        push Not at h
        exact hc (Complex.ext h.1 h.2)
      rcases h_re_im with hre | him
      · let f : C(D, ℝ) := ⟨fun d ↦ (ψ a d).re, Complex.continuous_re.comp (ψ a).continuous⟩
        refine ⟨⇑(f.comp ContinuousMap.fst), ⟨f.comp ContinuousMap.fst, SetLike.mem_coe.mpr
          (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range.mpr ⟨f, rfl⟩))), rfl⟩, hre⟩
      · let f : C(D, ℝ) := ⟨fun d ↦ (ψ a d).im, Complex.continuous_im.comp (ψ a).continuous⟩
        refine ⟨⇑(f.comp ContinuousMap.fst), ⟨f.comp ContinuousMap.fst, SetLike.mem_coe.mpr
          (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range.mpr ⟨f, rfl⟩))), rfl⟩, him⟩
    · obtain ⟨a, ha⟩ : ∃ a : EAlg, p₁.2 a ≠ p₂.2 a := by
        by_contra h
        push Not at h
        exact h2 (DFunLike.ext _ _ h)
      have hc : (ψ a p₁.2 : ℂ) ≠ (ψ a p₂.2 : ℂ) := fun h ↦ ha (Circle.coe_injective h)
      have h_re_im : (ψ a p₁.2).re ≠ (ψ a p₂.2).re ∨ (ψ a p₁.2).im ≠ (ψ a p₂.2).im := by
        by_contra h
        push Not at h
        exact hc (Complex.ext h.1 h.2)
      rcases h_re_im with hre | him
      · let f : C(D, ℝ) := ⟨fun d ↦ (ψ a d).re, Complex.continuous_re.comp (ψ a).continuous⟩
        refine ⟨⇑(f.comp ContinuousMap.snd), ⟨f.comp ContinuousMap.snd, SetLike.mem_coe.mpr
          (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range.mpr ⟨f, rfl⟩))), rfl⟩, hre⟩
      · let f : C(D, ℝ) := ⟨fun d ↦ (ψ a d).im, Complex.continuous_im.comp (ψ a).continuous⟩
        refine ⟨⇑(f.comp ContinuousMap.snd), ⟨f.comp ContinuousMap.snd, SetLike.mem_coe.mpr
          (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range.mpr ⟨f, rfl⟩))), rfl⟩, him⟩
  have h𝒜_form : ∀ F ∈ 𝒜, ∃ (k : ℕ) (g h : Fin k → C(D, ℝ)),
      ∀ p : D × D, F p = ∑ i, g i p.1 * h i p.2 := by
    intro F hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨g, rfl⟩ | ⟨h, rfl⟩
      · exact ⟨1, fun _ ↦ g, fun _ ↦ 1, fun p ↦ by simp⟩
      · exact ⟨1, fun _ ↦ 1, fun _ ↦ h, fun p ↦ by simp⟩
    | algebraMap r =>
      exact ⟨1, fun _ ↦ ContinuousMap.const D r, fun _ ↦ 1, fun p ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k₁, g₁, h₁, hx_eq⟩ := hx
      obtain ⟨k₂, g₂, h₂, hy_eq⟩ := hy
      refine ⟨k₁ + k₂, Fin.append g₁ g₂, Fin.append h₁ h₂, fun p ↦ ?_⟩
      simp only [ContinuousMap.add_apply, hx_eq p, hy_eq p, Fin.sum_univ_add,
        Fin.append_left, Fin.append_right]
    | mul x y _ _ hx hy =>
      obtain ⟨k₁, g₁, h₁, hx_eq⟩ := hx
      obtain ⟨k₂, g₂, h₂, hy_eq⟩ := hy
      let e := finProdFinEquiv (m := k₁) (n := k₂)
      refine ⟨k₁ * k₂, fun m ↦ g₁ (e.symm m).1 * g₂ (e.symm m).2,
        fun m ↦ h₁ (e.symm m).1 * h₂ (e.symm m).2, fun p ↦ ?_⟩
      simp only [ContinuousMap.mul_apply, hx_eq p, hy_eq p, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        rw [← Fintype.sum_prod_type (f := fun q : Fin k₁ × Fin k₂ ↦
          (g₁ q.1) p.1 * (h₁ q.1) p.2 * ((g₂ q.2) p.1 * (h₂ q.2) p.2))]
      refine (Fintype.sum_equiv e.symm _ _ fun m ↦ ?_).symm
      ring
  let KLp : Lp ℝ 2 (ν.prod ν) :=
    (MemLp.of_bound hK_meas.aestronglyMeasurable hK_bd.choose
      (ae_of_all _ fun p ↦ by simpa using hK_bd.choose_spec p)).toLp K
  have hKLp_ae : (KLp : D × D → ℝ) =ᵐ[ν.prod ν] K := MemLp.coeFn_toLp _
  have h_dense := ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (ν.prod ν) ℝ (by norm_num)
  have h_approx : ∀ n : ℕ, ∃ (k : ℕ) (g h : Fin k → C(D, ℝ)),
      ∫ p, (K p - ∑ i, g i p.1 * h i p.2) ^ 2 ∂(ν.prod ν) < (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have hε : 0 < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨Kc, hKc⟩ := Metric.mem_closure_range_iff.mp
      (h_dense.closure_eq ▸ Set.mem_univ KLp) (1 / (2 * ((n : ℝ) + 1))) hε
    obtain ⟨⟨Kfin, hKfin_mem⟩, hKfin_dist⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        𝒜 h𝒜_sep Kc (1 / (2 * ((n : ℝ) + 1))) hε
    obtain ⟨k, g, h, hKfin_eq⟩ := h𝒜_form Kfin hKfin_mem
    refine ⟨k, g, h, ?_⟩
    let KcLp : Lp ℝ 2 (ν.prod ν) := ContinuousMap.toLp 2 (ν.prod ν) ℝ Kc
    let KfinLp : Lp ℝ 2 (ν.prod ν) := ContinuousMap.toLp 2 (ν.prod ν) ℝ Kfin
    have hKcLp_ae : (KcLp : D × D → ℝ) =ᵐ[ν.prod ν] fun p ↦ Kc p :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := ν.prod ν) (𝕜 := ℝ) Kc
    have hKfinLp_ae : (KfinLp : D × D → ℝ) =ᵐ[ν.prod ν] fun p ↦ Kfin p :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := ν.prod ν) (𝕜 := ℝ) Kfin
    have h_dist_Kfin : dist KcLp KfinLp < 1 / (2 * ((n : ℝ) + 1)) := by
      have h_sq : dist KcLp KfinLp ^ 2 ≤ dist Kc Kfin ^ 2 := by
        rw [dist_eq_norm]
        have h1 : (‖KcLp - KfinLp‖ ^ 2 : ℝ) = ⟪KcLp - KfinLp, KcLp - KfinLp⟫_ℝ :=
          (inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (KcLp - KfinLp)).symm
        rw [h1, MeasureTheory.L2.inner_def]
        have h_ae : (fun p ↦ ⟪(KcLp - KfinLp : Lp ℝ 2 (ν.prod ν)) p,
            (KcLp - KfinLp : Lp ℝ 2 (ν.prod ν)) p⟫_ℝ) =ᵐ[ν.prod ν]
            fun p ↦ (Kc p - Kfin p) ^ 2 := by
          filter_upwards [Lp.coeFn_sub KcLp KfinLp, hKcLp_ae, hKfinLp_ae] with p hp h1p h2p
          rw [hp, Pi.sub_apply, h1p, h2p]
          simp [sq]
        rw [integral_congr_ae h_ae]
        calc ∫ p, (Kc p - Kfin p) ^ 2 ∂(ν.prod ν)
            ≤ ∫ _, dist Kc Kfin ^ 2 ∂(ν.prod ν) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
                (integrable_const _) (ae_of_all _ fun p ↦ ?_)
              have hle : |Kc p - Kfin p| ≤ dist Kc Kfin := by
                simpa [Real.dist_eq] using
                  ContinuousMap.dist_apply_le_dist (f := Kc) (g := Kfin) p
              exact sq_le_sq' (by linarith [abs_le.mp hle]) (abs_le.mp hle).2
          _ = dist Kc Kfin ^ 2 := by simp
      have h_le : dist KcLp KfinLp ≤ dist Kc Kfin := by
        nlinarith [dist_nonneg (x := KcLp) (y := KfinLp), dist_nonneg (x := Kc) (y := Kfin)]
      have hKfin_dist' : dist Kc Kfin < 1 / (2 * ((n : ℝ) + 1)) := by
        rw [dist_comm, dist_eq_norm]
        exact hKfin_dist
      exact h_le.trans_lt hKfin_dist'
    have h_tri : dist KLp KfinLp < 1 / ((n : ℝ) + 1) := by
      calc dist KLp KfinLp ≤ dist KLp KcLp + dist KcLp KfinLp := dist_triangle _ _ _
        _ < 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) :=
            add_lt_add hKc h_dist_Kfin
        _ = 1 / ((n : ℝ) + 1) := by field_simp; ring
    have h_sq_eq : ∫ p, (K p - ∑ i, g i p.1 * h i p.2) ^ 2 ∂(ν.prod ν) = dist KLp KfinLp ^ 2 := by
      rw [dist_eq_norm]
      have h1 : (‖KLp - KfinLp‖ ^ 2 : ℝ) = ⟪KLp - KfinLp, KLp - KfinLp⟫_ℝ :=
        (inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (KLp - KfinLp)).symm
      rw [h1, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub KLp KfinLp, hKLp_ae, hKfinLp_ae] with p hp h1p h2p
      rw [hp, Pi.sub_apply, h1p, h2p, hKfin_eq p]
      simp [sq]
    rw [h_sq_eq]
    exact pow_lt_pow_left₀ h_tri (dist_nonneg) (by norm_num)
  choose k_seq g_seq h_seq hk_spec using h_approx
  let K_seq : ℕ → D × D → ℝ := fun n p ↦ ∑ i, g_seq n i p.1 * h_seq n i p.2
  have hK_seq_m : ∀ n, Measurable (K_seq n) := fun n ↦
    Finset.measurable_sum _ fun i _ ↦
      ((g_seq n i).continuous.comp continuous_fst).mul
        ((h_seq n i).continuous.comp continuous_snd) |>.measurable
  have hK_seq_b : ∀ n, ∃ M, ∀ p, |K_seq n p| ≤ M := fun n ↦
    ⟨∑ i, ‖g_seq n i‖ * ‖h_seq n i‖, fun p ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul ((g_seq n i).norm_coe_le_norm p.1) ((h_seq n i).norm_coe_le_norm p.2)
          (abs_nonneg _) (norm_nonneg _))⟩
  let F_seq : ℕ → (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) := fun n ↦
    kernelOp ν (K_seq n) (hK_seq_m n) (hK_seq_b n)
  have hF_tendsto : Tendsto F_seq atTop (𝓝 (kernelOp ν K hK_meas hK_bd)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ← neg_sub, norm_neg]
    have h_sub := kernelOp_sub ν K (K_seq n) hK_meas hK_bd (hK_seq_m n) (hK_seq_b n)
    have h_le_sq : ‖kernelOp ν K hK_meas hK_bd - F_seq n‖ ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [h_sub]
      exact (kernelOp_norm_le_hs ν _ _ _).trans_lt (hk_spec n)
    have h_lt_n : ‖kernelOp ν K hK_meas hK_bd - F_seq n‖ < 1 / ((n : ℝ) + 1) := by
      nlinarith [norm_nonneg (kernelOp ν K hK_meas hK_bd - F_seq n),
        show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
    have h_le_N : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    exact h_lt_n.trans_le h_le_N |>.trans hN
  exact isCompactOperator_of_tendsto hF_tendsto
    (Eventually.of_forall fun n ↦ isCompactOperator_finSum ν (g_seq n) (h_seq n))

lemma kernelOp_adjoint (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hK_meas : Measurable K) (hK_bd : ∃ M, ∀ p, |K p| ≤ M) :
    (kernelOp ν K hK_meas hK_bd).adjoint =
      kernelOp ν (fun p ↦ K (p.2, p.1)) (hK_meas.comp measurable_swap)
        ⟨hK_bd.choose, fun p ↦ hK_bd.choose_spec (p.2, p.1)⟩ := by
  ext1 g
  refine ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def]
  let K' : D × D → ℝ := fun p ↦ K (p.2, p.1)
  have hK'm : Measurable K' := hK_meas.comp measurable_swap
  have hK'b : ∃ M, ∀ p, |K' p| ≤ M := ⟨hK_bd.choose, fun p ↦ hK_bd.choose_spec (p.2, p.1)⟩
  have hL : (fun x ↦ ⟪(kernelOp ν K hK_meas hK_bd f : D → ℂ) x, (g : D → ℂ) x⟫_ℂ) =ᵐ[ν]
      fun x ↦ ∫ y, (K (x, y) : ℂ) * star (f y) * g x ∂ν := by
    filter_upwards [kernelOp_ae_eq ν K hK_meas hK_bd f] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, starRingEnd_apply]
    have hint : Integrable (fun y ↦ (K (x, y) : ℂ) * f y) ν := by
      refine ((Lp.memLp f).norm.integrable one_le_two |>.const_mul hK_bd.choose).mono' ?_ ?_
      · exact (Complex.continuous_ofReal.measurable.comp
          (hK_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable.mul
          (Lp.memLp f).aestronglyMeasurable
      · refine ae_of_all _ fun y ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hK_bd.choose_spec (x, y)) (norm_nonneg _)
    change (g : D → ℂ) x * starRingEnd ℂ (∫ y, (K (x, y) : ℂ) * f y ∂ν) = _
    rw [← integral_conj, ← integral_const_mul]
    congr 1; ext y; simp [mul_comm]
  have hR : (fun y ↦ ⟪(f : D → ℂ) y, (kernelOp ν K' hK'm hK'b g : D → ℂ) y⟫_ℂ) =ᵐ[ν]
      fun y ↦ ∫ x, (K (x, y) : ℂ) * star (f y) * g x ∂ν := by
    filter_upwards [kernelOp_ae_eq ν K' hK'm hK'b g] with y hy
    rw [hy]
    simp only [RCLike.inner_apply, starRingEnd_apply, K']
    rw [← integral_mul_const]
    congr 1; ext x; ring
  rw [integral_congr_ae hL, integral_congr_ae hR]
  have h_prod_int : Integrable (fun p : D × D ↦ (K (p.1, p.2) : ℂ) * star (f p.2) * g p.1)
      (ν.prod ν) := by
    have h_fg : Integrable (fun p : D × D ↦ ‖f p.2‖ * ‖g p.1‖) (ν.prod ν) := by
      have hf2 : Integrable (fun y ↦ ‖f y‖) ν := (Lp.memLp f).norm.integrable one_le_two
      have hg2 : Integrable (fun x ↦ ‖g x‖) ν := (Lp.memLp g).norm.integrable one_le_two
      exact hg2.mul_prod hf2 |>.congr (ae_of_all _ fun p ↦ mul_comm _ _)
    refine (h_fg.const_mul (max hK_bd.choose 0)).mono' ?_ ?_
    · exact (((Complex.continuous_ofReal.measurable.comp hK_meas).aestronglyMeasurable).mul
        ((Lp.memLp f).aestronglyMeasurable.comp_snd.star)).mul
        ((Lp.memLp g).aestronglyMeasurable.comp_fst)
    · refine ae_of_all _ fun p ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      have hK_le : |K (p.1, p.2)| ≤ max hK_bd.choose 0 :=
        (hK_bd.choose_spec (p.1, p.2)).trans (le_max_left _ _)
      calc |K (p.1, p.2)| * ‖f p.2‖ * ‖g p.1‖
          ≤ max hK_bd.choose 0 * ‖f p.2‖ * ‖g p.1‖ := by
            gcongr
        _ = max hK_bd.choose 0 * (‖f p.2‖ * ‖g p.1‖) := by ring
  exact integral_integral_swap h_prod_int

lemma kernelOp_comp (ν : Measure D) [IsProbabilityMeasure ν]
    (K₁ K₂ : D × D → ℝ) (h1m : Measurable K₁) (h1b : ∃ M, ∀ p, |K₁ p| ≤ M)
    (h2m : Measurable K₂) (h2b : ∃ M, ∀ p, |K₂ p| ≤ M) :
    let h12m : Measurable (fun p : D × D ↦ ∫ w, K₁ (p.1, w) * K₂ (w, p.2) ∂ν) :=
      ((h1m.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (h2m.comp (measurable_snd.prodMk measurable_fst.snd))
        |>.stronglyMeasurable.integral_prod_right'.measurable)
    let h12b : ∃ M, ∀ p : D × D, |∫ w, K₁ (p.1, w) * K₂ (w, p.2) ∂ν| ≤ M :=
      ⟨(max h1b.choose 0) * (max h2b.choose 0), fun p ↦ by
        calc |∫ w, K₁ (p.1, w) * K₂ (w, p.2) ∂ν|
            ≤ ∫ w, |K₁ (p.1, w) * K₂ (w, p.2)| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ _, max h1b.choose 0 * max h2b.choose 0 ∂ν := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (integrable_const _) (ae_of_all _ fun w ↦ ?_)
              dsimp only; rw [abs_mul]
              exact mul_le_mul ((h1b.choose_spec _).trans (le_max_left _ _))
                ((h2b.choose_spec _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
          _ = max h1b.choose 0 * max h2b.choose 0 := by simp⟩
    (kernelOp ν K₁ h1m h1b).comp (kernelOp ν K₂ h2m h2b) =
      kernelOp ν (fun p ↦ ∫ w, K₁ (p.1, w) * K₂ (w, p.2) ∂ν) h12m h12b := by
  intro h12m h12b
  ext1 f; ext1
  have h_ae1 := kernelOp_ae_eq ν K₁ h1m h1b (kernelOp ν K₂ h2m h2b f)
  have h_ae2 := kernelOp_ae_eq ν K₂ h2m h2b f
  have h_ae3 := kernelOp_ae_eq ν (fun p ↦ ∫ w, K₁ (p.1, w) * K₂ (w, p.2) ∂ν) h12m h12b f
  filter_upwards [h_ae1, h_ae3] with x hx1 hx3
  rw [ContinuousLinearMap.comp_apply, hx1, hx3]
  have h_int_w : (∫ w, (K₁ (x, w) : ℂ) * (kernelOp ν K₂ h2m h2b f : D → ℂ) w ∂ν) =
      ∫ w, (K₁ (x, w) : ℂ) * ∫ y, (K₂ (w, y) : ℂ) * f y ∂ν ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [h_ae2] with w hw
    rw [hw]
  rw [h_int_w]
  have h_prod_int : Integrable (fun p : D × D ↦ (K₁ (x, p.1) : ℂ) * ((K₂ (p.1, p.2) : ℂ) * f p.2))
      (ν.prod ν) := by
    have hf2 : Integrable (fun p : D × D ↦ ‖f p.2‖) (ν.prod ν) := by
      have : Integrable (fun y ↦ ‖f y‖) ν := (Lp.memLp f).norm.integrable one_le_two
      exact (integrable_const (1 : ℝ)).mul_prod this |>.congr (ae_of_all _ fun p ↦ one_mul _)
    refine (hf2.const_mul (max h1b.choose 0 * max h2b.choose 0)).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp
          (h1m.comp (measurable_const.prodMk measurable_fst))).aestronglyMeasurable).mul
        (((Complex.continuous_ofReal.measurable.comp h2m).aestronglyMeasurable).mul
          ((Lp.memLp f).aestronglyMeasurable.comp_snd))
    · refine ae_of_all _ fun p ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have h1 : |K₁ (x, p.1)| ≤ max h1b.choose 0 :=
        (h1b.choose_spec _).trans (le_max_left _ _)
      have h2 : |K₂ (p.1, p.2)| ≤ max h2b.choose 0 :=
        (h2b.choose_spec _).trans (le_max_left _ _)
      calc |K₁ (x, p.1)| * (|K₂ (p.1, p.2)| * ‖f p.2‖)
          ≤ max h1b.choose 0 * (max h2b.choose 0 * ‖f p.2‖) := by gcongr
        _ = max h1b.choose 0 * max h2b.choose 0 * ‖f p.2‖ := by ring
  have h_fub : (∫ w, ∫ y, (K₁ (x, w) : ℂ) * ((K₂ (w, y) : ℂ) * f y) ∂ν ∂ν) =
      ∫ y, ∫ w, (K₁ (x, w) : ℂ) * ((K₂ (w, y) : ℂ) * f y) ∂ν ∂ν :=
    integral_integral_swap h_prod_int
  have h_lhs : (∫ w, (K₁ (x, w) : ℂ) * ∫ y, (K₂ (w, y) : ℂ) * f y ∂ν ∂ν) =
      ∫ w, ∫ y, (K₁ (x, w) : ℂ) * ((K₂ (w, y) : ℂ) * f y) ∂ν ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
  rw [h_lhs, h_fub]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have h_int_K : Integrable (fun w ↦ K₁ (x, w) * K₂ (w, y)) ν :=
    Integrable.of_bound
      (((h1m.comp (measurable_const.prodMk measurable_id)).mul
        (h2m.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      (max h1b.choose 0 * max h2b.choose 0)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((h1b.choose_spec _).trans (le_max_left _ _))
          ((h2b.choose_spec _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
  have h_ofReal : ((∫ w, K₁ (x, w) * K₂ (w, y) ∂ν : ℝ) : ℂ) =
      ∫ w, ((K₁ (x, w) * K₂ (w, y) : ℝ) : ℂ) ∂ν :=
    (Complex.ofRealCLM.integral_comp_comm h_int_K).symm
  dsimp only
  rw [h_ofReal, ← integral_mul_const]
  congr 1; ext w; push_cast; ring

/- ### 2b. Spectral projections and measurable orthonormal sections -/

lemma re_inner_self_lp {ν : Measure D} [IsFiniteMeasure ν] (x : Lp ℂ 2 ν) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x)
  norm_cast at h

lemma kernelOp_selfAdjoint_nonneg (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∃ M, ∀ p, |K p| ≤ M) :
    let A := kernelOp ν K hKm hKb
    let T := A.adjoint.comp A
    IsCompactOperator T ∧ T.IsSymmetric ∧ (∀ f, 0 ≤ (⟪T f, f⟫_ℂ).re) := by
  intro A T
  refine ⟨(isCompactOperator_kernelOp ν K hKm hKb).clm_comp A.adjoint, ?_, ?_⟩
  · intro f g
    change ⟪A.adjoint (A f), g⟫_ℂ = ⟪f, A.adjoint (A g)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · intro f
    change 0 ≤ (⟪A.adjoint (A f), f⟫_ℂ).re
    rw [ContinuousLinearMap.adjoint_inner_left, re_inner_self_lp]
    exact sq_nonneg _

lemma bessel_orthonormal_le (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    {δ : ℝ} {k : ℕ} (v : Fin k → Lp ℂ 2 ν) (hv : Orthonormal ℂ v)
    (hvi : ∀ i, δ ≤ (⟪(kernelOp ν K hKm ⟨1, hKb⟩).adjoint (kernelOp ν K hKm ⟨1, hKb⟩ (v i)),
      v i⟫_ℂ).re) :
    (k : ℝ) * δ ≤ 1 := by
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  have h_le_sum : (k : ℝ) * δ ≤ ∑ i : Fin k, ‖A (v i)‖ ^ 2 := by
    calc (k : ℝ) * δ = ∑ _i : Fin k, δ := by simp
      _ ≤ ∑ i : Fin k, (⟪A.adjoint (A (v i)), v i⟫_ℂ).re := Finset.sum_le_sum fun i _ ↦ hvi i
      _ = ∑ i : Fin k, ‖A (v i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ContinuousLinearMap.adjoint_inner_left, re_inner_self_lp]
  have h_sum_int : ∑ i : Fin k, ‖A (v i)‖ ^ 2 =
      ∫ x, ∑ i : Fin k, ‖(A (v i) : D → ℂ) x‖ ^ 2 ∂ν := by
    have h_each : ∀ i : Fin k, ‖A (v i)‖ ^ 2 = ∫ x, ‖(A (v i) : D → ℂ) x‖ ^ 2 ∂ν :=
      fun i ↦ lp_norm_sq_eq (A (v i))
    simp_rw [h_each]
    rw [integral_finsetSum]
    intro i _
    exact (Lp.memLp (A (v i))).norm.integrable_sq
  have h_ae_pt : ∀ᵐ x ∂ν, ∑ i : Fin k, ‖(A (v i) : D → ℂ) x‖ ^ 2 ≤ 1 := by
    have h_all : ∀ᵐ x ∂ν, ∀ i : Fin k,
        (A (v i) : D → ℂ) x = ∫ y, (K (x, y) : ℂ) * (v i : D → ℂ) y ∂ν :=
      ae_all_iff.mpr fun i ↦ kernelOp_ae_eq ν K hKm ⟨1, hKb⟩ (v i)
    filter_upwards [h_all] with x hx
    let fx_fn : D → ℂ := fun y ↦ (K (x, y) : ℂ)
    have hfx_mem : MemLp fx_fn 2 ν :=
      MemLp.of_bound
        (Complex.continuous_ofReal.measurable.comp
          (hKm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        1 (ae_of_all _ fun y ↦ by
          dsimp only [fx_fn]
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hKb (x, y))
    let fx : Lp ℂ 2 ν := hfx_mem.toLp fx_fn
    have hfx_norm : ‖fx‖ ^ 2 ≤ 1 := by
      rw [lp_norm_sq_eq fx]
      have h_ae : (fun y ↦ ‖(fx : D → ℂ) y‖ ^ 2) =ᵐ[ν] fun y ↦ (K (x, y)) ^ 2 := by
        filter_upwards [MemLp.coeFn_toLp hfx_mem] with y hy
        dsimp only [fx]
        rw [hy]
        simp [fx_fn]
      rw [integral_congr_ae h_ae]
      calc ∫ y, (K (x, y)) ^ 2 ∂ν
          ≤ ∫ _, (1 : ℝ) ∂ν := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
              (integrable_const _) (ae_of_all _ fun y ↦ ?_)
            have := abs_le.mp (hKb (x, y))
            nlinarith
        _ = 1 := by simp
    have h_inner_eq : ∀ i : Fin k, ⟪fx, v i⟫_ℂ = (A (v i) : D → ℂ) x := by
      intro i
      rw [MeasureTheory.L2.inner_def]
      have h_ae : (fun y ↦ ⟪(fx : D → ℂ) y, (v i : D → ℂ) y⟫_ℂ) =ᵐ[ν]
          fun y ↦ (K (x, y) : ℂ) * (v i : D → ℂ) y := by
        filter_upwards [MemLp.coeFn_toLp hfx_mem] with y hy
        dsimp only [fx]
        rw [RCLike.inner_apply, hy]
        simp [fx_fn, mul_comm]
      rw [integral_congr_ae h_ae, hx i]
    have h_bess : ∑ i : Fin k, ‖⟪v i, fx⟫_ℂ‖ ^ 2 ≤ ‖fx‖ ^ 2 := by
      let p : Lp ℂ 2 ν := ∑ i : Fin k, ⟪v i, fx⟫_ℂ • v i
      have hp_norm : ‖p‖ ^ 2 = ∑ i : Fin k, ‖⟪v i, fx⟫_ℂ‖ ^ 2 := by
        rw [← re_inner_self_lp p]
        dsimp only [p]
        rw [sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.re_sum, Finset.sum_eq_single i]
        · rw [(orthonormal_iff_ite.mp hv) i i, ite_eq_left rfl, mul_one,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        · intro j _ hji
          rw [(orthonormal_iff_ite.mp hv) i j, ite_eq_right hji.symm, mul_zero, mul_zero,
            Complex.zero_re]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      have h_inner_fp : ⟪p, fx⟫_ℂ = (‖p‖ ^ 2 : ℂ) := by
        dsimp only [p]
        rw [sum_inner]
        simp_rw [inner_smul_left]
        rw [← Complex.ofReal_pow, hp_norm, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.conj_mul', Complex.ofReal_pow]
      have h_diff_nn : 0 ≤ (‖fx - p‖ ^ 2 : ℝ) := sq_nonneg _
      have h_diff_re : ‖fx - p‖ ^ 2 = ‖fx‖ ^ 2 - ‖p‖ ^ 2 := by
        rw [← re_inner_self_lp (fx - p), inner_sub_left, inner_sub_right, inner_sub_right]
        have hpf : ⟪fx, p⟫_ℂ = (‖p‖ ^ 2 : ℂ) := by
          rw [← inner_conj_symm, h_inner_fp]; simp
        rw [h_inner_fp, hpf]
        simp only [Complex.sub_re, re_inner_self_lp]
        norm_cast
        ring
      linarith
    calc ∑ i : Fin k, ‖(A (v i) : D → ℂ) x‖ ^ 2
        = ∑ i : Fin k, ‖⟪v i, fx⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← h_inner_eq i, ← inner_conj_symm, norm_conj]
      _ ≤ ‖fx‖ ^ 2 := h_bess
      _ ≤ 1 := hfx_norm
  have h_int_le : ∫ x, ∑ i : Fin k, ‖(A (v i) : D → ℂ) x‖ ^ 2 ∂ν ≤ 1 := by
    calc ∫ x, ∑ i : Fin k, ‖(A (v i) : D → ℂ) x‖ ^ 2 ∂ν
        ≤ ∫ _, (1 : ℝ) ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ Finset.sum_nonneg fun i _ ↦
            sq_nonneg _) (integrable_const _) h_ae_pt
      _ = 1 := by simp
  linarith

lemma bessel_eigenspace_finrank_le (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let A := kernelOp ν K hKm ⟨1, hKb⟩
    let T := A.adjoint.comp A
    let V : Submodule ℂ (Lp ℂ 2 ν) :=
      ⨆ (r : ℝ) (_ : δ ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
    FiniteDimensional ℂ V ∧ (Module.finrank ℂ V : ℝ) * δ ≤ 1 := by
  intro A T V
  have hT_symm : T.IsSymmetric := (kernelOp_selfAdjoint_nonneg ν K hKm ⟨1, hKb⟩).2.1
  have hV_rep : ∀ w ∈ V, ∃ (s : Finset ℝ) (f : ℝ → Lp ℂ 2 ν),
      (∀ r ∈ s, δ ≤ r ∧ f r ∈ Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)) ∧
      w = ∑ r ∈ s, f r := by
    intro w hw
    induction hw using Submodule.iSup_induction' with
    | mem r w hrw =>
      by_cases hr : δ ≤ r
      · have h_eq : (⨆ (_ : δ ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)) =
            Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ) := by
          simp [hr]
        rw [h_eq] at hrw
        exact ⟨{r}, fun _ ↦ w, fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact ⟨hr, hrw⟩,
          by simp⟩
      · have h_eq : (⨆ (_ : δ ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)) =
            ⊥ := by
          simp [hr]
        rw [h_eq, Submodule.mem_bot] at hrw
        exact ⟨∅, fun _ ↦ 0, fun _ hx ↦ (Finset.notMem_empty _ hx).elim, by simp [hrw]⟩
    | zero => exact ⟨∅, fun _ ↦ 0, fun _ hx ↦ (Finset.notMem_empty _ hx).elim, by simp⟩
    | add x y _ _ hx hy =>
      classical
      obtain ⟨sx, fx, hfx, rfl⟩ := hx
      obtain ⟨sy, fy, hfy, rfl⟩ := hy
      refine ⟨sx ∪ sy, fun r ↦ (if r ∈ sx then fx r else 0) + (if r ∈ sy then fy r else 0),
        fun r hr ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hr with hrx | hry
        · have hx' := hfx r hrx
          refine ⟨hx'.1, ?_⟩
          dsimp only
          rw [ite_eq_left hrx]
          by_cases hry' : r ∈ sy
          · rw [ite_eq_left hry']; exact Submodule.add_mem _ hx'.2 (hfy r hry').2
          · rw [ite_eq_right hry', add_zero]; exact hx'.2
        · have hy' := hfy r hry
          refine ⟨hy'.1, ?_⟩
          dsimp only
          rw [ite_eq_left hry]
          by_cases hrx' : r ∈ sx
          · rw [ite_eq_left hrx']; exact Submodule.add_mem _ (hfx r hrx').2 hy'.2
          · rw [ite_eq_right hrx', zero_add]; exact hy'.2
      · rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext r; simp) fun r _ ↦ rfl
        · rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext r; simp) fun r _ ↦ rfl
  have hV_lower : ∀ w ∈ V, δ * ‖w‖ ^ 2 ≤ (⟪T w, w⟫_ℂ).re := by
    intro w hw
    obtain ⟨s, f, hf, rfl⟩ := hV_rep w hw
    have h_orth : ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≠ r₂ → ⟪f r₁, f r₂⟫_ℂ = 0 := by
      intro r₁ hr₁ r₂ hr₂ hne
      have h1 : (r₁ : ℂ) ≠ (r₂ : ℂ) := Complex.ofReal_injective.ne hne
      exact hT_symm.orthogonalFamily_eigenspaces h1 ⟨f r₁, (hf r₁ hr₁).2⟩ ⟨f r₂, (hf r₂ hr₂).2⟩
    have h_norm_sq : ‖∑ r ∈ s, f r‖ ^ 2 = ∑ r ∈ s, ‖f r‖ ^ 2 := by
      rw [← re_inner_self_lp (∑ r ∈ s, f r), sum_inner]
      simp_rw [inner_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
      rw [Complex.re_sum, Finset.sum_eq_single r₁]
      · exact re_inner_self_lp (f r₁)
      · intro r₂ hr₂ hne
        rw [h_orth r₁ hr₁ r₂ hr₂ hne.symm, Complex.zero_re]
      · intro h; exact (h hr₁).elim
    have h_T_inner : (⟪T (∑ r ∈ s, f r), ∑ r ∈ s, f r⟫_ℂ).re = ∑ r ∈ s, r * ‖f r‖ ^ 2 := by
      rw [map_sum, sum_inner]
      simp_rw [inner_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
      rw [Complex.re_sum, Finset.sum_eq_single r₁]
      · have h_eig : T (f r₁) = (r₁ : ℂ) • f r₁ :=
          Module.End.mem_eigenspace_iff.mp (hf r₁ hr₁).2
        rw [h_eig, inner_smul_left]
        simp only [Complex.conj_ofReal, Complex.re_ofReal_mul, re_inner_self_lp]
      · intro r₂ hr₂ hne
        have h_eig : T (f r₁) = (r₁ : ℂ) • f r₁ :=
          Module.End.mem_eigenspace_iff.mp (hf r₁ hr₁).2
        rw [h_eig, inner_smul_left, h_orth r₁ hr₁ r₂ hr₂ hne.symm, mul_zero, Complex.zero_re]
      · intro h; exact (h hr₁).elim
    rw [h_norm_sq, h_T_inner, Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right (hf r hr).1 (sq_nonneg _)
  have hV_fin : FiniteDimensional ℂ V := by
    by_contra h_nfin
    have h_orth_ex : ∀ k : ℕ, ∃ u : Fin k → V, Orthonormal ℂ (fun i ↦ (u i : Lp ℂ 2 ν)) := by
      intro k
      induction k with
      | zero => exact ⟨Fin.elim0, by rw [orthonormal_iff_ite]; intro i; exact i.elim0⟩
      | succ k ih =>
        obtain ⟨u, hu⟩ := ih
        let W : Submodule ℂ (Lp ℂ 2 ν) := Submodule.span ℂ (Set.range fun i ↦ (u i : Lp ℂ 2 ν))
        have hW_fin : FiniteDimensional ℂ W :=
          FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
        have hW_le : W ≤ V := Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (u i).2
        have h_ne : ∃ x ∈ V, x ∉ W := by
          by_contra h_all
          push Not at h_all
          have hVW : V ≤ W := fun x hx ↦ h_all x hx
          have h_eq : V = W := le_antisymm hVW hW_le
          exact h_nfin (by rw [h_eq]; exact hW_fin)
        obtain ⟨x, hxV, hxW⟩ := h_ne
        let p : Lp ℂ 2 ν := ∑ i : Fin k, ⟪(u i : Lp ℂ 2 ν), x⟫_ℂ • (u i : Lp ℂ 2 ν)
        have hpW : p ∈ W := Submodule.sum_mem W fun i _ ↦
          Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
        have hpV : p ∈ V := hW_le hpW
        let x' : Lp ℂ 2 ν := x - p
        have hx'V : x' ∈ V := V.sub_mem hxV hpV
        have hx'ne : x' ≠ 0 := fun h0 ↦ hxW (by
          have : x = p := sub_eq_zero.mp h0
          rwa [this])
        have hx'orth : ∀ i : Fin k, ⟪(u i : Lp ℂ 2 ν), x'⟫_ℂ = 0 := fun i ↦ by
          dsimp only [x', p]
          rw [inner_sub_right, inner_sum]
          simp_rw [inner_smul_right]
          rw [Finset.sum_eq_single i]
          · rw [(orthonormal_iff_ite.mp hu) i i, ite_eq_left rfl, mul_one, sub_self]
          · intro j _ hji
            rw [(orthonormal_iff_ite.mp hu) i j, ite_eq_right hji.symm, mul_zero]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        let c : ℂ := (‖x'‖⁻¹ : ℝ)
        let x'' : V := ⟨c • x', V.smul_mem c hx'V⟩
        have hx''_norm : ‖(x'' : Lp ℂ 2 ν)‖ = 1 := by
          simp [x'', c, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx'ne)]
        refine ⟨Fin.cons x'' u, ?_⟩
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [Fin.cons_zero, ite_eq_left rfl, inner_self_eq_norm_sq_to_K, hx''_norm]; simp
        · rw [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero _).symm, ← inner_conj_symm]
          have h0 : ⟪(u j' : Lp ℂ 2 ν), (x'' : Lp ℂ 2 ν)⟫_ℂ = 0 := by
            change ⟪(u j' : Lp ℂ 2 ν), c • x'⟫_ℂ = 0
            rw [inner_smul_right, hx'orth j', mul_zero]
          rw [h0, map_zero]
        · rw [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero _)]
          change ⟪(u i' : Lp ℂ 2 ν), c • x'⟫_ℂ = 0
          rw [inner_smul_right, hx'orth i', mul_zero]
        · simpa [Fin.cons_succ] using (orthonormal_iff_ite.mp hu) i' j'
    let k : ℕ := Nat.floor (1 / δ) + 1
    obtain ⟨u, hu_emb⟩ := h_orth_ex k
    have hk_le := bessel_orthonormal_le ν K hKm hKb _ hu_emb fun i ↦ by
      have hi := hV_lower (u i : Lp ℂ 2 ν) (u i).2
      have h_norm1 : ‖(u i : Lp ℂ 2 ν)‖ = 1 := hu_emb.1 i
      simpa [h_norm1, T, A] using hi
    have hk_gt : 1 < (k : ℝ) * δ := by
      have h1 : 1 / δ < (k : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (1 / δ)
      exact (div_lt_iff₀ hδ).mp h1
    linarith
  refine ⟨hV_fin, ?_⟩
  let b := stdOrthonormalBasis ℂ V
  have hb_orth : Orthonormal ℂ (fun i : Fin (Module.finrank ℂ V) ↦ (b i : Lp ℂ 2 ν)) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  exact bessel_orthonormal_le ν K hKm hKb _ hb_orth fun i ↦ by
    have hi := hV_lower (b i : Lp ℂ 2 ν) (b i).2
    have h_norm1 : ‖(b i : Lp ℂ 2 ν)‖ = 1 := b.orthonormal.1 i
    simpa [h_norm1, T, A] using hi

lemma kernelOp_t_eigenvalue_bounds (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue
      (((kernelOp ν K hKm ⟨1, hKb⟩).adjoint.comp (kernelOp ν K hKm ⟨1, hKb⟩) :
        Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) : Module.End ℂ (Lp ℂ 2 ν)) μ) :
    ∃ r : ℝ, μ = (r : ℂ) ∧ 0 ≤ r ∧ r ≤ 1 := by
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  let T := A.adjoint.comp A
  obtain ⟨hT_comp, hT_symm, hT_nn⟩ := kernelOp_selfAdjoint_nonneg ν K hKm ⟨1, hKb⟩
  have h_conj : starRingEnd ℂ μ = μ := hT_symm.conj_eigenvalue_eq_self hμ
  obtain ⟨r, hr_eq⟩ := Complex.conj_eq_iff_real.mp h_conj
  refine ⟨r, hr_eq, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have hv_ne : v ≠ 0 := hv.2
    have hv_eq : T v = (r : ℂ) • v := by
      change (A.adjoint.comp A) v = (r : ℂ) • v
      simpa [hr_eq, A] using Module.End.HasEigenvector.apply_eq_smul hv
    have h_re : 0 ≤ r * ‖v‖ ^ 2 := by
      have h1 := hT_nn v
      rw [hv_eq, inner_smul_left] at h1
      simp only [Complex.conj_ofReal, Complex.re_ofReal_mul, re_inner_self_lp] at h1
      exact h1
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    exact nonneg_of_mul_nonneg_left h_re hv_pos
  · obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have hv_ne : v ≠ 0 := hv.2
    have hv_eq : T v = (r : ℂ) • v := by
      change (A.adjoint.comp A) v = (r : ℂ) • v
      simpa [hr_eq, A] using Module.End.HasEigenvector.apply_eq_smul hv
    have hA_norm : ‖A‖ ≤ 1 := by
      have h1 : ‖A‖ ^ 2 ≤ 1 := by
        calc ‖A‖ ^ 2 ≤ ∫ p, (K p) ^ 2 ∂(ν.prod ν) := kernelOp_norm_le_hs ν K hKm ⟨1, hKb⟩
          _ ≤ ∫ _, (1 : ℝ) ∂(ν.prod ν) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
                (integrable_const _) (ae_of_all _ fun p ↦ ?_)
              have := abs_le.mp (hKb p)
              nlinarith
          _ = 1 := by simp
      nlinarith [norm_nonneg A]
    have hT_norm : ‖T‖ ≤ 1 := by
      calc ‖T‖ ≤ ‖A.adjoint‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖A‖ * ‖A‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ 1 * 1 := mul_le_mul hA_norm hA_norm (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have h_le : ‖T v‖ ≤ 1 * ‖v‖ := (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT_norm
      (norm_nonneg v))
    rw [hv_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h_le
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    exact (le_abs_self r).trans (le_of_mul_le_mul_right h_le hv_pos)

lemma eigenspace_cutoff_approx (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    {a b ε : ℝ} (ha : 0 < a) (hab : a < b) (hε : 0 ≤ ε)
    (hV_eq : (⨆ (r : ℝ) (_ : a ≤ r),
        Module.End.eigenspace (((kernelOp ν K hKm ⟨1, hKb⟩).adjoint.comp
          (kernelOp ν K hKm ⟨1, hKb⟩) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
          Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)) =
      (⨆ (r : ℝ) (_ : b ≤ r),
        Module.End.eigenspace (((kernelOp ν K hKm ⟨1, hKb⟩).adjoint.comp
          (kernelOp ν K hKm ⟨1, hKb⟩) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
          Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)))
    (P : Polynomial ℝ)
    (hP_lo : ∀ t ∈ Set.Icc (0 : ℝ) a, |P.eval t| ≤ ε)
    (hP_hi : ∀ t ∈ Set.Icc b 1, |P.eval t - 1| ≤ ε) :
    let A := kernelOp ν K hKm ⟨1, hKb⟩
    let T := A.adjoint.comp A
    let V : Submodule ℂ (Lp ℂ 2 ν) :=
      ⨆ (r : ℝ) (_ : b ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
    have : FiniteDimensional ℂ V := (bessel_eigenspace_finrank_le ν K hKm hKb (ha.trans hab)).1
    have : CompleteSpace V := FiniteDimensional.complete ℂ V
    haveI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
    let Q : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := V.starProjection
    ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T P - Q‖ ≤ ε := by
  intro A T V _ _ Q
  have : FiniteDimensional ℂ V := (bessel_eigenspace_finrank_le ν K hKm hKb (ha.trans hab)).1
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  obtain ⟨hT_comp, hT_symm, _⟩ := kernelOp_selfAdjoint_nonneg ν K hKm ⟨1, hKb⟩
  let PT : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
    Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T P
  let D_op : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := PT - Q
  have hPT_eig : ∀ (r : ℝ) (v : Lp ℂ 2 ν),
      v ∈ Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ) →
      PT v = ((P.eval r : ℝ) : ℂ) • v := by
    intro r v hv
    have hv_eq : T v = (r : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
    have h_pow : ∀ k : ℕ, (T ^ k) v = ((r ^ k : ℝ) : ℂ) • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
        change (T ^ k) (T v) = _
        rw [hv_eq, map_smul, ih, smul_smul]
        push_cast; ring_nf
    dsimp only [PT]
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have h_eval : (∑ x ∈ P.support, algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (P.coeff x) * T ^ x) v =
        ∑ x ∈ P.support, (P.coeff x : ℝ) • ((T ^ x) v) := by
      simp [sum_apply, Algebra.algebraMap_eq_smul_one]
    rw [h_eval]
    have h_sum_smul : ∑ x ∈ P.support, P.coeff x • (T ^ x) v =
        ∑ x ∈ P.support, ((P.coeff x * r ^ x : ℝ) : ℂ) • v := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h_pow k, ← algebraMap_smul ℂ (P.coeff k), smul_smul]
      simp only [Complex.coe_algebraMap]
      push_cast; ring_nf
    rw [h_sum_smul, ← Finset.sum_smul, ← Complex.ofReal_sum]
    congr 2
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hQ_eig : ∀ (r : ℝ) (v : Lp ℂ 2 ν),
      v ∈ Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ) →
      (b ≤ r → Q v = v) ∧ (r < b → Q v = 0) := by
    intro r v hv
    constructor
    · intro hbr
      have hvV : v ∈ V := Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hbr hv)
      exact Submodule.starProjection_eq_self_iff.mpr hvV
    · intro hrb
      have h_orth_V : ∀ w ∈ V, ⟪w, v⟫_ℂ = 0 := by
        intro w hw
        induction hw using Submodule.iSup_induction' with
        | mem r' w' hw' =>
          by_cases hr' : b ≤ r'
          · have h_eq : (⨆ (_ : b ≤ r'), Module.End.eigenspace
                (T : Module.End ℂ (Lp ℂ 2 ν)) (r' : ℂ)) =
                Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r' : ℂ) := by simp [hr']
            rw [h_eq] at hw'
            have hne : (r' : ℂ) ≠ (r : ℂ) := Complex.ofReal_injective.ne (by linarith)
            exact hT_symm.orthogonalFamily_eigenspaces hne ⟨w', hw'⟩ ⟨v, hv⟩
          · have h_eq : (⨆ (_ : b ≤ r'), Module.End.eigenspace
                (T : Module.End ℂ (Lp ℂ 2 ν)) (r' : ℂ)) = ⊥ := by simp [hr']
            rw [h_eq, Submodule.mem_bot] at hw'
            simp [hw']
        | zero => simp
        | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      have hQv_mem : Q v ∈ V := V.starProjection_apply_mem v
      have h_sub_orth : ⟪Q v, v - Q v⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp (V.starProjection_inner_eq_zero v (Q v) hQv_mem)
      have h_eq0 : ⟪Q v, Q v⟫_ℂ = 0 := by
        have h1 : ⟪Q v, v⟫_ℂ = 0 := h_orth_V (Q v) hQv_mem
        rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at h_sub_orth
        exact h_sub_orth
      have h_norm0 : ‖Q v‖ ^ 2 = 0 := by
        rw [← re_inner_self_lp (Q v), h_eq0, Complex.zero_re]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm0)
  have hD_eig : ∀ (μ : ℂ) (v : Lp ℂ 2 ν),
      v ∈ Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) μ →
      ‖D_op v‖ ≤ ε * ‖v‖ ∧ D_op v ∈ Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) μ := by
    intro μ v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hμ : Module.End.HasEigenvalue (T : Module.End ℂ (Lp ℂ 2 ν)) μ :=
        Module.End.hasEigenvalue_iff.mpr (by
          intro hbot
          rw [hbot, Submodule.mem_bot] at hv
          exact hv0 hv)
      obtain ⟨r, rfl, hr0, hr1⟩ := kernelOp_t_eigenvalue_bounds ν K hKm hKb hμ
      by_cases hbr : b ≤ r
      · have hPT := hPT_eig r v hv
        have hQ := (hQ_eig r v hv).1 hbr
        have hD : D_op v = ((P.eval r - 1 : ℝ) : ℂ) • v := by
          dsimp only [D_op]
          rw [sub_apply, hPT, hQ]
          conv_lhs => rhs; rw [← one_smul ℂ v]
          rw [← sub_smul]
          push_cast; rfl
        rw [hD]
        refine ⟨?_, Submodule.smul_mem _ _ hv⟩
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hP_hi r ⟨hbr, hr1⟩) (norm_nonneg v)
      · rw [not_le] at hbr
        have hra : r ≤ a := by
          by_contra hra'
          rw [not_le] at hra'
          have hvVa : v ∈ ⨆ (r' : ℝ) (_ : a ≤ r'),
              Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r' : ℂ) :=
            Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hra'.le hv)
          rw [hV_eq] at hvVa
          have hQ1 : Q v = v := Submodule.starProjection_eq_self_iff.mpr hvVa
          have hQ0 : Q v = 0 := (hQ_eig r v hv).2 hbr
          exact hv0 (hQ1.symm.trans hQ0)
        have hPT := hPT_eig r v hv
        have hQ := (hQ_eig r v hv).2 hbr
        have hD : D_op v = ((P.eval r : ℝ) : ℂ) • v := by
          dsimp only [D_op]
          rw [sub_apply, hPT, hQ, sub_zero]
        rw [hD]
        refine ⟨?_, Submodule.smul_mem _ _ hv⟩
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hP_lo r ⟨hr0, hra⟩) (norm_nonneg v)
  have hD_span : ∀ w ∈ ⨆ μ, Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) μ,
      ‖D_op w‖ ≤ ε * ‖w‖ := by
    intro w hw
    have hw_rep : ∃ (s : Finset ℂ) (f : ℂ → Lp ℂ 2 ν),
        (∀ μ ∈ s, f μ ∈ Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) μ) ∧
        w = ∑ μ ∈ s, f μ := by
      induction hw using Submodule.iSup_induction' with
      | mem μ w' hw' =>
        exact ⟨{μ}, fun _ ↦ w', fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hw', by simp⟩
      | zero => exact ⟨∅, fun _ ↦ 0, fun _ hx ↦ (Finset.notMem_empty _ hx).elim, by simp⟩
      | add x y _ _ hx hy =>
        classical
        obtain ⟨sx, fx, hfx, rfl⟩ := hx
        obtain ⟨sy, fy, hfy, rfl⟩ := hy
        refine ⟨sx ∪ sy, fun μ ↦ (if μ ∈ sx then fx μ else 0) + (if μ ∈ sy then fy μ else 0),
          fun μ hμ ↦ ?_, ?_⟩
        · rcases Finset.mem_union.mp hμ with hmx | hmy
          · dsimp only; rw [ite_eq_left hmx]
            by_cases hmy' : μ ∈ sy
            · rw [ite_eq_left hmy']; exact Submodule.add_mem _ (hfx μ hmx) (hfy μ hmy')
            · rw [ite_eq_right hmy', add_zero]; exact hfx μ hmx
          · dsimp only; rw [ite_eq_left hmy]
            by_cases hmx' : μ ∈ sx
            · rw [ite_eq_left hmx']; exact Submodule.add_mem _ (hfx μ hmx') (hfy μ hmy)
            · rw [ite_eq_right hmx', zero_add]; exact hfy μ hmy
        · rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext μ; simp) fun _ _ ↦ rfl
          · rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext μ; simp) fun _ _ ↦ rfl
    obtain ⟨s, f, hf, rfl⟩ := hw_rep
    have h_sq_w : ‖∑ μ ∈ s, f μ‖ ^ 2 = ∑ μ ∈ s, ‖f μ‖ ^ 2 := by
      rw [← re_inner_self_lp (∑ μ ∈ s, f μ), sum_inner]
      simp_rw [inner_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun μ₁ hμ₁ ↦ ?_
      rw [Complex.re_sum, Finset.sum_eq_single μ₁]
      · exact re_inner_self_lp (f μ₁)
      · intro μ₂ hμ₂ hne
        have h_orth := hT_symm.orthogonalFamily_eigenspaces hne.symm
          ⟨f μ₁, hf μ₁ hμ₁⟩ ⟨f μ₂, hf μ₂ hμ₂⟩
        simp only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype] at h_orth
        rw [h_orth, Complex.zero_re]
      · intro h; exact (h hμ₁).elim
    have h_sq_Dw : ‖D_op (∑ μ ∈ s, f μ)‖ ^ 2 = ∑ μ ∈ s, ‖D_op (f μ)‖ ^ 2 := by
      rw [map_sum, ← re_inner_self_lp (∑ μ ∈ s, D_op (f μ)), sum_inner]
      simp_rw [inner_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun μ₁ hμ₁ ↦ ?_
      rw [Complex.re_sum, Finset.sum_eq_single μ₁]
      · exact re_inner_self_lp (D_op (f μ₁))
      · intro μ₂ hμ₂ hne
        have h_orth := hT_symm.orthogonalFamily_eigenspaces hne.symm
          ⟨D_op (f μ₁), (hD_eig μ₁ (f μ₁) (hf μ₁ hμ₁)).2⟩
          ⟨D_op (f μ₂), (hD_eig μ₂ (f μ₂) (hf μ₂ hμ₂)).2⟩
        simp only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype] at h_orth
        rw [h_orth, Complex.zero_re]
      · intro h; exact (h hμ₁).elim
    have h_le_sq : ‖D_op (∑ μ ∈ s, f μ)‖ ^ 2 ≤ (ε * ‖∑ μ ∈ s, f μ‖) ^ 2 := by
      rw [h_sq_Dw, mul_pow, h_sq_w, Finset.mul_sum]
      refine Finset.sum_le_sum fun μ hμ ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD_eig μ (f μ) (hf μ hμ)).1 2
    nlinarith [norm_nonneg (D_op (∑ μ ∈ s, f μ)), mul_nonneg hε (norm_nonneg (∑ μ ∈ s, f μ))]
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x ↦ ?_
  let S : Submodule ℂ (Lp ℂ 2 ν) := ⨆ μ, Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) μ
  have hS_orth : Sᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT_comp hT_symm
  have hS_dense : Dense (S : Set (Lp ℂ 2 ν)) := by
    let S_cl : ClosedSubmodule ℂ (Lp ℂ 2 ν) := ⟨S.topologicalClosure, S.isClosed_topologicalClosure⟩
    have hS_cl_orth : (S_cl : Submodule ℂ (Lp ℂ 2 ν))ᗮ = ⊥ := by
      ext x
      simp only [Submodule.mem_orthogonal, Submodule.mem_bot]
      constructor
      · intro hx
        have hxS : x ∈ Sᗮ := fun y hy ↦ hx y (S.le_topologicalClosure hy)
        rwa [hS_orth, Submodule.mem_bot] at hxS
      · intro hx y _
        rw [hx, inner_zero_right]
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true, ← Submodule.topologicalClosure_coe]
    have : CompleteSpace (S_cl : Submodule ℂ (Lp ℂ 2 ν)) :=
      S.isClosed_topologicalClosure.completeSpace_coe
    have : (S_cl : Submodule ℂ (Lp ℂ 2 ν)).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace (S_cl : Submodule ℂ (Lp ℂ 2 ν))
    obtain ⟨w, hw, z, hz, rfl⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := (S_cl : Submodule ℂ (Lp ℂ 2 ν))) x
    rw [hS_cl_orth, Submodule.mem_bot] at hz
    rw [hz, add_zero]
    exact hw
  obtain ⟨seq, hseq_mem, hseq_tendsto⟩ :=
    mem_closure_iff_seq_limit.mp (hS_dense x)
  have h_lim_le : Tendsto (fun n ↦ ‖D_op (seq n)‖) atTop (𝓝 ‖D_op x‖) :=
    (D_op.continuous.norm.tendsto x).comp hseq_tendsto
  have h_lim_rhs : Tendsto (fun n ↦ ε * ‖seq n‖) atTop (𝓝 (ε * ‖x‖)) :=
    ((continuous_const.mul continuous_norm).tendsto x).comp hseq_tendsto
  exact le_of_tendsto_of_tendsto h_lim_le h_lim_rhs
    (Eventually.of_forall fun n ↦ hD_span (seq n) (hseq_mem n))

lemma exists_cutoff_poly {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b ≤ 1) (n : ℕ) :
    ∃ P : Polynomial ℝ, P.eval 0 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) a, |P.eval t| ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ t ∈ Set.Icc b 1, |P.eval t - 1| ≤ 1 / ((n : ℝ) + 1)) := by
  let s : Set ℝ := Set.Icc 0 1
  have hs_comp : IsCompact s := isCompact_Icc
  let φ : C(s, ℝ) :=
    ⟨fun t ↦ max 0 (min 1 ((t.1 - a) / (b - a))),
      continuous_const.max (continuous_const.min
        ((continuous_subtype_val.sub continuous_const).div_const _))⟩
  have hφ_mem : φ ∈ closure ((polynomialFunctions s : Subalgebra ℝ C(s, ℝ)) : Set C(s, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure s]
    trivial
  have hε : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  rw [Metric.mem_closure_iff] at hφ_mem
  obtain ⟨q, hq_mem, hq_dist⟩ := hφ_mem (1 / (2 * ((n : ℝ) + 1))) hε
  rw [dist_comm] at hq_dist
  obtain ⟨Q, _, rfl⟩ := hq_mem
  let P : Polynomial ℝ := Q - Polynomial.C (Q.eval 0)
  have h0_mem : (0 : ℝ) ∈ s := ⟨le_rfl, zero_le_one⟩
  have hφ0 : φ ⟨0, h0_mem⟩ = 0 := by
    have hle : (0 - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp only [φ, ContinuousMap.coe_mk]
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have hQ0 : |Q.eval 0| < 1 / (2 * ((n : ℝ) + 1)) := by
    have hle := ContinuousMap.dist_apply_le_dist
      (f := Polynomial.toContinuousMapOnAlgHom s Q) (g := φ) ⟨0, h0_mem⟩
    have hlt : |Q.eval 0 - φ ⟨0, h0_mem⟩| < 1 / (2 * ((n : ℝ) + 1)) := by
      simpa [Real.dist_eq] using hle.trans_lt hq_dist
    rwa [hφ0, sub_zero] at hlt
  refine ⟨P, by simp [P], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_mem : t ∈ s := ⟨ht.1, ht.2.trans (hab.le.trans hb1)⟩
    have hφt : φ ⟨t, ht_mem⟩ = 0 := by
      have hle : (t - a) / (b - a) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith)
      simp only [φ, ContinuousMap.coe_mk]
      rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
    have hle := ContinuousMap.dist_apply_le_dist
      (f := Polynomial.toContinuousMapOnAlgHom s Q) (g := φ) ⟨t, ht_mem⟩
    have hQt : |Q.eval t| < 1 / (2 * ((n : ℝ) + 1)) := by
      have hlt : |Q.eval t - φ ⟨t, ht_mem⟩| < 1 / (2 * ((n : ℝ) + 1)) := by
        simpa [Real.dist_eq] using hle.trans_lt hq_dist
      rwa [hφt, sub_zero] at hlt
    calc |P.eval t| = |Q.eval t - Q.eval 0| := by simp [P]
      _ ≤ |Q.eval t| + |Q.eval 0| := abs_sub _ _
      _ ≤ 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_le_add hQt.le hQ0.le
      _ = 1 / ((n : ℝ) + 1) := by field_simp; ring
  · have ht_mem : t ∈ s := ⟨(ha.trans hab).le.trans ht.1, ht.2⟩
    have hφt : φ ⟨t, ht_mem⟩ = 1 := by
      have hge : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith [ht.1])
      simp [φ, min_eq_left hge]
    have hle := ContinuousMap.dist_apply_le_dist
      (f := Polynomial.toContinuousMapOnAlgHom s Q) (g := φ) ⟨t, ht_mem⟩
    have hQt : |Q.eval t - 1| < 1 / (2 * ((n : ℝ) + 1)) := by
      have hlt : |Q.eval t - φ ⟨t, ht_mem⟩| < 1 / (2 * ((n : ℝ) + 1)) := by
        simpa [Real.dist_eq] using hle.trans_lt hq_dist
      rwa [hφt] at hlt
    calc |P.eval t - 1| = |(Q.eval t - 1) - Q.eval 0| := by simp [P]; ring_nf
      _ ≤ |Q.eval t - 1| + |Q.eval 0| := abs_sub _ _
      _ ≤ 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_le_add hQt.le hQ0.le
      _ = 1 / ((n : ℝ) + 1) := by field_simp; ring

lemma kernelOp_congr (ν : Measure D) [IsProbabilityMeasure ν]
    {K₁ K₂ : D × D → ℝ} (h_eq : ∀ p, K₁ p = K₂ p)
    (h1m : Measurable K₁) (h1b : ∃ M, ∀ p, |K₁ p| ≤ M)
    (h2m : Measurable K₂) (h2b : ∃ M, ∀ p, |K₂ p| ≤ M) :
    kernelOp ν K₁ h1m h1b = kernelOp ν K₂ h2m h2b := by
  ext1 f; ext1
  filter_upwards [kernelOp_ae_eq ν K₁ h1m h1b f, kernelOp_ae_eq ν K₂ h2m h2b f] with x hx1 hx2
  rw [hx1, hx2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [h_eq (x, y)]

lemma kernelOp_add (ν : Measure D) [IsProbabilityMeasure ν]
    (K₁ K₂ : D × D → ℝ) (h1m : Measurable K₁) (h1b : ∃ M, ∀ p, |K₁ p| ≤ M)
    (h2m : Measurable K₂) (h2b : ∃ M, ∀ p, |K₂ p| ≤ M) :
    let h12m : Measurable (fun p ↦ K₁ p + K₂ p) := h1m.add h2m
    let h12b : ∃ M, ∀ p, |K₁ p + K₂ p| ≤ M :=
      ⟨h1b.choose + h2b.choose, fun p ↦ (abs_add_le _ _).trans
        (add_le_add (h1b.choose_spec p) (h2b.choose_spec p))⟩
    kernelOp ν K₁ h1m h1b + kernelOp ν K₂ h2m h2b =
      kernelOp ν (fun p ↦ K₁ p + K₂ p) h12m h12b := by
  intro h12m h12b
  ext1 f; ext1
  have h1 := kernelOp_ae_eq ν K₁ h1m h1b f
  have h2 := kernelOp_ae_eq ν K₂ h2m h2b f
  have h12 := kernelOp_ae_eq ν (fun p ↦ K₁ p + K₂ p) h12m h12b f
  have h_add := Lp.coeFn_add (kernelOp ν K₁ h1m h1b f) (kernelOp ν K₂ h2m h2b f)
  filter_upwards [h1, h2, h12, h_add] with x hx1 hx2 hx12 hxa
  rw [add_apply, hxa, Pi.add_apply, hx1, hx2, hx12]
  have hi1 : Integrable (fun y ↦ (K₁ (x, y) : ℂ) * f y) ν := by
    refine ((Lp.memLp f).norm.integrable one_le_two |>.const_mul (max h1b.choose 0)).mono'
      (((Complex.continuous_ofReal.measurable.comp
        (h1m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mul
        (Lp.memLp f).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((h1b.choose_spec (x, y)).trans (le_max_left _ _))
      (norm_nonneg _)
  have hi2 : Integrable (fun y ↦ (K₂ (x, y) : ℂ) * f y) ν := by
    refine ((Lp.memLp f).norm.integrable one_le_two |>.const_mul (max h2b.choose 0)).mono'
      (((Complex.continuous_ofReal.measurable.comp
        (h2m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mul
        (Lp.memLp f).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((h2b.choose_spec (x, y)).trans (le_max_left _ _))
      (norm_nonneg _)
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  push_cast; ring

lemma kernelOp_smul (ν : Measure D) [IsProbabilityMeasure ν] (c : ℝ)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∃ M, ∀ p, |K p| ≤ M) :
    let hcm : Measurable (fun p ↦ c * K p) := measurable_const.mul hKm
    let hcb : ∃ M, ∀ p, |c * K p| ≤ M :=
      ⟨|c| * hKb.choose, fun p ↦ (abs_mul c (K p)).le.trans
        (mul_le_mul_of_nonneg_left (hKb.choose_spec p) (abs_nonneg c))⟩
    c • kernelOp ν K hKm hKb = kernelOp ν (fun p ↦ c * K p) hcm hcb := by
  intro hcm hcb
  ext1 f; ext1
  have h1 := kernelOp_ae_eq ν K hKm hKb f
  have hc := kernelOp_ae_eq ν (fun p ↦ c * K p) hcm hcb f
  have h_sm := Lp.coeFn_smul c (kernelOp ν K hKm hKb f)
  filter_upwards [h1, hc, h_sm] with x hx1 hxc hxs
  rw [smul_apply, hxs, Pi.smul_apply, hx1, hxc]
  rw [← algebraMap_smul ℂ c, smul_eq_mul, Complex.coe_algebraMap, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  push_cast; ring

noncomputable def K_T_fn (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (z : D) (p : D × D) : ℝ :=
  ∫ w, K (w, p.1) * K (w, p.2) ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)

lemma K_T_fn_measurable (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) :
    Measurable (fun q : D × (D × D) ↦ K_T_fn μ Y K q.1 q.2) := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let η : ProbabilityTheory.Kernel (D × (D × D)) D :=
    κ.comap Prod.fst (measurable_fst.mono le_rfl Y.le)
  have hF : StronglyMeasurable
      (fun p : (D × (D × D)) × D ↦ K (p.2, p.1.2.1) * K (p.2, p.1.2.2)) :=
    ((hKm.comp (measurable_snd.prodMk measurable_fst.snd.fst)).mul
      (hKm.comp (measurable_snd.prodMk measurable_fst.snd.snd))).stronglyMeasurable
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := η) hF).measurable

lemma K_T_fn_bound (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKb : ∀ p, |K p| ≤ 1) (z : D) (p : D × D) :
    |K_T_fn μ Y K z p| ≤ 1 := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  dsimp only [K_T_fn]
  calc |∫ w, K (w, p.1) * K (w, p.2) ∂(κ z)|
      ≤ ∫ w, |K (w, p.1) * K (w, p.2)| ∂(κ z) := abs_integral_le_integral_abs
    _ ≤ ∫ _, (1 : ℝ) ∂(κ z) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
          (ae_of_all _ fun w ↦ by
            dsimp only; rw [abs_mul]
            exact (mul_le_mul (hKb _) (hKb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    _ = 1 := by simp

lemma kernelOp_K_T_fn (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1) (z : D) :
    have hzm : Measurable (K_T_fn μ Y K z) :=
      (K_T_fn_measurable μ Y K hKm).comp
        (Measurable.prodMk (measurable_const (a := z)) measurable_id)
    let A := kernelOp (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) K hKm ⟨1, hKb⟩
    kernelOp (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)
      (K_T_fn μ Y K z) hzm ⟨1, K_T_fn_bound μ Y K hKb z⟩ = A.adjoint.comp A := by
  intro hzm A
  rw [kernelOp_adjoint, kernelOp_comp]
  exact kernelOp_congr _ (fun _ ↦ rfl) _ _ _ _

lemma K_T_fn_smul_ae (μ : Measure D) [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K)
    (hK_inv : ∀ u : KAlg, ∀ p : D × D, K (u • p.1, u • p.2) = K p) (u : KAlg) :
    ∀ᵐ z ∂μ, ∀ p : D × D, K_T_fn μ Y K (u • z) (u • p.1, u • p.2) = K_T_fn μ Y K z p := by
  filter_upwards [condExpKernel_smul_ae hmp Y u] with z hz p
  dsimp only [K_T_fn]
  rw [← hz, integral_map (continuous_const_smul u).aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [hK_inv u (w, p.1), hK_inv u (w, p.2)]
  · exact ((hKm.comp (measurable_id.prodMk measurable_const)).mul
      (hKm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable

noncomputable def K_pow1_fn (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) : ℕ → D → D × D → ℝ
  | 0 => K_T_fn μ Y K
  | n + 1 => fun z p ↦
      ∫ w, K_pow1_fn μ Y K n z (p.1, w) * K_T_fn μ Y K z (w, p.2)
        ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)

lemma K_pow1_fn_measurable (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (n : ℕ) :
    Measurable (fun q : D × (D × D) ↦ K_pow1_fn μ Y K n q.1 q.2) := by
  induction n with
  | zero => exact K_T_fn_measurable μ Y K hKm
  | succ n ih =>
    let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
    let η : ProbabilityTheory.Kernel (D × (D × D)) D :=
      κ.comap Prod.fst (measurable_fst.mono le_rfl Y.le)
    have hKT := K_T_fn_measurable μ Y K hKm
    have hF : StronglyMeasurable (fun p : (D × (D × D)) × D ↦
        K_pow1_fn μ Y K n p.1.1 (p.1.2.1, p.2) * K_T_fn μ Y K p.1.1 (p.2, p.1.2.2)) := by
      have hm1 : Measurable (fun p : (D × (D × D)) × D ↦
          K_pow1_fn μ Y K n p.1.1 (p.1.2.1, p.2)) :=
        ih.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
      have hm2 : Measurable (fun p : (D × (D × D)) × D ↦
          K_T_fn μ Y K p.1.1 (p.2, p.1.2.2)) :=
        hKT.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd))
      exact (hm1.mul hm2).stronglyMeasurable
    exact (StronglyMeasurable.integral_kernel_prod_right' (κ := η) hF).measurable

lemma K_pow1_fn_bound (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKb : ∀ p, |K p| ≤ 1) (n : ℕ) (z : D) (p : D × D) :
    |K_pow1_fn μ Y K n z p| ≤ 1 := by
  induction n generalizing p with
  | zero => exact K_T_fn_bound μ Y K hKb z p
  | succ n ih =>
    let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
    dsimp only [K_pow1_fn]
    calc |∫ w, K_pow1_fn μ Y K n z (p.1, w) * K_T_fn μ Y K z (w, p.2) ∂(κ z)|
        ≤ ∫ w, |K_pow1_fn μ Y K n z (p.1, w) * K_T_fn μ Y K z (w, p.2)| ∂(κ z) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _, (1 : ℝ) ∂(κ z) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun w ↦ by
              dsimp only; rw [abs_mul]
              exact (mul_le_mul (ih _) (K_T_fn_bound μ Y K hKb z _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      _ = 1 := by simp

lemma kernelOp_K_pow1_fn (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1) (n : ℕ) (z : D) :
    have hzm : Measurable (K_pow1_fn μ Y K n z) :=
      (K_pow1_fn_measurable μ Y K hKm n).comp
        (Measurable.prodMk (measurable_const (a := z)) measurable_id)
    let A := kernelOp (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) K hKm ⟨1, hKb⟩
    kernelOp (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)
      (K_pow1_fn μ Y K n z) hzm ⟨1, K_pow1_fn_bound μ Y K hKb n z⟩ =
      (A.adjoint.comp A) ^ (n + 1) := by
  induction n with
  | zero =>
    intro hzm A
    have h0 := kernelOp_K_T_fn μ Y K hKm hKb z
    dsimp only at h0
    rw [pow_one, ← h0]
    exact kernelOp_congr _ (fun _ ↦ rfl) _ _ _ _
  | succ n ih =>
    intro hzm A
    have h1 := ih
    dsimp only at h1
    rw [pow_succ, ContinuousLinearMap.mul_def, ← h1, ← kernelOp_K_T_fn μ Y K hKm hKb z,
      kernelOp_comp]
    exact kernelOp_congr _ (fun _ ↦ rfl) _ _ _ _

lemma K_pow1_fn_smul_ae (μ : Measure D) [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K)
    (hK_inv : ∀ u : KAlg, ∀ p : D × D, K (u • p.1, u • p.2) = K p) (n : ℕ) (u : KAlg) :
    ∀ᵐ z ∂μ, ∀ p : D × D,
      K_pow1_fn μ Y K n (u • z) (u • p.1, u • p.2) = K_pow1_fn μ Y K n z p := by
  induction n with
  | zero => exact K_T_fn_smul_ae μ hmp Y K hKm hK_inv u
  | succ n ih =>
    filter_upwards [ih, K_T_fn_smul_ae μ hmp Y K hKm hK_inv u,
      condExpKernel_smul_ae hmp Y u] with z hzn hzT hzk p
    dsimp only [K_pow1_fn]
    rw [← hzk, integral_map (continuous_const_smul u).aemeasurable]
    · refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only
      rw [hzn (p.1, w), hzT (w, p.2)]
    · have hm1 : Measurable (fun w ↦ K_pow1_fn μ Y K n (u • z) (u • p.1, w)) :=
        (K_pow1_fn_measurable μ Y K hKm n).comp
          (Measurable.prodMk (measurable_const (a := u • z))
            (Measurable.prodMk (measurable_const (a := u • p.1)) measurable_id))
      have hm2 : Measurable (fun w ↦ K_T_fn μ Y K (u • z) (w, u • p.2)) :=
        (K_T_fn_measurable μ Y K hKm).comp
          (Measurable.prodMk (measurable_const (a := u • z))
            (Measurable.prodMk measurable_id (measurable_const (a := u • p.2))))
      exact (hm1.mul hm2).aestronglyMeasurable

noncomputable def K_poly_fn (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (P : Polynomial ℝ) (z : D) (p : D × D) : ℝ :=
  ∑ n ∈ Finset.range P.natDegree, P.coeff (n + 1) * K_pow1_fn μ Y K n z p

lemma K_poly_fn_measurable (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (P : Polynomial ℝ) :
    Measurable (fun q : D × (D × D) ↦ K_poly_fn μ Y K P q.1 q.2) :=
  Finset.measurable_sum _ fun n _ ↦
    measurable_const.mul (K_pow1_fn_measurable μ Y K hKm n)

lemma K_poly_fn_bound (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKb : ∀ p, |K p| ≤ 1) (P : Polynomial ℝ) (z : D) (p : D × D) :
    |K_poly_fn μ Y K P z p| ≤ ∑ n ∈ Finset.range P.natDegree, |P.coeff (n + 1)| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (K_pow1_fn_bound μ Y K hKb n z p)

lemma K_poly_fn_smul_ae (μ : Measure D) [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K)
    (hK_inv : ∀ u : KAlg, ∀ p : D × D, K (u • p.1, u • p.2) = K p)
    (P : Polynomial ℝ) (u : KAlg) :
    ∀ᵐ z ∂μ, ∀ p : D × D,
      K_poly_fn μ Y K P (u • z) (u • p.1, u • p.2) = K_poly_fn μ Y K P z p := by
  have h_all : ∀ n ∈ Finset.range P.natDegree, ∀ᵐ z ∂μ, ∀ p : D × D,
      K_pow1_fn μ Y K n (u • z) (u • p.1, u • p.2) = K_pow1_fn μ Y K n z p :=
    fun n _ ↦ K_pow1_fn_smul_ae μ hmp Y K hKm hK_inv n u
  have h_all' : ∀ᵐ z ∂μ, ∀ n ∈ Finset.range P.natDegree, ∀ p : D × D,
      K_pow1_fn μ Y K n (u • z) (u • p.1, u • p.2) = K_pow1_fn μ Y K n z p :=
    (ae_ball_iff (Finset.range P.natDegree).countable_toSet).mpr h_all
  filter_upwards [h_all'] with z hz p
  dsimp only [K_poly_fn]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hz n hn p]

lemma eval₂_poly_zero_eq_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (P : Polynomial ℝ) (hP0 : P.eval 0 = 0) :
    Polynomial.eval₂ (algebraMap ℝ (H →L[ℂ] H)) T P =
      ∑ n ∈ Finset.range P.natDegree, P.coeff (n + 1) • T ^ (n + 1) := by
  rw [Polynomial.eval₂_eq_sum_range]
  have hc0 : P.coeff 0 = 0 := Polynomial.coeff_zero_eq_eval_zero P ▸ hP0
  rw [Finset.sum_range_succ', hc0, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

lemma kernelOp_K_poly_fn (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (P : Polynomial ℝ) (hP0 : P.eval 0 = 0) (z : D) :
    have hzm : Measurable (K_poly_fn μ Y K P z) :=
      (K_poly_fn_measurable μ Y K hKm P).comp
        (Measurable.prodMk (measurable_const (a := z)) measurable_id)
    let A := kernelOp (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) K hKm ⟨1, hKb⟩
    kernelOp (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)
      (K_poly_fn μ Y K P z) hzm ⟨_, K_poly_fn_bound μ Y K hKb P z⟩ =
      Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 _ →L[ℂ] Lp ℂ 2 _)) (A.adjoint.comp A) P := by
  intro hzm A
  let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
  let T := A.adjoint.comp A
  have h_sum_op : ∀ (s : Finset ℕ),
      ∃ (hm : Measurable (fun p ↦ ∑ n ∈ s, P.coeff (n + 1) * K_pow1_fn μ Y K n z p))
        (hb : ∃ M, ∀ p, |∑ n ∈ s, P.coeff (n + 1) * K_pow1_fn μ Y K n z p| ≤ M),
      kernelOp ν (fun p ↦ ∑ n ∈ s, P.coeff (n + 1) * K_pow1_fn μ Y K n z p) hm hb =
        ∑ n ∈ s, P.coeff (n + 1) • T ^ (n + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨measurable_const, ⟨0, fun _ ↦ by simp⟩, ?_⟩
      ext1 f; ext1
      have h0 := kernelOp_ae_eq ν (fun _ ↦ (0 : ℝ)) measurable_const ⟨0, fun _ ↦ by simp⟩ f
      filter_upwards [h0] with x hx
      simp [hx]
    | @insert a s has ih =>
      obtain ⟨hms, hbs, ih_eq⟩ := ih
      have hma : Measurable (fun p ↦ P.coeff (a + 1) * K_pow1_fn μ Y K a z p) :=
        measurable_const.mul ((K_pow1_fn_measurable μ Y K hKm a).comp
          (Measurable.prodMk (measurable_const (a := z)) measurable_id))
      have hba : ∃ M, ∀ p, |P.coeff (a + 1) * K_pow1_fn μ Y K a z p| ≤ M :=
        ⟨|P.coeff (a + 1)|, fun p ↦ (abs_mul _ _).le.trans
          (mul_le_of_le_one_right (abs_nonneg _) (K_pow1_fn_bound μ Y K hKb a z p))⟩
      have ha_op : kernelOp ν (fun p ↦ P.coeff (a + 1) * K_pow1_fn μ Y K a z p) hma hba =
          P.coeff (a + 1) • T ^ (a + 1) := by
        have h_pow : kernelOp ν (K_pow1_fn μ Y K a z)
            ((K_pow1_fn_measurable μ Y K hKm a).comp
              (Measurable.prodMk (measurable_const (a := z)) measurable_id))
            ⟨1, K_pow1_fn_bound μ Y K hKb a z⟩ = T ^ (a + 1) :=
          kernelOp_K_pow1_fn μ Y K hKm hKb a z
        have h_sm := kernelOp_smul ν (P.coeff (a + 1)) (K_pow1_fn μ Y K a z)
          ((K_pow1_fn_measurable μ Y K hKm a).comp
            (Measurable.prodMk (measurable_const (a := z)) measurable_id))
          ⟨1, K_pow1_fn_bound μ Y K hKb a z⟩
        rw [← h_pow, h_sm]
      have hm_ins : Measurable (fun p ↦ ∑ n ∈ insert a s, P.coeff (n + 1) * K_pow1_fn μ Y K n z p) :=
        Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
          ((K_pow1_fn_measurable μ Y K hKm n).comp
            (Measurable.prodMk (measurable_const (a := z)) measurable_id))
      have hb_ins : ∃ M, ∀ p, |∑ n ∈ insert a s, P.coeff (n + 1) * K_pow1_fn μ Y K n z p| ≤ M :=
        ⟨hba.choose + hbs.choose, fun p ↦ by
          rw [Finset.sum_insert has]
          exact (abs_add_le _ _).trans (add_le_add (hba.choose_spec p) (hbs.choose_spec p))⟩
      refine ⟨hm_ins, hb_ins, ?_⟩
      have h_op_add := kernelOp_add ν _ _ hma hba hms hbs
      have h_ins_eq := kernelOp_congr ν (fun p ↦ Finset.sum_insert has) hm_ins hb_ins
        (hma.add hms) ⟨hba.choose + hbs.choose, fun p ↦ (abs_add_le _ _).trans
          (add_le_add (hba.choose_spec p) (hbs.choose_spec p))⟩
      rw [h_ins_eq, ← h_op_add, ha_op, ih_eq, Finset.sum_insert has]
  obtain ⟨hms, hbs, h_eq_s⟩ := h_sum_op (Finset.range P.natDegree)
  have h_coe : kernelOp ν (K_poly_fn μ Y K P z) hzm ⟨_, K_poly_fn_bound μ Y K hKb P z⟩ =
      kernelOp ν (fun p ↦ ∑ n ∈ Finset.range P.natDegree,
        P.coeff (n + 1) * K_pow1_fn μ Y K n z p) hms hbs :=
    kernelOp_congr ν (fun _ ↦ rfl) _ _ _ _
  rw [h_coe, h_eq_s]
  exact (eval₂_poly_zero_eq_sum T P hP0).symm

lemma kernelOp_t_ne_zero_of_integral_sq_pos (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (hpos : 0 < ∫ p, (K p) ^ 2 ∂(ν.prod ν)) :
    let A := kernelOp ν K hKm ⟨1, hKb⟩
    A.adjoint.comp A ≠ 0 := by
  intro A hT0
  have hA0 : A = 0 := by
    ext1 f
    have h_sq : ‖A f‖ ^ 2 = 0 := by
      have h1 : (‖A f‖ ^ 2 : ℝ) = (⟪A f, A f⟫_ℂ).re := (re_inner_self_lp (A f)).symm
      rw [h1, ← ContinuousLinearMap.adjoint_inner_left]
      change (⟪(A.adjoint.comp A) f, f⟫_ℂ).re = 0
      rw [hT0]
      simp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_sq)
  let 𝒜 : Subalgebra ℝ C(D × D, ℝ) :=
    Algebra.adjoin ℝ
      ((Set.range fun f : C(D, ℝ) ↦ f.comp ContinuousMap.fst) ∪
        (Set.range fun f : C(D, ℝ) ↦ f.comp ContinuousMap.snd))
  have h𝒜_sep : 𝒜.SeparatesPoints := by
    intro p q hpq
    have h_coord : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra h
      push Not at h
      exact hpq (Prod.ext h.1 h.2)
    rcases h_coord with h1 | h2
    · obtain ⟨a, ha⟩ : ∃ a : EAlg, ψ a p.1 ≠ ψ a q.1 := by
        by_contra h; push Not at h; exact h1 (by ext a; exact h a)
      have h_re_im : (ψ a p.1).re ≠ (ψ a q.1).re ∨ (ψ a p.1).im ≠ (ψ a q.1).im := by
        by_contra h; push Not at h; exact ha (Complex.ext h.1 h.2)
      rcases h_re_im with hre | him
      · let f : C(D, ℝ) := ⟨fun d ↦ (ψ a d).re, Complex.continuous_re.comp (ψ a).continuous⟩
        exact ⟨⇑(f.comp ContinuousMap.fst), ⟨f.comp ContinuousMap.fst, SetLike.mem_coe.mpr
          (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range.mpr ⟨f, rfl⟩))), rfl⟩, hre⟩
      · let f : C(D, ℝ) := ⟨fun d ↦ (ψ a d).im, Complex.continuous_im.comp (ψ a).continuous⟩
        exact ⟨⇑(f.comp ContinuousMap.fst), ⟨f.comp ContinuousMap.fst, SetLike.mem_coe.mpr
          (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range.mpr ⟨f, rfl⟩))), rfl⟩, him⟩
    · obtain ⟨a, ha⟩ : ∃ a : EAlg, ψ a p.2 ≠ ψ a q.2 := by
        by_contra h; push Not at h; exact h2 (by ext a; exact h a)
      have h_re_im : (ψ a p.2).re ≠ (ψ a q.2).re ∨ (ψ a p.2).im ≠ (ψ a q.2).im := by
        by_contra h; push Not at h; exact ha (Complex.ext h.1 h.2)
      rcases h_re_im with hre | him
      · let f : C(D, ℝ) := ⟨fun d ↦ (ψ a d).re, Complex.continuous_re.comp (ψ a).continuous⟩
        exact ⟨⇑(f.comp ContinuousMap.snd), ⟨f.comp ContinuousMap.snd, SetLike.mem_coe.mpr
          (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range.mpr ⟨f, rfl⟩))), rfl⟩, hre⟩
      · let f : C(D, ℝ) := ⟨fun d ↦ (ψ a d).im, Complex.continuous_im.comp (ψ a).continuous⟩
        exact ⟨⇑(f.comp ContinuousMap.snd), ⟨f.comp ContinuousMap.snd, SetLike.mem_coe.mpr
          (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range.mpr ⟨f, rfl⟩))), rfl⟩, him⟩
  have h𝒜_form : ∀ F ∈ 𝒜, ∃ (k : ℕ) (g h : Fin k → C(D, ℝ)),
      ∀ p : D × D, F p = ∑ i, g i p.1 * h i p.2 := by
    intro F hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨g, rfl⟩ | ⟨h, rfl⟩
      · exact ⟨1, fun _ ↦ g, fun _ ↦ 1, fun p ↦ by simp⟩
      · exact ⟨1, fun _ ↦ 1, fun _ ↦ h, fun p ↦ by simp⟩
    | algebraMap r =>
      exact ⟨1, fun _ ↦ ContinuousMap.const D r, fun _ ↦ 1, fun p ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k₁, g₁, h₁, hx_eq⟩ := hx
      obtain ⟨k₂, g₂, h₂, hy_eq⟩ := hy
      refine ⟨k₁ + k₂, Fin.append g₁ g₂, Fin.append h₁ h₂, fun p ↦ ?_⟩
      simp only [ContinuousMap.add_apply, hx_eq p, hy_eq p, Fin.sum_univ_add,
        Fin.append_left, Fin.append_right]
    | mul x y _ _ hx hy =>
      obtain ⟨k₁, g₁, h₁, hx_eq⟩ := hx
      obtain ⟨k₂, g₂, h₂, hy_eq⟩ := hy
      let e := finProdFinEquiv (m := k₁) (n := k₂)
      refine ⟨k₁ * k₂, fun m ↦ g₁ (e.symm m).1 * g₂ (e.symm m).2,
        fun m ↦ h₁ (e.symm m).1 * h₂ (e.symm m).2, fun p ↦ ?_⟩
      simp only [ContinuousMap.mul_apply, hx_eq p, hy_eq p, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        rw [← Fintype.sum_prod_type (f := fun q : Fin k₁ × Fin k₂ ↦
          (g₁ q.1) p.1 * (h₁ q.1) p.2 * ((g₂ q.2) p.1 * (h₂ q.2) p.2))]
      refine (Fintype.sum_equiv e.symm _ _ fun m ↦ ?_).symm
      ring
  have h_orth : ∀ (g h : C(D, ℝ)), ∫ p, K p * (g p.1 * h p.2) ∂(ν.prod ν) = 0 := by
    intro g h
    let gLp : Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ ⟨fun d ↦ (g d : ℂ),
      Complex.continuous_ofReal.comp g.continuous⟩
    let hLp : Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ ⟨fun d ↦ (h d : ℂ),
      Complex.continuous_ofReal.comp h.continuous⟩
    have hg_ae : (gLp : D → ℂ) =ᵐ[ν] fun d ↦ (g d : ℂ) :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) _
    have hh_ae : (hLp : D → ℂ) =ᵐ[ν] fun d ↦ (h d : ℂ) :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) _
    have h_inner0 : ⟪gLp, A hLp⟫_ℂ = 0 := by rw [hA0]; simp
    rw [MeasureTheory.L2.inner_def] at h_inner0
    have h_ae_A := kernelOp_ae_eq ν K hKm ⟨1, hKb⟩ hLp
    have h_eq1 : (fun x ↦ ⟪(gLp : D → ℂ) x, (A hLp : D → ℂ) x⟫_ℂ) =ᵐ[ν]
        fun x ↦ (g x : ℂ) * ∫ y, (K (x, y) : ℂ) * (h y : ℂ) ∂ν := by
      filter_upwards [hg_ae, h_ae_A] with x hxg hxA
      rw [hxg, hxA, RCLike.inner_apply]
      simp only [Complex.conj_ofReal]
      rw [mul_comm (g x : ℂ)]
      congr 1
      exact integral_congr_ae (hh_ae.mono fun y hyh ↦ by dsimp only; rw [hyh])
    rw [integral_congr_ae h_eq1] at h_inner0
    have h_prod_int : Integrable (fun p : D × D ↦ (g p.1 : ℂ) * ((K p : ℂ) * (h p.2 : ℂ)))
        (ν.prod ν) := by
      refine Integrable.of_bound ?_ (‖g‖ * ‖h‖) (ae_of_all _ fun p ↦ ?_)
      · exact (((Complex.continuous_ofReal.comp g.continuous).measurable.comp
            measurable_fst).mul
          ((Complex.continuous_ofReal.measurable.comp hKm).mul
            ((Complex.continuous_ofReal.comp h.continuous).measurable.comp
              measurable_snd))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |g p.1| * (|K p| * |h p.2|)
            ≤ ‖g‖ * (1 * ‖h‖) := by
              gcongr
              · exact g.norm_coe_le_norm p.1
              · exact hKb p
              · exact h.norm_coe_le_norm p.2
          _ = ‖g‖ * ‖h‖ := by ring
    have h_int_eq : (∫ x, (g x : ℂ) * ∫ y, (K (x, y) : ℂ) * (h y : ℂ) ∂ν ∂ν) =
        ∫ p, (g p.1 : ℂ) * ((K p : ℂ) * (h p.2 : ℂ)) ∂(ν.prod ν) := by
      rw [MeasureTheory.integral_prod _ h_prod_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_const_mul]
    rw [h_int_eq] at h_inner0
    have h_re := congrArg Complex.re h_inner0
    have h_ofReal : (∫ p, (g p.1 : ℂ) * ((K p : ℂ) * (h p.2 : ℂ)) ∂(ν.prod ν)) =
        ((∫ p, K p * (g p.1 * h p.2) ∂(ν.prod ν) : ℝ) : ℂ) := by
      have h_int_r : Integrable (fun p : D × D ↦ K p * (g p.1 * h p.2)) (ν.prod ν) := by
        refine Integrable.of_bound
          ((hKm.mul ((g.continuous.measurable.comp measurable_fst).mul
            (h.continuous.measurable.comp measurable_snd))).aestronglyMeasurable)
          (‖g‖ * ‖h‖) (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |K p| * (|g p.1| * |h p.2|)
            ≤ 1 * (‖g‖ * ‖h‖) := by
              gcongr; exact hKb p; exact g.norm_coe_le_norm _; exact h.norm_coe_le_norm _
          _ = ‖g‖ * ‖h‖ := one_mul _
      have h_eq_c : (fun p : D × D ↦ (g p.1 : ℂ) * ((K p : ℂ) * (h p.2 : ℂ))) =
          fun p ↦ Complex.ofRealCLM (K p * (g p.1 * h p.2)) := by
        ext p; dsimp only [Complex.ofRealCLM_apply]; push_cast; ring
      rw [h_eq_c]
      exact Complex.ofRealCLM.integral_comp_comm h_int_r
    rw [h_ofReal, Complex.ofReal_re, Complex.zero_re] at h_re
    exact h_re
  have h_orth_𝒜 : ∀ F ∈ 𝒜, ∫ p, K p * F p ∂(ν.prod ν) = 0 := by
    intro F hF
    obtain ⟨k, g, h, hF_eq⟩ := h𝒜_form F hF
    have h_eq : (fun p : D × D ↦ K p * F p) = fun p ↦ ∑ i, K p * (g i p.1 * h i p.2) := by
      ext p; rw [hF_eq p, Finset.mul_sum]
    rw [h_eq, MeasureTheory.integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ ↦ h_orth (g i) (h i)
    · intro i _
      refine Integrable.of_bound ?_ (‖g i‖ * ‖h i‖) (ae_of_all _ fun p ↦ ?_)
      · exact (hKm.mul ((g i).continuous.measurable.comp measurable_fst |>.mul
          ((h i).continuous.measurable.comp measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |K p| * (|g i p.1| * |h i p.2|)
            ≤ 1 * (‖g i‖ * ‖h i‖) := by
              gcongr
              · exact hKb p
              · exact (g i).norm_coe_le_norm p.1
              · exact (h i).norm_coe_le_norm p.2
          _ = ‖g i‖ * ‖h i‖ := one_mul _
  let KLp : Lp ℝ 2 (ν.prod ν) :=
    (MemLp.of_bound hKm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by simpa using hKb p)).toLp K
  have hKLp_ae : (KLp : D × D → ℝ) =ᵐ[ν.prod ν] K := MemLp.coeFn_toLp _
  have h_dense := ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (ν.prod ν) ℝ (by norm_num)
  have h_zero : ∫ p, (K p) ^ 2 ∂(ν.prod ν) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hδ : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    obtain ⟨Kc, hKc⟩ := Metric.mem_closure_range_iff.mp
      (h_dense.closure_eq ▸ Set.mem_univ KLp) (min (ε / 2) 1 / 2) (half_pos hδ)
    obtain ⟨⟨F, hF_mem⟩, hF_dist⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        𝒜 h𝒜_sep Kc (min (ε / 2) 1 / 2) (half_pos hδ)
    let KcLp : Lp ℝ 2 (ν.prod ν) := ContinuousMap.toLp 2 (ν.prod ν) ℝ Kc
    let FLp : Lp ℝ 2 (ν.prod ν) := ContinuousMap.toLp 2 (ν.prod ν) ℝ F
    have hKcLp_ae : (KcLp : D × D → ℝ) =ᵐ[ν.prod ν] fun p ↦ Kc p :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := ν.prod ν) (𝕜 := ℝ) Kc
    have hFLp_ae : (FLp : D × D → ℝ) =ᵐ[ν.prod ν] fun p ↦ F p :=
      ContinuousMap.coeFn_toLp (p := 2) (μ := ν.prod ν) (𝕜 := ℝ) F
    have h_dist_F : dist KcLp FLp ≤ dist Kc F := by
      have h_sq : dist KcLp FLp ^ 2 ≤ dist Kc F ^ 2 := by
        rw [dist_eq_norm]
        have h1 : (‖KcLp - FLp‖ ^ 2 : ℝ) = ⟪KcLp - FLp, KcLp - FLp⟫_ℝ :=
          (inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (KcLp - FLp)).symm
        rw [h1, MeasureTheory.L2.inner_def]
        have h_ae : (fun p ↦ ⟪(KcLp - FLp : Lp ℝ 2 (ν.prod ν)) p,
            (KcLp - FLp : Lp ℝ 2 (ν.prod ν)) p⟫_ℝ) =ᵐ[ν.prod ν]
            fun p ↦ (Kc p - F p) ^ 2 := by
          filter_upwards [Lp.coeFn_sub KcLp FLp, hKcLp_ae, hFLp_ae] with p hp h1p h2p
          rw [hp, Pi.sub_apply, h1p, h2p]; simp [sq]
        rw [integral_congr_ae h_ae]
        calc ∫ p, (Kc p - F p) ^ 2 ∂(ν.prod ν)
            ≤ ∫ _, dist Kc F ^ 2 ∂(ν.prod ν) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
                (integrable_const _) (ae_of_all _ fun p ↦ ?_)
              have hle : |Kc p - F p| ≤ dist Kc F := by
                simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := Kc) (g := F) p
              exact sq_le_sq' (by linarith [abs_le.mp hle]) (abs_le.mp hle).2
          _ = dist Kc F ^ 2 := by simp
      nlinarith [dist_nonneg (x := KcLp) (y := FLp), dist_nonneg (x := Kc) (y := F)]
    have hF_dist' : dist Kc F < min (ε / 2) 1 / 2 := by
      rw [dist_comm, dist_eq_norm]; exact hF_dist
    have h_tri : dist KLp FLp < min (ε / 2) 1 := by
      calc dist KLp FLp ≤ dist KLp KcLp + dist KcLp FLp := dist_triangle _ _ _
        _ < min (ε / 2) 1 / 2 + min (ε / 2) 1 / 2 := add_lt_add hKc (h_dist_F.trans_lt hF_dist')
        _ = min (ε / 2) 1 := add_halves _
    have h_diff_sq : ∫ p, (K p - F p) ^ 2 ∂(ν.prod ν) = dist KLp FLp ^ 2 := by
      rw [dist_eq_norm]
      have h1 : (‖KLp - FLp‖ ^ 2 : ℝ) = ⟪KLp - FLp, KLp - FLp⟫_ℝ :=
        (inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (KLp - FLp)).symm
      rw [h1, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub KLp FLp, hKLp_ae, hFLp_ae] with p hp h1p h2p
      rw [hp, Pi.sub_apply, h1p, h2p]; simp [sq]
    have h_norm_sub : ‖KLp - FLp‖ < min (ε / 2) 1 := by rwa [← dist_eq_norm]
    have h_inner_eq : ⟪KLp, KLp - FLp⟫_ℝ = ∫ p, (K p) ^ 2 ∂(ν.prod ν) := by
      rw [MeasureTheory.L2.inner_def]
      have h_ae : (fun p ↦ ⟪(KLp : Lp ℝ 2 (ν.prod ν)) p,
          (KLp - FLp : Lp ℝ 2 (ν.prod ν)) p⟫_ℝ) =ᵐ[ν.prod ν]
          fun p ↦ (K p) ^ 2 - K p * F p := by
        filter_upwards [Lp.coeFn_sub KLp FLp, hKLp_ae, hFLp_ae] with p hp h1p h2p
        rw [hp, Pi.sub_apply, h1p, h2p]
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      rw [integral_congr_ae h_ae, integral_sub]
      · rw [h_orth_𝒜 F hF_mem, sub_zero]
      · exact Integrable.of_bound (hKm.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hKb p))
      · exact Integrable.of_bound (hKm.mul F.continuous.measurable).aestronglyMeasurable
          ‖F‖ (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |K p| * |F p|
              ≤ 1 * ‖F‖ := mul_le_mul (hKb p) (F.norm_coe_le_norm p) (abs_nonneg _) zero_le_one
            _ = ‖F‖ := one_mul _)
    have hKLp_le : ‖KLp‖ ≤ 1 := by
      have h1 : ‖KLp‖ ^ 2 ≤ 1 := by
        have hsq : (‖KLp‖ ^ 2 : ℝ) = ⟪KLp, KLp⟫_ℝ := (inner_self_eq_norm_sq_to_K (𝕜 := ℝ) KLp).symm
        rw [hsq, MeasureTheory.L2.inner_def]
        have h_ae : (fun p ↦ ⟪(KLp : Lp ℝ 2 (ν.prod ν)) p,
            (KLp : Lp ℝ 2 (ν.prod ν)) p⟫_ℝ) =ᵐ[ν.prod ν] fun p ↦ (K p) ^ 2 := by
          filter_upwards [hKLp_ae] with p hp; rw [hp]; simp [sq]
        rw [integral_congr_ae h_ae]
        calc ∫ p, (K p) ^ 2 ∂(ν.prod ν)
            ≤ ∫ _, (1 : ℝ) ∂(ν.prod ν) := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
              (integrable_const _) (ae_of_all _ fun p ↦ by
                dsimp only; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hKb p))
          _ = 1 := by simp
      nlinarith [norm_nonneg KLp]
    calc ∫ p, (K p) ^ 2 ∂(ν.prod ν)
        = ⟪KLp, KLp - FLp⟫_ℝ := h_inner_eq.symm
      _ ≤ |⟪KLp, KLp - FLp⟫_ℝ| := le_abs_self _
      _ ≤ ‖KLp‖ * ‖KLp - FLp‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (ε / 2) := mul_le_mul hKLp_le (h_norm_sub.le.trans (min_le_left _ _))
          (norm_nonneg _) zero_le_one
      _ ≤ ε := by linarith
  linarith

lemma spectral_gap_exists_of_ne_zero (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (hT_ne : (kernelOp ν K hKm ⟨1, hKb⟩).adjoint.comp (kernelOp ν K hKm ⟨1, hKb⟩) ≠ 0) :
    ∃ (a b : ℚ) (d : ℕ), 0 < (a : ℝ) ∧ a < b ∧ (b : ℝ) ≤ 1 ∧ 1 ≤ d ∧
      (⨆ (r : ℝ) (_ : (a : ℝ) ≤ r), Module.End.eigenspace
        ((kernelOp ν K hKm ⟨1, hKb⟩).adjoint.comp (kernelOp ν K hKm ⟨1, hKb⟩) :
          Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ) : Submodule ℂ (Lp ℂ 2 ν)) =
      (⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
        ((kernelOp ν K hKm ⟨1, hKb⟩).adjoint.comp (kernelOp ν K hKm ⟨1, hKb⟩) :
          Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)) ∧
      Module.finrank ℂ (⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
        ((kernelOp ν K hKm ⟨1, hKb⟩).adjoint.comp (kernelOp ν K hKm ⟨1, hKb⟩) :
          Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ) : Submodule ℂ (Lp ℂ 2 ν)) = d := by
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  let T := A.adjoint.comp A
  obtain ⟨hT_comp, hT_symm, _⟩ := kernelOp_selfAdjoint_nonneg ν K hKm ⟨1, hKb⟩
  have h_pos_eig : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      Module.End.HasEigenvalue (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ) := by
    by_contra h_none
    push Not at h_none
    have hS_bot : ∀ (μ : ℂ) (v : Lp ℂ 2 ν),
        v ∈ Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) μ → T v = 0 := by
      intro μ v hv
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hμ : Module.End.HasEigenvalue (T : Module.End ℂ (Lp ℂ 2 ν)) μ :=
          Module.End.hasEigenvalue_iff.mpr (fun hbot ↦ hv0 (by rwa [hbot, Submodule.mem_bot] at hv))
        obtain ⟨r, rfl, hr0, hr1⟩ := kernelOp_t_eigenvalue_bounds ν K hKm hKb hμ
        have hr_le : r ≤ 0 := by
          by_contra hr_pos; rw [not_le] at hr_pos
          exact h_none r hr_pos hr1 hμ
        have hr_eq0 : r = 0 := le_antisymm hr_le hr0
        rw [hr_eq0, Complex.ofReal_zero] at hv
        simpa using Module.End.mem_eigenspace_iff.mp hv
    have h_all_0 : ∀ w ∈ ⨆ μ, Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) μ, T w = 0 := by
      intro w hw
      induction hw using Submodule.iSup_induction' with
      | mem μ w' hw' => exact hS_bot μ w' hw'
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    let S : Submodule ℂ (Lp ℂ 2 ν) := ⨆ μ, Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) μ
    have hS_orth : Sᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT_comp hT_symm
    let S_cl : ClosedSubmodule ℂ (Lp ℂ 2 ν) := ⟨S.topologicalClosure, S.isClosed_topologicalClosure⟩
    have hS_cl_orth : (S_cl : Submodule ℂ (Lp ℂ 2 ν))ᗮ = ⊥ := by
      ext x
      simp only [Submodule.mem_orthogonal, Submodule.mem_bot]
      constructor
      · intro hx
        have hxS : x ∈ Sᗮ := fun y hy ↦ hx y (S.le_topologicalClosure hy)
        rwa [hS_orth, Submodule.mem_bot] at hxS
      · intro hx y _; rw [hx, inner_zero_right]
    have hS_dense : Dense (S : Set (Lp ℂ 2 ν)) := by
      rw [dense_iff_closure_eq]
      ext x
      simp only [Set.mem_univ, iff_true, ← Submodule.topologicalClosure_coe]
      have : CompleteSpace (S_cl : Submodule ℂ (Lp ℂ 2 ν)) :=
        S.isClosed_topologicalClosure.completeSpace_coe
      have : (S_cl : Submodule ℂ (Lp ℂ 2 ν)).HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace (S_cl : Submodule ℂ (Lp ℂ 2 ν))
      obtain ⟨w, hw, z, hz, rfl⟩ :=
        Submodule.exists_add_mem_mem_orthogonal (K := (S_cl : Submodule ℂ (Lp ℂ 2 ν))) x
      rw [hS_cl_orth, Submodule.mem_bot] at hz
      rw [hz, add_zero]
      exact hw
    have hT0 : T = 0 := by
      ext1 x
      obtain ⟨seq, hseq_mem, hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp (hS_dense x)
      have h_lim : Tendsto (fun n ↦ T (seq n)) atTop (𝓝 (T x)) := T.continuous.tendsto x |>.comp hseq_tendsto
      have h_zero : (fun n ↦ T (seq n)) = fun _ ↦ 0 := funext fun n ↦ h_all_0 (seq n) (hseq_mem n)
      rw [h_zero] at h_lim
      exact tendsto_nhds_unique h_lim tendsto_const_nhds
    exact hT_ne hT0
  obtain ⟨r₀, hr₀_pos, hr₀_le1, hr₀_eig⟩ := h_pos_eig
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr₀_pos
  let q₀ : ℚ := 1 / ((k : ℚ) + 1)
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by simp [q₀]; positivity
  have hq₀_lt : (q₀ : ℝ) < r₀ := by simpa [q₀] using hk
  have hq₀_le1 : (q₀ : ℝ) ≤ 1 := by
    simp only [q₀, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  let V : ℝ → Submodule ℂ (Lp ℂ 2 ν) := fun t ↦
    ⨆ (r : ℝ) (_ : t ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
  have hV_anti : ∀ s t : ℝ, s ≤ t → V t ≤ V s := fun s t hst ↦
    iSup₂_le fun r hr ↦ le_iSup₂_of_le r (hst.trans hr) le_rfl
  have hV_ge1 : 1 ≤ Module.finrank ℂ (V (q₀ : ℝ)) := by
    have hr₀_ne : Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r₀ : ℂ) ≠ ⊥ :=
      Module.End.hasEigenvalue_iff.mp hr₀_eig
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr₀_ne
    have hvV : v ∈ V (q₀ : ℝ) :=
      Submodule.mem_iSup_of_mem r₀ (Submodule.mem_iSup_of_mem hq₀_lt.le hv)
    have : Module.Finite ℂ (V (q₀ : ℝ)) := (bessel_eigenspace_finrank_le ν K hKm hKb hq₀_pos).1
    have : Nontrivial (V (q₀ : ℝ)) := ⟨⟨⟨v, hvV⟩, 0, by simpa using hv0⟩⟩
    exact Module.finrank_pos
  let N : ℕ := Nat.floor (2 / (q₀ : ℝ)) + 2
  let pts : ℕ → ℚ := fun i ↦ q₀ / 2 + (i : ℚ) * (q₀ / 2) / (N : ℚ)
  have hpts_mono : ∀ i : ℕ, pts i < pts (i + 1) := fun i ↦ by
    simp only [pts, Nat.cast_add, Nat.cast_one]
    have hpos : (0 : ℚ) < q₀ / 2 / (N : ℚ) := by
      have : (0 : ℚ) < q₀ := by simp [q₀]; positivity
      positivity
    have heq : (i + 1 : ℚ) * (q₀ / 2) / (N : ℚ) =
        (i : ℚ) * (q₀ / 2) / (N : ℚ) + q₀ / 2 / (N : ℚ) := by ring
    linarith
  have hpts_pos : ∀ i : ℕ, (0 : ℝ) < (pts i : ℝ) := fun i ↦ by
    have : (0 : ℚ) < q₀ := by simp [q₀]; positivity
    have h1 : (0 : ℚ) < pts i := by
      simp only [pts]
      positivity
    exact_mod_cast h1
  have hpts_le : ∀ i ≤ N, (pts i : ℝ) ≤ (q₀ : ℝ) := fun i hi ↦ by
    have hq₀q : (0 : ℚ) < q₀ := by simp [q₀]; positivity
    have h1 : pts i ≤ q₀ := by
      simp only [pts]
      have hiN : (i : ℚ) / (N : ℚ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)
      calc q₀ / 2 + (i : ℚ) * (q₀ / 2) / (N : ℚ)
          = q₀ / 2 + ((i : ℚ) / (N : ℚ)) * (q₀ / 2) := by ring
        _ ≤ q₀ / 2 + 1 * (q₀ / 2) := by gcongr
        _ = q₀ := by ring
    exact_mod_cast h1
  let f_rk : ℕ → ℕ := fun i ↦ Module.finrank ℂ (V (pts i : ℝ))
  have hf_rk_anti : ∀ i j : ℕ, i ≤ j → f_rk j ≤ f_rk i := fun i j hij ↦ by
    have hij_r : (pts i : ℝ) ≤ (pts j : ℝ) := by
      exact_mod_cast (strictMono_nat_of_lt_succ hpts_mono).monotone hij
    have hle : V (pts j : ℝ) ≤ V (pts i : ℝ) := hV_anti _ _ hij_r
    have : FiniteDimensional ℂ (V (pts i : ℝ)) :=
      (bessel_eigenspace_finrank_le ν K hKm hKb (hpts_pos i)).1
    exact Submodule.finrank_mono hle
  have hf_rk_0 : f_rk 0 ≤ Nat.floor ((pts 0 : ℝ)⁻¹) := by
    have h_mul := (bessel_eigenspace_finrank_le ν K hKm hKb (hpts_pos 0)).2
    rw [← one_div]
    exact Nat.le_floor ((le_div_iff₀ (hpts_pos 0)).mpr h_mul)
  have h_pts0 : (pts 0 : ℝ)⁻¹ = 2 / (q₀ : ℝ) := by
    simp [pts]
  have hf_rk_lt : f_rk 0 < N := by
    rw [h_pts0] at hf_rk_0
    omega
  have h_pigeon : ∃ i < N, f_rk i = f_rk (i + 1) := by
    by_contra h_strict
    push Not at h_strict
    have h_step : ∀ i ≤ N, f_rk i + i ≤ f_rk 0 := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have hiN : i < N := hi
        have hlt : f_rk (i + 1) < f_rk i :=
          lt_of_le_of_ne (hf_rk_anti i (i + 1) (Nat.le_succ i)) (Ne.symm (h_strict i hiN))
        have := ih (Nat.le_of_lt hiN)
        omega
    have := h_step N le_rfl
    omega
  obtain ⟨i, hiN, hi_eq⟩ := h_pigeon
  have hi_le1 : (pts (i + 1) : ℝ) ≤ 1 := (hpts_le (i + 1) hiN).trans hq₀_le1
  have hV_le : V (pts (i + 1) : ℝ) ≤ V (pts i : ℝ) :=
    hV_anti _ _ (by exact_mod_cast (hpts_mono i).le)
  have : FiniteDimensional ℂ (V (pts i : ℝ)) :=
    (bessel_eigenspace_finrank_le ν K hKm hKb (hpts_pos i)).1
  have hV_eq : V (pts i : ℝ) = V (pts (i + 1) : ℝ) :=
    (Submodule.eq_of_le_of_finrank_eq hV_le hi_eq.symm).symm
  have hd_ge1 : 1 ≤ f_rk (i + 1) := by
    have hle : V (q₀ : ℝ) ≤ V (pts (i + 1) : ℝ) := hV_anti _ _ (hpts_le (i + 1) hiN)
    have : FiniteDimensional ℂ (V (pts (i + 1) : ℝ)) :=
      (bessel_eigenspace_finrank_le ν K hKm hKb (hpts_pos (i + 1))).1
    exact hV_ge1.trans (Submodule.finrank_mono hle)
  exact ⟨pts i, pts (i + 1), f_rk (i + 1), hpts_pos i, hpts_mono i, hi_le1, hd_ge1, hV_eq, rfl⟩

lemma exists_cutoff_poly_gap {a b : ℝ} (ha : 0 < a) (hab : a < b) (_hb1 : b ≤ 1) (n : ℕ) :
    ∃ P : Polynomial ℝ, P.eval 0 = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |P.eval t - max 0 (min 1 ((t - a) / (b - a)))| ≤ 1 / ((n : ℝ) + 1) := by
  let s : Set ℝ := Set.Icc 0 1
  let φ : C(s, ℝ) :=
    ⟨fun t ↦ max 0 (min 1 ((t.1 - a) / (b - a))),
      continuous_const.max (continuous_const.min
        ((continuous_subtype_val.sub continuous_const).div_const _))⟩
  have hφ_mem : φ ∈ closure ((polynomialFunctions s : Subalgebra ℝ C(s, ℝ)) : Set C(s, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure s]
    trivial
  have hε : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  rw [Metric.mem_closure_iff] at hφ_mem
  obtain ⟨q, hq_mem, hq_dist⟩ := hφ_mem (1 / (2 * ((n : ℝ) + 1))) hε
  rw [dist_comm] at hq_dist
  obtain ⟨Q, _, rfl⟩ := hq_mem
  let P : Polynomial ℝ := Q - Polynomial.C (Q.eval 0)
  have h0_mem : (0 : ℝ) ∈ s := ⟨le_rfl, zero_le_one⟩
  have hφ0 : φ ⟨0, h0_mem⟩ = 0 := by
    have hle : (0 - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp only [φ, ContinuousMap.coe_mk]
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have hQ0 : |Q.eval 0| < 1 / (2 * ((n : ℝ) + 1)) := by
    have hle := ContinuousMap.dist_apply_le_dist
      (f := Polynomial.toContinuousMapOnAlgHom s Q) (g := φ) ⟨0, h0_mem⟩
    have hlt : |Q.eval 0 - φ ⟨0, h0_mem⟩| < 1 / (2 * ((n : ℝ) + 1)) := by
      simpa [Real.dist_eq] using hle.trans_lt hq_dist
    rwa [hφ0, sub_zero] at hlt
  refine ⟨P, by simp [P], fun t ht ↦ ?_⟩
  have hle := ContinuousMap.dist_apply_le_dist
    (f := Polynomial.toContinuousMapOnAlgHom s Q) (g := φ) ⟨t, ht⟩
  have hQt : |Q.eval t - φ ⟨t, ht⟩| < 1 / (2 * ((n : ℝ) + 1)) := by
    simpa [Real.dist_eq] using hle.trans_lt hq_dist
  calc |P.eval t - max 0 (min 1 ((t - a) / (b - a)))|
      = |(Q.eval t - φ ⟨t, ht⟩) - Q.eval 0| := by simp [P, φ]; ring_nf
    _ ≤ |Q.eval t - φ ⟨t, ht⟩| + |Q.eval 0| := abs_sub _ _
    _ ≤ 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_le_add hQt.le hQ0.le
    _ = 1 / ((n : ℝ) + 1) := by field_simp; ring

lemma gram_det_ne_zero_iff_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} (w : Fin d → H) :
    (Matrix.of (fun i j : Fin d ↦ ⟪w i, w j⟫_ℂ)).det ≠ 0 ↔ LinearIndependent ℂ w := by
  let G : Matrix (Fin d) (Fin d) ℂ := Matrix.of (fun i j : Fin d ↦ ⟪w i, w j⟫_ℂ)
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h_no
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    apply h_no
    refine ⟨c, fun h0 ↦ hci (by simpa using congrFun h0 i), ?_⟩
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h_inner : ⟪w j, ∑ k, c k • w k⟫_ℂ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at h_inner
    simp_rw [inner_smul_right, mul_comm (c _)] at h_inner
    exact h_inner
  · intro h_li ⟨c, hc0, hGc⟩
    let s : H := ∑ i, c i • w i
    have hc_sum : s = 0 := by
      have h_sq : ‖s‖ ^ 2 = 0 := by
        have h1 : (‖s‖ ^ 2 : ℂ) = ⟪s, s⟫_ℂ :=
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) s).symm
        have h2 : ⟪s, s⟫_ℂ = 0 := by
          dsimp only [s]
          rw [sum_inner]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [inner_smul_left, inner_sum]
          have hGi := congrFun hGc i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hGi
          have hsum : (∑ j, ⟪w i, c j • w j⟫_ℂ) = 0 := by
            rw [← hGi]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_smul_right, mul_comm]
          rw [hsum, mul_zero]
        rw [h2] at h1
        exact_mod_cast congrArg Complex.re h1
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_sq)
    exact hc0 (funext fun i ↦ Fintype.linearIndependent_iff.mp h_li c hc_sum i)

noncomputable def poly_inner (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (P : Polynomial ℝ) (f g : C(D, ℂ)) (z : D) : ℂ :=
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  ∫ x, ⟪∫ y, (K_poly_fn μ Y K P z (x, y) : ℂ) * f y ∂(κ z),
    ∫ y, (K_poly_fn μ Y K P z (x, y) : ℂ) * g y ∂(κ z)⟫_ℂ ∂(κ z)

lemma poly_inner_measurable (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (P : Polynomial ℝ) (f g : C(D, ℂ)) :
    Measurable (poly_inner μ Y K P f g) := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let η : ProbabilityTheory.Kernel (D × D) D :=
    κ.comap Prod.fst (measurable_fst.mono le_rfl Y.le)
  have h_op_sm : ∀ (h : C(D, ℂ)), StronglyMeasurable (fun (q : D × D) ↦
      ∫ y, (K_poly_fn μ Y K P q.1 (q.2, y) : ℂ) * h y ∂(κ q.1)) := fun h ↦ by
    have hF : StronglyMeasurable (fun p : (D × D) × D ↦
        (K_poly_fn μ Y K P p.1.1 (p.1.2, p.2) : ℂ) * h p.2) :=
      ((Complex.continuous_ofReal.measurable.comp
        ((K_poly_fn_measurable μ Y K hKm P).comp
          (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).mul
        (h.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact StronglyMeasurable.integral_kernel_prod_right' (κ := η) hF
  have h_prod : StronglyMeasurable (fun p : D × D ↦
      ⟪∫ y, (K_poly_fn μ Y K P p.1 (p.2, y) : ℂ) * f y ∂(κ p.1),
        ∫ y, (K_poly_fn μ Y K P p.1 (p.2, y) : ℂ) * g y ∂(κ p.1)⟫_ℂ) :=
    continuous_inner.stronglyMeasurable.comp_measurable
      ((h_op_sm f).measurable.prodMk (h_op_sm g).measurable)
  let κ₀ : ProbabilityTheory.Kernel D D := κ.comap id (measurable_id.mono le_rfl Y.le)
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κ₀) h_prod).measurable

lemma poly_inner_eq (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (P : Polynomial ℝ) (hP0 : P.eval 0 = 0) (f g : C(D, ℂ)) (z : D) :
    let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
    let A := kernelOp ν K hKm ⟨1, hKb⟩
    let PT := Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) (A.adjoint.comp A) P
    poly_inner μ Y K P f g z =
      ⟪PT (ContinuousMap.toLp 2 ν ℂ f), PT (ContinuousMap.toLp 2 ν ℂ g)⟫_ℂ := by
  intro ν A PT
  have hzm : Measurable (K_poly_fn μ Y K P z) :=
    (K_poly_fn_measurable μ Y K hKm P).comp
      (Measurable.prodMk (measurable_const (a := z)) measurable_id)
  have hzb : ∃ M, ∀ p, |K_poly_fn μ Y K P z p| ≤ M := ⟨_, K_poly_fn_bound μ Y K hKb P z⟩
  have h_op := kernelOp_K_poly_fn μ Y K hKm hKb P hP0 z
  dsimp only at h_op
  dsimp only [PT]
  rw [← h_op, MeasureTheory.L2.inner_def]
  have hf_ae := kernelOp_ae_eq ν (K_poly_fn μ Y K P z) hzm hzb (ContinuousMap.toLp 2 ν ℂ f)
  have hg_ae := kernelOp_ae_eq ν (K_poly_fn μ Y K P z) hzm hzb (ContinuousMap.toLp 2 ν ℂ g)
  have hf_c : (ContinuousMap.toLp 2 ν ℂ f : D → ℂ) =ᵐ[ν] fun y ↦ f y :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) f
  have hg_c : (ContinuousMap.toLp 2 ν ℂ g : D → ℂ) =ᵐ[ν] fun y ↦ g y :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) g
  symm
  refine integral_congr_ae ?_
  filter_upwards [hf_ae, hg_ae] with x hxf hxg
  rw [hxf, hxg]
  congr 1
  · exact integral_congr_ae (hf_c.mono fun y hy ↦ by dsimp only; rw [hy])
  · exact integral_congr_ae (hg_c.mono fun y hy ↦ by dsimp only; rw [hy])

lemma lp_norm_sq_c_eq {ν : Measure D} [IsProbabilityMeasure ν] (f : C(D, ℂ)) :
    ‖ContinuousMap.toLp 2 ν ℂ f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂ν := by
  rw [lp_norm_sq_eq]
  refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) f).mono
    fun y hy ↦ by dsimp only; rw [hy])

lemma lp_toLp_c_smul_unitary (ν₁ ν₂ : Measure D) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (u : KAlg) (h_map : Measure.map (fun d : D ↦ u • d) ν₁ = ν₂)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (hK_inv : ∀ p : D × D, K (u • p.1, u • p.2) = K p) :
    ∃ U : Lp ℂ 2 ν₂ ≃ₗᵢ[ℂ] Lp ℂ 2 ν₁,
      ∀ f : Lp ℂ 2 ν₂,
        U ((kernelOp ν₂ K hKm ⟨1, hKb⟩) f) = (kernelOp ν₁ K hKm ⟨1, hKb⟩) (U f) ∧
        U ((kernelOp ν₂ K hKm ⟨1, hKb⟩).adjoint f) =
          (kernelOp ν₁ K hKm ⟨1, hKb⟩).adjoint (U f) := by
  have hmp : MeasurePreserving (fun d : D ↦ u • d) ν₁ ν₂ :=
    ⟨(continuous_const_smul u).measurable, h_map⟩
  have hmp_inv : MeasurePreserving (fun d : D ↦ u⁻¹ • d) ν₂ ν₁ := by
    refine ⟨(continuous_const_smul u⁻¹).measurable, ?_⟩
    rw [← h_map, Measure.map_map (continuous_const_smul u⁻¹).measurable
      (continuous_const_smul u).measurable]
    have hid : ((fun x : D ↦ u⁻¹ • x) ∘ fun x : D ↦ u • x) = id := funext fun d ↦ inv_smul_smul u d
    rw [hid, Measure.map_id]
  let U0 : Lp ℂ 2 ν₂ →ₗᵢ[ℂ] Lp ℂ 2 ν₁ :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun d : D ↦ u • d) hmp
  let Uinv0 : Lp ℂ 2 ν₁ →ₗᵢ[ℂ] Lp ℂ 2 ν₂ :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun d : D ↦ u⁻¹ • d) hmp_inv
  have hU_ae : ∀ g : Lp ℂ 2 ν₂, (U0 g : D → ℂ) =ᵐ[ν₁] fun x ↦ g (u • x) := fun g ↦
    Lp.coeFn_compMeasurePreserving _ hmp
  have hUinv_ae : ∀ g : Lp ℂ 2 ν₁, (Uinv0 g : D → ℂ) =ᵐ[ν₂] fun x ↦ g (u⁻¹ • x) := fun g ↦
    Lp.coeFn_compMeasurePreserving _ hmp_inv
  let U : Lp ℂ 2 ν₂ ≃ₗᵢ[ℂ] Lp ℂ 2 ν₁ :=
    { toLinearEquiv :=
        { toFun := U0
          map_add' := U0.map_add
          map_smul' := U0.map_smul
          invFun := Uinv0
          left_inv := fun g ↦ by
            ext1
            filter_upwards [hUinv_ae (U0 g), hmp_inv.quasiMeasurePreserving.ae (hU_ae g)] with
              x hx1 hx2
            rw [hx1, hx2, smul_inv_smul]
          right_inv := fun g ↦ by
            ext1
            filter_upwards [hU_ae (Uinv0 g), hmp.quasiMeasurePreserving.ae (hUinv_ae g)] with
              x hx1 hx2
            rw [hx1, hx2, inv_smul_smul] }
      norm_map' := U0.norm_map }
  refine ⟨U, fun f ↦ ?_⟩
  constructor
  · ext1
    have h1 := kernelOp_ae_eq ν₂ K hKm ⟨1, hKb⟩ f
    have h1u := hmp.quasiMeasurePreserving.ae h1
    have h2 := kernelOp_ae_eq ν₁ K hKm ⟨1, hKb⟩ (U f)
    filter_upwards [hU_ae (kernelOp ν₂ K hKm ⟨1, hKb⟩ f), h1u, h2] with x hxU hx1u hx2
    change (U0 ((kernelOp ν₂ K hKm ⟨1, hKb⟩) f) : D → ℂ) x =
      ((kernelOp ν₁ K hKm ⟨1, hKb⟩) (U f) : D → ℂ) x
    rw [hxU, hx1u, hx2, ← hmp.integral_comp (Homeomorph.measurableEmbedding (Homeomorph.smul u))
      (fun y ↦ (K (u • x, y) : ℂ) * (f : D → ℂ) y)]
    refine integral_congr_ae ((hU_ae f).mono fun y hy ↦ ?_)
    change (K (u • x, u • y) : ℂ) * (f : D → ℂ) (u • y) = (K (x, y) : ℂ) * (U0 f : D → ℂ) y
    rw [hy, hK_inv (x, y)]
  · ext1
    rw [kernelOp_adjoint, kernelOp_adjoint]
    have h1 := kernelOp_ae_eq ν₂ (fun p ↦ K (p.2, p.1)) (hKm.comp measurable_swap)
      ⟨1, fun p ↦ hKb (p.2, p.1)⟩ f
    have h1u := hmp.quasiMeasurePreserving.ae h1
    have h2 := kernelOp_ae_eq ν₁ (fun p ↦ K (p.2, p.1)) (hKm.comp measurable_swap)
      ⟨1, fun p ↦ hKb (p.2, p.1)⟩ (U f)
    have hU_adj := hU_ae (kernelOp ν₂ (fun p ↦ K (p.2, p.1)) (hKm.comp measurable_swap)
      ⟨1, fun p ↦ hKb (p.2, p.1)⟩ f)
    filter_upwards [hU_adj, h1u, h2] with x hxU hx1u hx2
    change (U0 _ : D → ℂ) x = ((kernelOp ν₁ (fun p ↦ K (p.2, p.1)) (hKm.comp measurable_swap)
      ⟨1, fun p ↦ hKb (p.2, p.1)⟩) (U f) : D → ℂ) x
    rw [hxU, hx1u, hx2, ← hmp.integral_comp (Homeomorph.measurableEmbedding (Homeomorph.smul u))
      (fun y ↦ (K (y, u • x) : ℂ) * (f : D → ℂ) y)]
    refine integral_congr_ae ((hU_ae f).mono fun y hy ↦ ?_)
    change (K (u • y, u • x) : ℂ) * (f : D → ℂ) (u • y) = (K (y, x) : ℂ) * (U0 f : D → ℂ) y
    rw [hy, hK_inv (y, x)]

lemma eval₂_smul_unitary {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (U : H₂ ≃ₗᵢ[ℂ] H₁)
    (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂) (hUT : ∀ f, U (T₂ f) = T₁ (U f))
    (P : Polynomial ℝ) (f : H₂) :
    U (Polynomial.eval₂ (algebraMap ℝ (H₂ →L[ℂ] H₂)) T₂ P f) =
      Polynomial.eval₂ (algebraMap ℝ (H₁ →L[ℂ] H₁)) T₁ P (U f) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, add_apply, add_apply, map_add, hp, hq]
  | monomial n r =>
    have h_pow : ∀ (k : ℕ) (x : H₂), U ((T₂ ^ k) x) = (T₁ ^ k) (U x) := by
      intro k x
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hUT, ihk]
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      mul_apply_eq_comp, mul_apply_eq_comp,
      smul_apply, smul_apply, one_apply_eq_self, one_apply_eq_self,
      ← Complex.coe_smul, ← Complex.coe_smul, U.map_smul, h_pow n f]

lemma exists_dense_seq_cont_D :
    ∃ S : ℕ → C(D, ℂ), DenseRange S ∧ ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)) := by
  have : SeparableSpace C(D, ℂ) := inferInstance
  obtain ⟨S, hS⟩ := TopologicalSpace.exists_dense_seq C(D, ℂ)
  refine ⟨S, hS, fun ν _ ↦ ?_⟩
  exact (ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) ν ℂ (by norm_num)).comp hS
    (ContinuousMap.toLp (E := ℂ) 2 ν ℂ).continuous

lemma lp_poly_norm_le_iff_dense {ν : Measure D} [IsProbabilityMeasure ν]
    (S : ℕ → C(D, ℂ)) (hS : DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    (Q : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (C : ℝ) (hC : 0 ≤ C) :
    (∀ v : Lp ℂ 2 ν, ‖Q v‖ ≤ C * ‖v‖) ↔
      ∀ k : ℕ, ‖Q (ContinuousMap.toLp 2 ν ℂ (S k))‖ ^ 2 ≤
        C ^ 2 * ‖ContinuousMap.toLp 2 ν ℂ (S k)‖ ^ 2 := by
  constructor
  · intro h k
    have hk := h (ContinuousMap.toLp 2 ν ℂ (S k))
    nlinarith [norm_nonneg (Q (ContinuousMap.toLp 2 ν ℂ (S k))),
      norm_nonneg (ContinuousMap.toLp 2 ν ℂ (S k))]
  · intro h v
    have h_sq : ∀ k : ℕ, ‖Q (ContinuousMap.toLp 2 ν ℂ (S k))‖ ≤
        C * ‖ContinuousMap.toLp 2 ν ℂ (S k)‖ := fun k ↦ by
      have hk := h k
      rw [← mul_pow] at hk
      nlinarith [norm_nonneg (Q (ContinuousMap.toLp 2 ν ℂ (S k))),
        mul_nonneg hC (norm_nonneg (ContinuousMap.toLp 2 ν ℂ (S k)))]
    have h_cont : Continuous (fun w : Lp ℂ 2 ν ↦ C * ‖w‖ - ‖Q w‖) :=
      (continuous_const.mul continuous_norm).sub (Q.continuous.norm)
    have h_nonneg : ∀ w ∈ Set.range (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)),
        0 ≤ C * ‖w‖ - ‖Q w‖ := by
      rintro _ ⟨k, rfl⟩
      linarith [h_sq k]
    have h_all : ∀ w : Lp ℂ 2 ν, 0 ≤ C * ‖w‖ - ‖Q w‖ := by
      intro w
      have hcl : w ∈ closure (Set.range fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)) :=
        hS.closure_eq ▸ Set.mem_univ w
      exact (isClosed_le continuous_const h_cont).closure_subset_iff.mpr h_nonneg hcl
    linarith [h_all v]

private noncomputable def gapPoly {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b)
    (hb1 : (b : ℝ) ≤ 1) (n : ℕ) : Polynomial ℝ :=
  (exists_cutoff_poly_gap ha (by exact_mod_cast hab) hb1 n).choose

private noncomputable def gapSet (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (S : ℕ → C(D, ℂ)) {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b)
    (hb1 : (b : ℝ) ≤ 1) : Set D :=
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  {z : D | ∀ n k : ℕ,
    (poly_inner μ Y K ((gapPoly ha hab hb1 n) ^ 2 - gapPoly ha hab hb1 n)
      (S k) (S k) z).re ≤ (3 / ((n : ℝ) + 1)) ^ 2 * ∫ y, ‖S k y‖ ^ 2 ∂(κ z)}

private lemma gapSet_measurableSet (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (S : ℕ → C(D, ℂ)) {a b : ℚ} (ha : 0 < (a : ℝ))
    (hab : a < b) (hb1 : (b : ℝ) ≤ 1) :
    MeasurableSet (gapSet μ Y K S ha hab hb1) := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let κ₀ : @ProbabilityTheory.Kernel D D borelD borelD :=
    κ.comap id (measurable_id.mono le_rfl Y.le)
  have h_norm_meas : ∀ f : C(D, ℂ), Measurable (fun z ↦ ∫ y, ‖f y‖ ^ 2 ∂(κ z)) := fun f ↦ by
    have hF : StronglyMeasurable (fun p : D × D ↦ ‖f p.2‖ ^ 2) :=
      ((f.continuous.measurable.comp measurable_snd).norm.pow_const 2).stronglyMeasurable
    exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κ₀) hF).measurable
  have h_eq : gapSet μ Y K S ha hab hb1 =
      ⋂ (n : ℕ) (k : ℕ), {z : D |
        (poly_inner μ Y K ((gapPoly ha hab hb1 n) ^ 2 - gapPoly ha hab hb1 n)
          (S k) (S k) z).re ≤ (3 / ((n : ℝ) + 1)) ^ 2 * ∫ y, ‖S k y‖ ^ 2 ∂(κ z)} := by
    ext z; simp [gapSet, κ]
  rw [h_eq]
  refine MeasurableSet.iInter fun (n : ℕ) ↦ MeasurableSet.iInter fun (k : ℕ) ↦ ?_
  refine measurableSet_le ?_ (measurable_const.mul (h_norm_meas (S k)))
  exact Complex.continuous_re.measurable.comp
    (poly_inner_measurable μ Y K hKm _ (S k) (S k))

private lemma gapSet_iff (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (S : ℕ → C(D, ℂ)) (hS : ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1) (z : D) :
    z ∈ gapSet μ Y K S ha hab hb1 ↔
      ∀ n : ℕ, ∀ v : Lp ℂ 2 (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z),
        let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
        let A := kernelOp ν K hKm ⟨1, hKb⟩
        let T := A.adjoint.comp A
        ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T
          ((gapPoly ha hab hb1 n) ^ 2 - gapPoly ha hab hb1 n) v‖ ≤
          (3 / ((n : ℝ) + 1)) * ‖v‖ := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  constructor
  · intro hz n
    let P := gapPoly ha hab hb1 n
    have hP0 : (P ^ 2 - P).eval 0 = 0 := by
      have h0 := (exists_cutoff_poly_gap ha (by exact_mod_cast hab) hb1 n).choose_spec.1
      change (gapPoly ha hab hb1 n).eval 0 = 0 at h0
      simp [P, h0]
    let A := kernelOp (κ z) K hKm ⟨1, hKb⟩
    let T := A.adjoint.comp A
    let Q := Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 (κ z) →L[ℂ] Lp ℂ 2 (κ z))) T (P ^ 2 - P)
    refine (lp_poly_norm_le_iff_dense S (hS (κ z)) Q (3 / ((n : ℝ) + 1))
      (by positivity)).mpr fun k ↦ ?_
    have h_eq1 : ‖Q (ContinuousMap.toLp 2 (κ z) ℂ (S k))‖ ^ 2 =
        (poly_inner μ Y K (P ^ 2 - P) (S k) (S k) z).re := by
      rw [poly_inner_eq μ Y K hKm hKb (P ^ 2 - P) hP0 (S k) (S k) z, re_inner_self_lp]
    have h_eq2 : ‖ContinuousMap.toLp 2 (κ z) ℂ (S k)‖ ^ 2 = ∫ y, ‖S k y‖ ^ 2 ∂(κ z) :=
      lp_norm_sq_c_eq (S k)
    rw [h_eq1, h_eq2]
    exact hz n k
  · intro hz n k
    let P := gapPoly ha hab hb1 n
    have hP0 : (P ^ 2 - P).eval 0 = 0 := by
      have h0 := (exists_cutoff_poly_gap ha (by exact_mod_cast hab) hb1 n).choose_spec.1
      change (gapPoly ha hab hb1 n).eval 0 = 0 at h0
      simp [P, h0]
    let A := kernelOp (κ z) K hKm ⟨1, hKb⟩
    let T := A.adjoint.comp A
    let Q := Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 (κ z) →L[ℂ] Lp ℂ 2 (κ z))) T (P ^ 2 - P)
    have h_eq1 : ‖Q (ContinuousMap.toLp 2 (κ z) ℂ (S k))‖ ^ 2 =
        (poly_inner μ Y K (P ^ 2 - P) (S k) (S k) z).re := by
      rw [poly_inner_eq μ Y K hKm hKb (P ^ 2 - P) hP0 (S k) (S k) z, re_inner_self_lp]
    have h_eq2 : ‖ContinuousMap.toLp 2 (κ z) ℂ (S k)‖ ^ 2 = ∫ y, ‖S k y‖ ^ 2 ∂(κ z) :=
      lp_norm_sq_c_eq (S k)
    rw [← h_eq1, ← h_eq2]
    have hk := hz n (ContinuousMap.toLp 2 (κ z) ℂ (S k))
    nlinarith [norm_nonneg (Q (ContinuousMap.toLp 2 (κ z) ℂ (S k))),
      norm_nonneg (ContinuousMap.toLp 2 (κ z) ℂ (S k))]

private lemma gapSet_mem_smul_iff (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (S : ℕ → C(D, ℂ)) (hS : ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1)
    (u : KAlg) (z : D)
    (hz : Measure.map (fun d : D ↦ u • d) (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) =
      @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m (u • z))
    (hK_inv : ∀ p : D × D, K (u • p.1, u • p.2) = K p) :
    u • z ∈ gapSet μ Y K S ha hab hb1 ↔ z ∈ gapSet μ Y K S ha hab hb1 := by
  let ν₁ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
  let ν₂ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m (u • z)
  obtain ⟨U, hU⟩ := lp_toLp_c_smul_unitary ν₁ ν₂ u hz K hKm hKb hK_inv
  let T₁ := (kernelOp ν₁ K hKm ⟨1, hKb⟩).adjoint.comp (kernelOp ν₁ K hKm ⟨1, hKb⟩)
  let T₂ := (kernelOp ν₂ K hKm ⟨1, hKb⟩).adjoint.comp (kernelOp ν₂ K hKm ⟨1, hKb⟩)
  have hUT : ∀ f, U (T₂ f) = T₁ (U f) := fun f ↦ by
    simp only [T₁, T₂, ContinuousLinearMap.comp_apply, (hU _).1, (hU _).2]
  rw [gapSet_iff μ Y K hKm hKb S hS, gapSet_iff μ Y K hKm hKb S hS]
  constructor
  · intro h n v
    let P := (gapPoly ha hab hb1 n) ^ 2 - gapPoly ha hab hb1 n
    calc ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁)) T₁ P v‖
        = ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁)) T₁ P (U (U.symm v))‖ := by
          rw [U.apply_symm_apply]
      _ = ‖U (Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂)) T₂ P (U.symm v))‖ := by
          congr 1; exact (eval₂_smul_unitary U T₁ T₂ hUT P (U.symm v)).symm
      _ = ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂)) T₂ P (U.symm v)‖ :=
          U.norm_map _
      _ ≤ (3 / ((n : ℝ) + 1)) * ‖U.symm v‖ := h n (U.symm v)
      _ = (3 / ((n : ℝ) + 1)) * ‖v‖ := by rw [U.symm.norm_map]
  · intro h n v
    let P := (gapPoly ha hab hb1 n) ^ 2 - gapPoly ha hab hb1 n
    calc ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂)) T₂ P v‖
        = ‖U (Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₂)) T₂ P v)‖ :=
          (U.norm_map _).symm
      _ = ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν₁ →L[ℂ] Lp ℂ 2 ν₁)) T₁ P (U v)‖ := by
          congr 1; exact eval₂_smul_unitary U T₁ T₂ hUT P v
      _ ≤ (3 / ((n : ℝ) + 1)) * ‖U v‖ := h n (U v)
      _ = (3 / ((n : ℝ) + 1)) * ‖v‖ := by rw [U.norm_map]

private lemma gapSet_inv (μ : Measure D) [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (hK_inv : ∀ u : KAlg, ∀ p : D × D, K (u • p.1, u • p.2) = K p)
    (S : ℕ → C(D, ℂ)) (hS : ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1) (u : KAlg) :
    (fun z ↦ (gapSet μ Y K S ha hab hb1).indicator (1 : D → ℝ) (u • z)) =ᵐ[μ]
      (gapSet μ Y K S ha hab hb1).indicator 1 := by
  filter_upwards [condExpKernel_smul_ae hmp Y u] with z hz
  have h_iff := gapSet_mem_smul_iff μ Y K hKm hKb S hS ha hab hb1 u z hz (hK_inv u)
  by_cases hzs : z ∈ gapSet μ Y K S ha hab hb1
  · rw [Set.indicator_of_mem (h_iff.mpr hzs), Set.indicator_of_mem hzs]; simp
  · rw [Set.indicator_of_notMem (mt h_iff.mp hzs), Set.indicator_of_notMem hzs]

private lemma gapSet_no_eig (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (S : ℕ → C(D, ℂ)) (hS : ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1) (z : D)
    (hz : z ∈ gapSet μ Y K S ha hab hb1) (r : ℝ) (hra : (a : ℝ) < r) (hrb : r < (b : ℝ)) :
    ¬ Module.End.HasEigenvalue
      (((kernelOp (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) K hKm ⟨1, hKb⟩).adjoint.comp
        (kernelOp (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) K hKm ⟨1, hKb⟩)) :
        Module.End ℂ (Lp ℂ 2 (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)))
      (r : ℂ) := by
  intro h_eig
  let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Module.End.hasEigenvalue_iff.mp h_eig)
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  let T := A.adjoint.comp A
  have hTv : T v = (r : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have h_ev : ∀ P : Polynomial ℝ,
      Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T P v =
        ((P.eval r : ℝ) : ℂ) • v := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.eval₂_add, add_apply, Polynomial.eval_add, Complex.ofReal_add,
        add_smul, hp, hq]
    | monomial n c =>
      have h_pow : ∀ k : ℕ, (T ^ k) v = ((r ^ k : ℝ) : ℂ) • v := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih,
            map_smul, hTv, smul_smul, ← Complex.ofReal_mul, mul_comm, ← pow_succ']
      rw [Polynomial.eval₂_monomial, Algebra.algebraMap_eq_smul_one,
        mul_apply_eq_comp, smul_apply,
        one_apply_eq_self, h_pow, Polynomial.eval_monomial]
      simp only [Complex.coe_smul]
      exact (mul_smul c (r ^ n) v).symm
  have h_le : ∀ n : ℕ,
      |((gapPoly ha hab hb1 n).eval r ^ 2 - (gapPoly ha hab hb1 n).eval r)| ≤
        3 / ((n : ℝ) + 1) := fun n ↦ by
    have hn := (gapSet_iff μ Y K hKm hKb S hS ha hab hb1 z).mp hz n v
    dsimp only at hn
    rw [h_ev] at hn
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, norm_smul] at hn
    rw [Complex.norm_real, Real.norm_eq_abs] at hn
    exact le_of_mul_le_mul_right hn (norm_pos_iff.mpr hv0)
  let c : ℝ := (r - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  have hc_lt1 : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc_eq : max 0 (min 1 c) = c := by
    rw [min_eq_right hc_lt1.le, max_eq_right hc_pos.le]
  have hc_tend : Tendsto (fun n : ℕ ↦ (gapPoly ha hab hb1 n).eval r) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hspec := (exists_cutoff_poly_gap ha (by exact_mod_cast hab) hb1 n).choose_spec.2 r hr_mem
    change |(gapPoly ha hab hb1 n).eval r - max 0 (min 1 c)| ≤ 1 / ((n : ℝ) + 1) at hspec
    rw [hc_eq] at hspec
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact hspec.trans_lt (h1.trans_lt hN)
  have h_rhs_tend : Tendsto (fun n : ℕ ↦ (3 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (3 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_zero : Tendsto (fun n : ℕ ↦
      |(gapPoly ha hab hb1 n).eval r ^ 2 - (gapPoly ha hab hb1 n).eval r|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_tend
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall h_le)
  have h_lim : Tendsto (fun n : ℕ ↦
      |(gapPoly ha hab hb1 n).eval r ^ 2 - (gapPoly ha hab hb1 n).eval r|)
      atTop (𝓝 |c ^ 2 - c|) := ((hc_tend.pow 2).sub hc_tend).abs
  have h_c0 : c ^ 2 - c = 0 := abs_eq_zero.mp (tendsto_nhds_unique h_lim h_zero)
  nlinarith

private lemma gapSet_V_eq (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (S : ℕ → C(D, ℂ)) (hS : ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1) (z : D)
    (hz : z ∈ gapSet μ Y K S ha hab hb1) :
    let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
    let A := kernelOp ν K hKm ⟨1, hKb⟩
    let T := A.adjoint.comp A
    let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
      Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
    V (((a + b) / 2 : ℚ) : ℝ) = V (b : ℝ) := by
  intro ν A T V
  let a' : ℚ := (a + b) / 2
  have ha'b : (a' : ℝ) < (b : ℝ) := by
    exact_mod_cast (by dsimp only [a']; linarith : a' < b)
  refine le_antisymm ?_ (iSup₂_le fun r hr ↦ le_iSup₂_of_le r (by linarith) le_rfl)
  refine iSup₂_le fun r hr ↦ ?_
  by_cases hrb : (b : ℝ) ≤ r
  · exact le_iSup₂_of_le r hrb le_rfl
  · rw [not_le] at hrb
    have hra : (a : ℝ) < r := by
      have : (a : ℝ) < (a' : ℝ) := by
        exact_mod_cast (by dsimp only [a']; linarith : a < a')
      linarith
    have h_not_eig := gapSet_no_eig μ Y K hKm hKb S hS ha hab hb1 z hz r hra hrb
    rw [Module.End.hasEigenvalue_iff, not_not] at h_not_eig
    rw [h_not_eig]
    exact bot_le

private lemma gapSet_of_V_eq (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (S : ℕ → C(D, ℂ)) (hS : ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1) (z : D)
    (hV_eq :
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν K hKm ⟨1, hKb⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a : ℝ) = V (b : ℝ)) :
    z ∈ gapSet μ Y K S ha hab hb1 := by
  rw [gapSet_iff μ Y K hKm hKb S hS]
  intro n v
  let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
  let P := gapPoly ha hab hb1 n
  have hab_r : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have h_cutoff : ∀ r ∈ Set.Icc (0 : ℝ) 1, ¬ (a : ℝ) ≤ r ∨ (b : ℝ) ≤ r →
      |P.eval r - if (b : ℝ) ≤ r then 1 else 0| ≤ 1 / ((n : ℝ) + 1) := by
    intro r hr h_cond
    have hspec := (exists_cutoff_poly_gap ha hab_r hb1 n).choose_spec.2 r hr
    rcases h_cond with hlt | hge
    · rw [not_le] at hlt
      have h0 : max 0 (min 1 ((r - (a : ℝ)) / ((b : ℝ) - (a : ℝ)))) = 0 := by
        have hd : (r - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        rw [min_eq_right (hd.trans zero_le_one), max_eq_left hd]
      rw [ite_eq_right (by linarith)]
      simpa [P, gapPoly, h0] using hspec
    · have h1 : max 0 (min 1 ((r - (a : ℝ)) / ((b : ℝ) - (a : ℝ)))) = 1 := by
        have hd : 1 ≤ (r - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) :=
          (one_le_div (by linarith)).mpr (by linarith)
        rw [min_eq_left hd, max_eq_right zero_le_one]
      rw [ite_eq_left hge]
      simpa [P, gapPoly, h1] using hspec
  let Vb := ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
    (((kernelOp ν K hKm ⟨1, hKb⟩).adjoint.comp
      (kernelOp ν K hKm ⟨1, hKb⟩)) : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
  have : Module.Finite ℂ Vb := (bessel_eigenspace_finrank_le ν K hKm hKb (lt_trans ha hab_r)).1
  have : CompleteSpace Vb := FiniteDimensional.complete ℂ Vb
  have : Vb.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Vb
  let Q := Vb.starProjection
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  let T := A.adjoint.comp A
  let PT := Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T P
  have h_ev_sub : Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T
      (P ^ 2 - P) v = PT (PT v) - PT v := by
    simp [PT, Polynomial.eval₂_sub, sq]
  change ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T (P ^ 2 - P) v‖ ≤ _
  rw [h_ev_sub]
  have h_op_PQ : ‖PT - Q‖ ≤ 1 / ((n : ℝ) + 1) := by
    refine eigenspace_cutoff_approx ν K hKm hKb ha hab_r (by positivity) hV_eq P ?_ ?_
    · intro r hr
      have hspec := (exists_cutoff_poly_gap ha hab_r hb1 n).choose_spec.2 r
        ⟨hr.1, hr.2.trans (hab_r.le.trans hb1)⟩
      have h0 : max 0 (min 1 ((r - (a : ℝ)) / ((b : ℝ) - (a : ℝ)))) = 0 := by
        have hd : (r - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hr.2]) (by linarith)
        rw [min_eq_right (hd.trans zero_le_one), max_eq_left hd]
      simpa [P, gapPoly, h0] using hspec
    · intro r hr
      simpa [hr.1] using h_cutoff r ⟨le_trans ha.le (hab_r.le.trans hr.1), hr.2⟩ (Or.inr hr.1)
  have h_norm_PQ : ∀ w : Lp ℂ 2 ν, ‖PT w - (Q w : Lp ℂ 2 ν)‖ ≤
      (1 / ((n : ℝ) + 1)) * ‖w‖ := fun w ↦
    (ContinuousLinearMap.le_opNorm (PT - Q) w).trans
      (mul_le_mul_of_nonneg_right h_op_PQ (norm_nonneg w))
  have hPT_le : ‖PT v‖ ≤ (1 + 1 / ((n : ℝ) + 1)) * ‖v‖ := by
    have hQ_le : ‖(Q v : Lp ℂ 2 ν)‖ ≤ ‖v‖ := Submodule.norm_starProjection_apply_le Vb v
    calc ‖PT v‖ = ‖(PT v - (Q v : Lp ℂ 2 ν)) + (Q v : Lp ℂ 2 ν)‖ := by congr 1; abel
      _ ≤ ‖PT v - (Q v : Lp ℂ 2 ν)‖ + ‖(Q v : Lp ℂ 2 ν)‖ := norm_add_le _ _
      _ ≤ (1 / ((n : ℝ) + 1)) * ‖v‖ + ‖v‖ := add_le_add (h_norm_PQ v) hQ_le
      _ = (1 + 1 / ((n : ℝ) + 1)) * ‖v‖ := by ring
  have h_PQ_pt : ‖PT (PT v) - (Q (PT v) : Lp ℂ 2 ν)‖ ≤
      (1 / ((n : ℝ) + 1)) * ‖PT v‖ := h_norm_PQ (PT v)
  have h_Q_pt_sub : ‖(Q (PT v) : Lp ℂ 2 ν) - PT v‖ ≤ (1 / ((n : ℝ) + 1)) * ‖v‖ := by
    have h_orth : ‖PT v - (Q (PT v) : Lp ℂ 2 ν)‖ ≤ ‖PT v - (Q v : Lp ℂ 2 ν)‖ := by
      have h_in : ⟪PT v - (Q (PT v) : Lp ℂ 2 ν),
          (Q (PT v) : Lp ℂ 2 ν) - (Q v : Lp ℂ 2 ν)⟫_ℂ = 0 :=
        Vb.starProjection_inner_eq_zero (PT v) (Q (PT v) - Q v)
          (Vb.sub_mem (Vb.starProjection_apply_mem _) (Vb.starProjection_apply_mem _))
      have h_pyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
        (PT v - (Q (PT v) : Lp ℂ 2 ν)) ((Q (PT v) : Lp ℂ 2 ν) - (Q v : Lp ℂ 2 ν)) h_in
      have h_sum : (PT v - (Q (PT v) : Lp ℂ 2 ν)) +
          ((Q (PT v) : Lp ℂ 2 ν) - (Q v : Lp ℂ 2 ν)) = PT v - (Q v : Lp ℂ 2 ν) := by abel
      rw [h_sum] at h_pyth
      have h_sq : ‖PT v - (Q (PT v) : Lp ℂ 2 ν)‖ ^ 2 ≤ ‖PT v - (Q v : Lp ℂ 2 ν)‖ ^ 2 := by
        linarith [sq_nonneg ‖(Q (PT v) : Lp ℂ 2 ν) - (Q v : Lp ℂ 2 ν)‖]
      nlinarith [norm_nonneg (PT v - (Q (PT v) : Lp ℂ 2 ν)),
        norm_nonneg (PT v - (Q v : Lp ℂ 2 ν))]
    rw [norm_sub_rev]
    exact h_orth.trans (h_norm_PQ v)
  have h_le1 : ‖PT (PT v) - PT v‖ ≤
      ‖PT (PT v) - (Q (PT v) : Lp ℂ 2 ν)‖ + ‖(Q (PT v) : Lp ℂ 2 ν) - PT v‖ := by
    calc ‖PT (PT v) - PT v‖
        = ‖(PT (PT v) - (Q (PT v) : Lp ℂ 2 ν)) +
            ((Q (PT v) : Lp ℂ 2 ν) - PT v)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hδ_le1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc ‖PT (PT v) - PT v‖
      ≤ (1 / ((n : ℝ) + 1)) * ((1 + 1 / ((n : ℝ) + 1)) * ‖v‖) +
          (1 / ((n : ℝ) + 1)) * ‖v‖ := by
        refine h_le1.trans (add_le_add ?_ h_Q_pt_sub)
        exact h_PQ_pt.trans (mul_le_mul_of_nonneg_left hPT_le (by positivity))
    _ ≤ (1 / ((n : ℝ) + 1)) * (2 * ‖v‖) + (1 / ((n : ℝ) + 1)) * ‖v‖ := by gcongr; linarith
    _ = (3 / ((n : ℝ) + 1)) * ‖v‖ := by ring

private noncomputable def rankGe_ks (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (S : ℕ → C(D, ℂ)) {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b)
    (hb1 : (b : ℝ) ≤ 1) {d : ℕ} (ks : Fin d → ℕ) : Set D :=
  let a' : ℚ := (a + b) / 2
  have ha' : 0 < (a' : ℝ) := by
    have : (0 : ℚ) < a := by exact_mod_cast ha
    exact_mod_cast (by linarith : (0 : ℚ) < (a + b) / 2)
  have ha'b : a' < b := by dsimp only [a']; linarith
  gapSet μ Y K S ha hab hb1 ∩
    {z : D | ∃ q : ℕ, ∀ n ≥ q,
      1 / ((q : ℝ) + 1) ≤
        ‖(Matrix.of (fun i j : Fin d ↦
          poly_inner μ Y K (gapPoly ha' ha'b hb1 n) (S (ks i)) (S (ks j)) z)).det‖}

private lemma rankGe_ks_measurableSet (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (S : ℕ → C(D, ℂ)) {a b : ℚ} (ha : 0 < (a : ℝ))
    (hab : a < b) (hb1 : (b : ℝ) ≤ 1) (d : ℕ) (ks : Fin d → ℕ) :
    MeasurableSet (rankGe_ks μ Y K S ha hab hb1 ks) := by
  let a' : ℚ := (a + b) / 2
  have ha' : 0 < (a' : ℝ) := by
    have : (0 : ℚ) < a := by exact_mod_cast ha
    exact_mod_cast (by linarith : (0 : ℚ) < (a + b) / 2)
  have ha'b : a' < b := by dsimp only [a']; linarith
  let P' : ℕ → Polynomial ℝ := fun n ↦ gapPoly ha' ha'b hb1 n
  have h_eq : rankGe_ks μ Y K S ha hab hb1 ks =
      gapSet μ Y K S ha hab hb1 ∩
        ⋃ (q : ℕ), ⋂ (n : ℕ), ⋂ (_ : n ≥ q), {z : D | 1 / ((q : ℝ) + 1) ≤
          ‖(Matrix.of (fun i j : Fin d ↦
            poly_inner μ Y K (P' n) (S (ks i)) (S (ks j)) z)).det‖} := by
    ext z; simp [rankGe_ks, P', a']
  rw [h_eq]
  refine (gapSet_measurableSet μ Y K hKm S ha hab hb1).inter ?_
  refine MeasurableSet.iUnion fun (q : ℕ) ↦ MeasurableSet.iInter fun (n : ℕ) ↦
    MeasurableSet.iInter fun (_ : n ≥ q) ↦ ?_
  refine measurableSet_le measurable_const ?_
  have h_det_meas : Measurable (fun z : D ↦
      (Matrix.of (fun i j : Fin d ↦ poly_inner μ Y K (P' n) (S (ks i)) (S (ks j)) z)).det) := by
    simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ ↦ ?_
    refine (continuous_const_smul (Equiv.Perm.sign σ : ℤ)).measurable.comp ?_
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    simpa only [Matrix.of_apply] using
      poly_inner_measurable μ Y K hKm (P' n) (S (ks (σ i))) (S (ks i))
  exact continuous_norm.measurable.comp h_det_meas

private lemma rankGe_ks_tendsto_gram (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (S : ℕ → C(D, ℂ)) (hS : ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1) (d : ℕ) (ks : Fin d → ℕ)
    (z : D) (hz : z ∈ gapSet μ Y K S ha hab hb1) :
    let a' : ℚ := (a + b) / 2
    let ha' : 0 < (a' : ℝ) := by
      have : (0 : ℚ) < a := by exact_mod_cast ha
      exact_mod_cast (by linarith : (0 : ℚ) < (a + b) / 2)
    let ha'b : a' < b := by dsimp only [a']; linarith
    let P' : ℕ → Polynomial ℝ := fun n ↦ gapPoly ha' ha'b hb1 n
    let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
    let A := kernelOp ν K hKm ⟨1, hKb⟩
    let T := A.adjoint.comp A
    let Vb := ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r),
      Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
    letI : Module.Finite ℂ Vb :=
      (bessel_eigenspace_finrank_le ν K hKm hKb (lt_trans ha (by exact_mod_cast hab))).1
    letI : CompleteSpace Vb := FiniteDimensional.complete ℂ Vb
    letI : Vb.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Vb
    let Q := Vb.starProjection
    let w : Fin d → Lp ℂ 2 ν := fun i ↦ (Q (ContinuousMap.toLp 2 ν ℂ (S (ks i))) : _)
    Tendsto (fun n ↦ Matrix.of (fun i j : Fin d ↦
      poly_inner μ Y K (P' n) (S (ks i)) (S (ks j)) z)) atTop
      (𝓝 (Matrix.of (fun i j : Fin d ↦ ⟪w i, w j⟫_ℂ))) := by
  intro a' ha' ha'b P' ν A T Vb Q w
  have ha'b_r : (a' : ℝ) < (b : ℝ) := by exact_mod_cast ha'b
  have hV_eq := gapSet_V_eq μ Y K hKm hKb S hS ha hab hb1 z hz
  have h_op_approx : ∀ n,
      ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T (P' n) - Q‖ ≤
        1 / ((n : ℝ) + 1) := fun n ↦ by
    refine eigenspace_cutoff_approx ν K hKm hKb ha' ha'b_r (by positivity) hV_eq (P' n)
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hspec := (exists_cutoff_poly_gap ha' ha'b_r hb1 n).choose_spec.2 r
        ⟨hr.1, hr.2.trans (ha'b_r.le.trans hb1)⟩
      have h0 : max 0 (min 1 ((r - (a' : ℝ)) / ((b : ℝ) - (a' : ℝ)))) = 0 := by
        have hd : (r - (a' : ℝ)) / ((b : ℝ) - (a' : ℝ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hr.2]) (by linarith)
        rw [min_eq_right (hd.trans zero_le_one), max_eq_left hd]
      simpa [P', gapPoly, h0] using hspec
    · have hspec := (exists_cutoff_poly_gap ha' ha'b_r hb1 n).choose_spec.2 r
        ⟨le_trans ha'.le (ha'b_r.le.trans hr.1), hr.2⟩
      have h1 : max 0 (min 1 ((r - (a' : ℝ)) / ((b : ℝ) - (a' : ℝ)))) = 1 := by
        have hd : 1 ≤ (r - (a' : ℝ)) / ((b : ℝ) - (a' : ℝ)) :=
          (one_le_div (by linarith)).mpr (by linarith [hr.1])
        rw [min_eq_left hd, max_eq_right zero_le_one]
      simpa [P', gapPoly, h1] using hspec
  have h_approx : ∀ n i,
      ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T (P' n)
        (ContinuousMap.toLp 2 ν ℂ (S (ks i))) - w i‖ ≤
        (1 / ((n : ℝ) + 1)) * ‖ContinuousMap.toLp 2 ν ℂ (S (ks i))‖ := fun n i ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h_op_approx n) (norm_nonneg _))
  have h_tend_vec : ∀ i : Fin d,
      Tendsto (fun n ↦ Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν))
        T (P' n) (ContinuousMap.toLp 2 ν ℂ (S (ks i)))) atTop (𝓝 (w i)) := fun i ↦ by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have h_rhs : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) *
        ‖ContinuousMap.toLp 2 ν ℂ (S (ks i))‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
        ‖ContinuousMap.toLp 2 ν ℂ (S (ks i))‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ h_approx n i)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have h_eq : (fun n ↦ poly_inner μ Y K (P' n) (S (ks i)) (S (ks j)) z) =
      fun n ↦ ⟪Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν))
        T (P' n) (ContinuousMap.toLp 2 ν ℂ (S (ks i))),
        Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν))
        T (P' n) (ContinuousMap.toLp 2 ν ℂ (S (ks j)))⟫_ℂ := funext fun n ↦
    poly_inner_eq μ Y K hKm hKb (P' n)
      (exists_cutoff_poly_gap ha' ha'b_r hb1 n).choose_spec.1 (S (ks i)) (S (ks j)) z
  simp only [Matrix.of_apply]
  rw [h_eq]
  exact (h_tend_vec i).inner (h_tend_vec j)

private lemma rankGe_ks_iff (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (S : ℕ → C(D, ℂ)) (hS : ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1) (d : ℕ) (ks : Fin d → ℕ)
    (z : D) :
    z ∈ rankGe_ks μ Y K S ha hab hb1 ks ↔
      z ∈ gapSet μ Y K S ha hab hb1 ∧
        let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
        let A := kernelOp ν K hKm ⟨1, hKb⟩
        let T := A.adjoint.comp A
        let Vb := ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r),
          Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
        letI : Module.Finite ℂ Vb :=
          (bessel_eigenspace_finrank_le ν K hKm hKb (lt_trans ha (by exact_mod_cast hab))).1
        letI : CompleteSpace Vb := FiniteDimensional.complete ℂ Vb
        letI : Vb.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Vb
        LinearIndependent ℂ (fun i : Fin d ↦
          Vb.starProjection (ContinuousMap.toLp 2 ν ℂ (S (ks i)))) := by
  let a' : ℚ := (a + b) / 2
  have ha' : 0 < (a' : ℝ) := by
    have : (0 : ℚ) < a := by exact_mod_cast ha
    exact_mod_cast (by linarith : (0 : ℚ) < (a + b) / 2)
  have ha'b : a' < b := by dsimp only [a']; linarith
  let P' : ℕ → Polynomial ℝ := fun n ↦ gapPoly ha' ha'b hb1 n
  let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  let T := A.adjoint.comp A
  let Vb := ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r),
    Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
  have : Module.Finite ℂ Vb :=
    (bessel_eigenspace_finrank_le ν K hKm hKb (lt_trans ha (by exact_mod_cast hab))).1
  have : CompleteSpace Vb := FiniteDimensional.complete ℂ Vb
  have : Vb.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Vb
  let Q := Vb.starProjection
  let w : Fin d → Lp ℂ 2 ν := fun i ↦ (Q (ContinuousMap.toLp 2 ν ℂ (S (ks i))) : _)
  dsimp only [rankGe_ks, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz, q, hq⟩
    refine ⟨hz, ?_⟩
    have h_tend_mat := rankGe_ks_tendsto_gram μ Y K hKm hKb S hS ha hab hb1 d ks z hz
    have h_tend_det : Tendsto (fun n ↦ ‖(Matrix.of (fun i j : Fin d ↦
        poly_inner μ Y K (P' n) (S (ks i)) (S (ks j)) z)).det‖) atTop
        (𝓝 ‖(Matrix.of (fun i j : Fin d ↦ ⟪w i, w j⟫_ℂ)).det‖) :=
      continuous_norm.continuousAt.tendsto.comp
        ((Continuous.matrix_det continuous_id).continuousAt.tendsto.comp h_tend_mat)
    have h_det_ge : 1 / ((q : ℝ) + 1) ≤ ‖(Matrix.of (fun i j : Fin d ↦ ⟪w i, w j⟫_ℂ)).det‖ :=
      ge_of_tendsto h_tend_det (eventually_atTop.mpr ⟨q, hq⟩)
    have h_det_ne : (Matrix.of (fun i j : Fin d ↦ ⟪w i, w j⟫_ℂ)).det ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h_det_ge
      linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity]
    exact (gram_det_ne_zero_iff_linearIndependent w).mp h_det_ne
  · rintro ⟨hz, h_li⟩
    refine ⟨hz, ?_⟩
    have h_det_ne : (Matrix.of (fun i j : Fin d ↦ ⟪w i, w j⟫_ℂ)).det ≠ 0 :=
      (gram_det_ne_zero_iff_linearIndependent w).mpr h_li
    have h_det_pos : 0 < ‖(Matrix.of (fun i j : Fin d ↦ ⟪w i, w j⟫_ℂ)).det‖ :=
      norm_pos_iff.mpr h_det_ne
    obtain ⟨q, hq_lt⟩ := exists_nat_one_div_lt (half_pos h_det_pos)
    have h_tend_mat := rankGe_ks_tendsto_gram μ Y K hKm hKb S hS ha hab hb1 d ks z hz
    have h_tend_det : Tendsto (fun n ↦ ‖(Matrix.of (fun i j : Fin d ↦
        poly_inner μ Y K (P' n) (S (ks i)) (S (ks j)) z)).det‖) atTop
        (𝓝 ‖(Matrix.of (fun i j : Fin d ↦ ⟪w i, w j⟫_ℂ)).det‖) :=
      continuous_norm.continuousAt.tendsto.comp
        ((Continuous.matrix_det continuous_id).continuousAt.tendsto.comp h_tend_mat)
    have h_ev := h_tend_det.eventually (Ici_mem_nhds (hq_lt.trans (half_lt_self h_det_pos)))
    rw [eventually_atTop] at h_ev
    obtain ⟨N, hN⟩ := h_ev
    refine ⟨max q N, fun n hn ↦ ?_⟩
    have h1 : 1 / (((max q N : ℕ) : ℝ) + 1) ≤ 1 / ((q : ℝ) + 1) := by
      gcongr; exact_mod_cast le_max_left q N
    exact h1.trans (hN n (le_trans (le_max_right q N) hn))

private noncomputable def rankGe (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (S : ℕ → C(D, ℂ)) {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b)
    (hb1 : (b : ℝ) ≤ 1) (d : ℕ) : Set D :=
  ⋃ (ks : Fin d → ℕ), rankGe_ks μ Y K S ha hab hb1 ks

private lemma rankGe_iff (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (S : ℕ → C(D, ℂ)) (hS : ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1) (d : ℕ) (z : D) :
    z ∈ rankGe μ Y K S ha hab hb1 d ↔
      z ∈ gapSet μ Y K S ha hab hb1 ∧
        d ≤ Module.finrank ℂ (⨆ (r : ℝ) (_ : (b : ℝ) ≤ r),
          Module.End.eigenspace
            (((kernelOp (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) K hKm
                ⟨1, hKb⟩).adjoint.comp
              (kernelOp (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) K hKm ⟨1, hKb⟩)) :
              Module.End ℂ (Lp ℂ 2 (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)))
            (r : ℂ) :
          Submodule ℂ (Lp ℂ 2 (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z))) := by
  let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  let T := A.adjoint.comp A
  let Vb := ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r),
    Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
  have : Module.Finite ℂ Vb :=
    (bessel_eigenspace_finrank_le ν K hKm hKb (lt_trans ha (by exact_mod_cast hab))).1
  constructor
  · rintro ⟨_, ⟨ks, rfl⟩, hmem⟩
    rw [rankGe_ks_iff μ Y K hKm hKb S hS] at hmem
    refine ⟨hmem.1, ?_⟩
    let wV : Fin d → Vb := fun i ↦
      ⟨Vb.starProjection (ContinuousMap.toLp 2 ν ℂ (S (ks i))), Vb.starProjection_apply_mem _⟩
    have hw_li : LinearIndependent ℂ wV :=
      (Vb.subtype.linearIndependent_iff (LinearMap.ker_eq_bot.mpr Vb.subtype_injective)).mp hmem.2
    have hcard := hw_li.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact hcard
  · rintro ⟨hz, hd⟩
    change d ≤ Module.finrank ℂ Vb at hd
    have : CompleteSpace Vb := FiniteDimensional.complete ℂ Vb
    have : Vb.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Vb
    let Q := Vb.starProjection
    let wK : ℕ → Vb := fun k ↦ ⟨Q (ContinuousMap.toLp 2 ν ℂ (S k)), Vb.starProjection_apply_mem _⟩
    have h_span : Submodule.span ℂ (Set.range wK) = ⊤ := by
      let M : Submodule ℂ Vb := Submodule.span ℂ (Set.range wK)
      have hM_closed : IsClosed (M : Set Vb) := M.closed_of_finiteDimensional
      rw [← SetLike.coe_set_eq, Submodule.top_coe]
      refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
      have hv_cl : (v : Lp ℂ 2 ν) ∈ closure (Set.range fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)) :=
        (hS ν).closure_eq ▸ Set.mem_univ (v : Lp ℂ 2 ν)
      have hv_cl2 : v ∈ closure (Set.range wK) := by
        rw [mem_closure_iff_seq_limit] at hv_cl ⊢
        obtain ⟨u, hu_mem, hu_lim⟩ := hv_cl
        refine ⟨fun n ↦ ⟨Q (u n), Vb.starProjection_apply_mem _⟩, fun n ↦ ?_, ?_⟩
        · obtain ⟨k, hk⟩ := hu_mem n
          exact ⟨k, Subtype.ext (by simp [wK, hk])⟩
        · have h_tend : Tendsto (fun n ↦ Q (u n)) atTop (𝓝 (Q (v : Lp ℂ 2 ν))) :=
            Q.continuous.continuousAt.tendsto.comp hu_lim
          rw [Vb.starProjection_eq_self_iff.mpr v.2] at h_tend
          exact tendsto_subtype_rng.mpr h_tend
      exact hM_closed.closure_subset_iff.mpr (fun _ hx ↦ Submodule.subset_span hx) hv_cl2
    have h_ind : ∀ m ≤ d, ∃ ks : Fin m → ℕ, LinearIndependent ℂ (fun i ↦ wK (ks i)) := by
      intro m hm
      induction m with
      | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
      | succ m ih =>
        obtain ⟨ks, hks_li⟩ := ih (Nat.le_of_lt hm)
        let Sm : Submodule ℂ Vb := Submodule.span ℂ (Set.range fun i ↦ wK (ks i))
        have hSm_lt : Module.finrank ℂ Sm < Module.finrank ℂ Vb := by
          have h_rk : Module.finrank ℂ Sm = m := by
            have := finrank_span_eq_card hks_li
            rwa [Fintype.card_fin] at this
          omega
        have hSm_ne : Sm ≠ ⊤ := by
          intro h_top
          rw [h_top, finrank_top] at hSm_lt
          exact lt_irrefl _ hSm_lt
        have h_ex : ∃ k : ℕ, wK k ∉ Sm := by
          by_contra h_all
          push Not at h_all
          have hle : Submodule.span ℂ (Set.range wK) ≤ Sm :=
            Submodule.span_le.mpr (Set.range_subset_iff.mpr h_all)
          rw [h_span] at hle
          exact hSm_ne (top_le_iff.mp hle)
        obtain ⟨k, hk_not⟩ := h_ex
        refine ⟨Fin.snoc ks k, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
        rw [Fin.sum_univ_castSucc] at hg
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
        have h_last : g (Fin.last m) = 0 := by
          by_contra hne
          have h_mem : wK k ∈ Sm := by
            have heq : wK k = (-(g (Fin.last m))⁻¹) • ∑ i : Fin m, g i.castSucc • wK (ks i) := by
              have h1 : g (Fin.last m) • wK k = -(∑ i : Fin m, g i.castSucc • wK (ks i)) :=
                eq_neg_of_add_eq_zero_right hg
              calc wK k = (g (Fin.last m))⁻¹ • (g (Fin.last m) • wK k) := by
                    rw [inv_smul_smul₀ hne]
                _ = (g (Fin.last m))⁻¹ • (-(∑ i : Fin m, g i.castSucc • wK (ks i))) := by rw [h1]
                _ = (-(g (Fin.last m))⁻¹) • ∑ i : Fin m, g i.castSucc • wK (ks i) := by
                    rw [smul_neg, ← neg_smul]
            rw [heq]
            refine Sm.smul_mem _ (Sm.sum_mem fun i _ ↦ Sm.smul_mem _ ?_)
            exact Submodule.subset_span ⟨i, rfl⟩
          exact hk_not h_mem
        rw [h_last, zero_smul, add_zero] at hg
        have h_cast : ∀ i : Fin m, g i.castSucc = 0 := Fintype.linearIndependent_iff.mp hks_li _ hg
        intro i
        refine Fin.lastCases h_last h_cast i
    obtain ⟨ks, hks_li⟩ := h_ind d le_rfl
    refine Set.mem_iUnion.mpr ⟨ks, (rankGe_ks_iff μ Y K hKm hKb S hS ha hab hb1 d ks z).mpr ⟨hz, ?_⟩⟩
    exact (Vb.subtype.linearIndependent_iff (LinearMap.ker_eq_bot.mpr Vb.subtype_injective)).mpr
      hks_li

private lemma rankGe_inv (μ : Measure D) [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (hK_inv : ∀ u : KAlg, ∀ p : D × D, K (u • p.1, u • p.2) = K p)
    (S : ℕ → C(D, ℂ)) (hS : ∀ (ν : Measure D) [IsProbabilityMeasure ν],
      DenseRange (fun k ↦ ContinuousMap.toLp 2 ν ℂ (S k)))
    {a b : ℚ} (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1) (d : ℕ) (u : KAlg) :
    (fun z ↦ (rankGe μ Y K S ha hab hb1 d).indicator (1 : D → ℝ) (u • z)) =ᵐ[μ]
      (rankGe μ Y K S ha hab hb1 d).indicator 1 := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  filter_upwards [condExpKernel_smul_ae hmp Y u] with z hz
  obtain ⟨U, hU⟩ := lp_toLp_c_smul_unitary (κ z) (κ (u • z)) u hz K hKm hKb (hK_inv u)
  have hUT : ∀ f, U (((kernelOp (κ (u • z)) K hKm ⟨1, hKb⟩).adjoint.comp
      (kernelOp (κ (u • z)) K hKm ⟨1, hKb⟩)) f) =
      ((kernelOp (κ z) K hKm ⟨1, hKb⟩).adjoint.comp
        (kernelOp (κ z) K hKm ⟨1, hKb⟩)) (U f) := fun f ↦ by
    simp only [ContinuousLinearMap.comp_apply, (hU _).1, (hU _).2]
  have h_gap_iff := gapSet_mem_smul_iff μ Y K hKm hKb S hS ha hab hb1 u z hz (hK_inv u)
  let V₁ := ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
    (((kernelOp (κ z) K hKm ⟨1, hKb⟩).adjoint.comp
      (kernelOp (κ z) K hKm ⟨1, hKb⟩)) : Module.End ℂ (Lp ℂ 2 (κ z))) (r : ℂ)
  let V₂ := ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
    (((kernelOp (κ (u • z)) K hKm ⟨1, hKb⟩).adjoint.comp
      (kernelOp (κ (u • z)) K hKm ⟨1, hKb⟩)) : Module.End ℂ (Lp ℂ 2 (κ (u • z)))) (r : ℂ)
  have hU_mem : ∀ v ∈ V₂, U v ∈ V₁ := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem r x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem hbr y hy =>
        refine Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hbr ?_)
        rw [Module.End.mem_eigenspace_iff] at hy ⊢
        change ((kernelOp (κ (u • z)) K hKm ⟨1, hKb⟩).adjoint.comp
          (kernelOp (κ (u • z)) K hKm ⟨1, hKb⟩)) y = (r : ℂ) • y at hy
        change ((kernelOp (κ z) K hKm ⟨1, hKb⟩).adjoint.comp
          (kernelOp (κ z) K hKm ⟨1, hKb⟩)) (U y) = (r : ℂ) • U y
        rw [← hUT, hy, map_smul]
      | zero => simp
      | add x' y' _ _ hx' hy' => rw [map_add]; exact V₁.add_mem hx' hy'
    | zero => simp
    | add x' y' _ _ hx' hy' => rw [map_add]; exact V₁.add_mem hx' hy'
  have hUsymm_mem : ∀ v ∈ V₁, U.symm v ∈ V₂ := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem r x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem hbr y hy =>
        refine Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hbr ?_)
        rw [Module.End.mem_eigenspace_iff] at hy ⊢
        change ((kernelOp (κ z) K hKm ⟨1, hKb⟩).adjoint.comp
          (kernelOp (κ z) K hKm ⟨1, hKb⟩)) y = (r : ℂ) • y at hy
        change ((kernelOp (κ (u • z)) K hKm ⟨1, hKb⟩).adjoint.comp
          (kernelOp (κ (u • z)) K hKm ⟨1, hKb⟩)) (U.symm y) = (r : ℂ) • U.symm y
        apply U.injective
        rw [hUT, U.apply_symm_apply, hy, map_smul, U.apply_symm_apply]
      | zero => simp
      | add x' y' _ _ hx' hy' => rw [map_add]; exact V₂.add_mem hx' hy'
    | zero => simp
    | add x' y' _ _ hx' hy' => rw [map_add]; exact V₂.add_mem hx' hy'
  let e : V₂ ≃ₗ[ℂ] V₁ :=
    { toFun := fun v ↦ ⟨U v.1, hU_mem v.1 v.2⟩
      map_add' := fun x y ↦ Subtype.ext (U.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (U.map_smul c x.1)
      invFun := fun v ↦ ⟨U.symm v.1, hUsymm_mem v.1 v.2⟩
      left_inv := fun v ↦ Subtype.ext (U.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (U.apply_symm_apply v.1) }
  have h_iff : u • z ∈ rankGe μ Y K S ha hab hb1 d ↔ z ∈ rankGe μ Y K S ha hab hb1 d := by
    rw [rankGe_iff μ Y K hKm hKb S hS, rankGe_iff μ Y K hKm hKb S hS]
    refine and_congr h_gap_iff ?_
    change d ≤ Module.finrank ℂ V₂ ↔ d ≤ Module.finrank ℂ V₁
    rw [e.finrank_eq]
  by_cases hzs : z ∈ rankGe μ Y K S ha hab hb1 d
  · rw [Set.indicator_of_mem (h_iff.mpr hzs), Set.indicator_of_mem hzs]; simp
  · rw [Set.indicator_of_notMem (mt h_iff.mp hzs), Set.indicator_of_notMem hzs]

lemma exists_fixed_spectral_gap_ae {μ : Measure D} [IsProbabilityMeasure μ]
    (hμ : IsKAlgErgodic μ)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (hK_inv : ∀ u : KAlg, ∀ p : D × D, K (u • p.1, u • p.2) = K p)
    (hK_sq_pos : 0 < ∫ p, (K p) ^ 2 ∂(relProdMeasure μ Y.m)) :
    ∃ (a b : ℚ) (d : ℕ) (S : ℕ → C(D, ℂ)) (m_fn : D → ℕ) (seq : ℕ → (Fin d → ℕ)),
      0 < (a : ℝ) ∧ a < b ∧ (b : ℝ) ≤ 1 ∧ 1 ≤ d ∧
      DenseRange S ∧
      Measurable m_fn ∧
      (∀ x z : D, @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m x =
        @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z → m_fn x = m_fn z) ∧
      ∀ᵐ z ∂μ,
        let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
        let A := kernelOp ν K hKm ⟨1, hKb⟩
        let T := A.adjoint.comp A
        let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
          Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
        V (((a + b) / 2 : ℚ) : ℝ) = V (b : ℝ) ∧
        Module.finrank ℂ (V (b : ℝ)) = d ∧
        ∀ hb_pos : 0 < (b : ℝ),
          LinearIndependent ℂ (fun i : Fin d ↦
            letI : Module.Finite ℂ (V (b : ℝ)) :=
              (bessel_eigenspace_finrank_le ν K hKm hKb hb_pos).1
            letI : CompleteSpace (V (b : ℝ)) := FiniteDimensional.complete ℂ (V (b : ℝ))
            letI : (V (b : ℝ)).HasOrthogonalProjection :=
              Submodule.HasOrthogonalProjection.ofCompleteSpace (V (b : ℝ))
            (V (b : ℝ)).starProjection (ContinuousMap.toLp 2 ν ℂ (S (seq (m_fn z) i)))) := by
  classical
  obtain ⟨S, hS_dense, hS_lp⟩ := exists_dense_seq_cont_D
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let κ₀ : @ProbabilityTheory.Kernel D D borelD borelD :=
    κ.comap id (measurable_id.mono le_rfl Y.le)
  let NonZeroSet : Set D := {z : D | 0 < ∫ p : D × D, (K p) ^ 2 ∂((κ z).prod (κ z))}
  have hNZ_pos : 0 < μ NonZeroSet := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have h_ae0 : ∀ᵐ z ∂μ, ∫ x, ∫ y, (K (x, y)) ^ 2 ∂(κ z) ∂(κ z) = 0 := by
      have h_not : ∀ᵐ z ∂μ, z ∉ NonZeroSet := ae_iff.mpr (by simpa using h0)
      filter_upwards [h_not] with z hz
      have h_fub : ∫ p : D × D, (K p) ^ 2 ∂((κ z).prod (κ z)) =
          ∫ x, ∫ y, (K (x, y)) ^ 2 ∂(κ z) ∂(κ z) :=
        integral_prod _ (Integrable.of_bound (hKm.pow_const 2).aestronglyMeasurable 1
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (hKb p)))
      have h_nn : 0 ≤ ∫ p : D × D, (K p) ^ 2 ∂((κ z).prod (κ z)) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      simp only [NonZeroSet, Set.mem_ofPred_eq, not_lt] at hz
      linarith
    have h_int_sq : Integrable (fun p : D × D ↦ (K p) ^ 2) (relProdMeasure μ Y.m) :=
      Integrable.of_bound (hKm.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hKb p))
    rw [integral_relProdMeasure μ Y h_int_sq, integral_eq_zero_of_ae h_ae0] at hK_sq_pos
    exact lt_irrefl 0 hK_sq_pos
  have hNZ_sub : NonZeroSet ⊆
      ⋃ (p : {p : ℚ × ℚ // 0 < (p.1 : ℝ) ∧ p.1 < p.2 ∧ (p.2 : ℝ) ≤ 1}),
        rankGe μ Y K S p.2.1 p.2.2.1 p.2.2.2 1 := by
    intro z hz
    have hT_ne : (kernelOp (κ z) K hKm ⟨1, hKb⟩).adjoint.comp
        (kernelOp (κ z) K hKm ⟨1, hKb⟩) ≠ 0 :=
      kernelOp_t_ne_zero_of_integral_sq_pos (κ z) K hKm hKb hz
    obtain ⟨a, b, d, ha, hab, hb1, hd1, hV_eq, hd_eq⟩ :=
      spectral_gap_exists_of_ne_zero (κ z) K hKm hKb hT_ne
    have hz_gap : z ∈ gapSet μ Y K S ha hab hb1 :=
      gapSet_of_V_eq μ Y K hKm hKb S hS_lp ha hab hb1 z hV_eq
    refine Set.mem_iUnion.mpr ⟨⟨(a, b), ha, hab, hb1⟩, ?_⟩
    rw [rankGe_iff μ Y K hKm hKb S hS_lp]
    refine ⟨hz_gap, ?_⟩
    rw [hd_eq]
    exact hd1
  have h_exists_ab : ∃ (a b : ℚ) (ha : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) ≤ 1),
      0 < μ (rankGe μ Y K S ha hab hb1 1) := by
    by_contra h_all0
    push Not at h_all0
    have h_le : μ NonZeroSet ≤
        ∑' p : {p : ℚ × ℚ // 0 < (p.1 : ℝ) ∧ p.1 < p.2 ∧ (p.2 : ℝ) ≤ 1},
          μ (rankGe μ Y K S p.2.1 p.2.2.1 p.2.2.2 1) :=
      (measure_mono hNZ_sub).trans (measure_iUnion_le _)
    have h_tsum0 : (∑' p : {p : ℚ × ℚ // 0 < (p.1 : ℝ) ∧ p.1 < p.2 ∧ (p.2 : ℝ) ≤ 1},
        μ (rankGe μ Y K S p.2.1 p.2.2.1 p.2.2.2 1)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun p ↦ nonpos_iff_eq_zero.mp (h_all0 p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
    rw [h_tsum0] at h_le
    exact hNZ_pos.not_ge h_le
  obtain ⟨a, b, ha, hab, hb1, hRk1_pos⟩ := h_exists_ab
  have hRank_meas : ∀ d, MeasurableSet (rankGe μ Y K S ha hab hb1 d) := fun d ↦
    MeasurableSet.iUnion fun ks ↦ rankGe_ks_measurableSet μ Y K hKm S ha hab hb1 d ks
  have hRank_01 : ∀ d, μ (rankGe μ Y K S ha hab hb1 d) = 0 ∨
      μ (rankGe μ Y K S ha hab hb1 d) = 1 := fun d ↦ by
    have h_const := ae_eq_const_of_kAlg_ergodic hμ
      (measurable_one.indicator (hRank_meas d))
      (Integrable.indicator (integrable_const 1) (hRank_meas d))
      (rankGe_inv μ hmp Y K hKm hKb hK_inv S hS_lp ha hab hb1 d)
    have h_int_eq : ∫ x, (rankGe μ Y K S ha hab hb1 d).indicator (1 : D → ℝ) x ∂μ =
        μ.real (rankGe μ Y K S ha hab hb1 d) := by
      rw [integral_indicator (hRank_meas d)]; simp [Measure.real_def]
    rw [h_int_eq] at h_const
    by_cases h0 : μ (rankGe μ Y K S ha hab hb1 d) = 0
    · left; exact h0
    · right
      have h_pos : 0 < μ.real (rankGe μ Y K S ha hab hb1 d) := by
        rw [Measure.real_def, ENNReal.toReal_pos_iff]
        exact ⟨pos_iff_ne_zero.mpr h0, measure_lt_top _ _⟩
      have h_ae : ∀ᵐ z ∂μ, z ∈ rankGe μ Y K S ha hab hb1 d := by
        filter_upwards [h_const] with z hz
        by_contra hnot
        rw [Set.indicator_of_notMem hnot] at hz
        linarith
      have h_compl0 : μ (rankGe μ Y K S ha hab hb1 d)ᶜ = 0 := ae_iff.mp h_ae
      have h1 := measure_add_measure_compl (hRank_meas d) (μ := μ)
      rwa [h_compl0, add_zero, measure_univ] at h1
  have hRank1_one : μ (rankGe μ Y K S ha hab hb1 1) = 1 :=
    (hRank_01 1).resolve_left hRk1_pos.ne'
  let Dmax : ℕ := Nat.floor ((b : ℝ)⁻¹)
  have hb_pos : 0 < (b : ℝ) := lt_trans ha (by exact_mod_cast hab)
  have hRank_gt_Dmax : ∀ d > Dmax, rankGe μ Y K S ha hab hb1 d = ∅ := by
    intro d hd
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    rw [rankGe_iff μ Y K hKm hKb S hS_lp] at hz
    have h_rk := (bessel_eigenspace_finrank_le (κ z) K hKm hKb hb_pos).2
    have h_le : d ≤ Dmax := by
      refine Nat.le_floor ?_
      rw [inv_eq_one_div, le_div_iff₀ hb_pos]
      calc (d : ℝ) * (b : ℝ)
          ≤ (Module.finrank ℂ (⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
              (((kernelOp (κ z) K hKm ⟨1, hKb⟩).adjoint.comp
                (kernelOp (κ z) K hKm ⟨1, hKb⟩)) : Module.End ℂ (Lp ℂ 2 (κ z))) (r : ℂ) :
              Submodule ℂ (Lp ℂ 2 (κ z))) : ℝ) * (b : ℝ) := by
            gcongr; exact_mod_cast hz.2
        _ ≤ 1 := h_rk
    omega
  have h_exists_d : ∃ d : ℕ, 1 ≤ d ∧ μ (rankGe μ Y K S ha hab hb1 d) = 1 ∧
      μ (rankGe μ Y K S ha hab hb1 (d + 1)) = 0 := by
    let S_d : Finset ℕ := (Finset.Icc 1 Dmax).filter (fun d ↦ μ (rankGe μ Y K S ha hab hb1 d) = 1)
    have h_ne : S_d.Nonempty := by
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, hRank1_one⟩⟩
      by_contra hlt
      rw [not_le] at hlt
      rw [hRank_gt_Dmax 1 hlt, measure_empty] at hRank1_one
      exact zero_ne_one hRank1_one
    let d := S_d.max' h_ne
    have hd_mem := Finset.mem_filter.mp (S_d.max'_mem h_ne)
    refine ⟨d, (Finset.mem_Icc.mp hd_mem.1).1, hd_mem.2, ?_⟩
    rcases hRank_01 (d + 1) with h0 | h1
    · exact h0
    · exfalso
      have hd1_le : d + 1 ≤ Dmax := by
        by_contra hgt; rw [not_le] at hgt
        rw [hRank_gt_Dmax (d + 1) hgt, measure_empty] at h1; exact zero_ne_one h1
      have hd1_mem : d + 1 ∈ S_d :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hd1_le⟩, h1⟩
      have := S_d.le_max' (d + 1) hd1_mem
      omega
  obtain ⟨d, hd1, hRank_d_one, hRank_d1_zero⟩ := h_exists_d
  obtain ⟨seq, hseq_surj⟩ := exists_surjective_nat (Fin d → ℕ)
  let m_fn : D → ℕ := fun z ↦
    if h : ∃ m : ℕ, z ∈ rankGe_ks μ Y K S ha hab hb1 (seq m) then Nat.find h else 0
  have hm_fn_meas : Measurable m_fn := by
    refine measurable_to_countable' fun m ↦ ?_
    by_cases hm0 : m = 0
    · subst hm0
      have heq : m_fn ⁻¹' {0} =
          rankGe_ks μ Y K S ha hab hb1 (seq 0) ∪
            (⋂ k : ℕ, (rankGe_ks μ Y K S ha hab hb1 (seq k))ᶜ) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
          Set.mem_compl_iff, m_fn]
        split_ifs with h
        · rw [Nat.find_eq_zero]
          exact ⟨fun h0 ↦ Or.inl h0, fun h' ↦ h'.elim id fun h_all ↦
            by obtain ⟨k, hk⟩ := h; exact absurd hk (h_all k)⟩
        · push Not at h; simp [h]
      rw [heq]
      exact (rankGe_ks_measurableSet μ Y K hKm S ha hab hb1 d (seq 0)).union
        (MeasurableSet.iInter fun k ↦ (rankGe_ks_measurableSet μ Y K hKm S ha hab hb1 d (seq k)).compl)
    · have heq : m_fn ⁻¹' {m} =
          rankGe_ks μ Y K S ha hab hb1 (seq m) ∩
            ⋂ k ∈ Finset.range m, (rankGe_ks μ Y K S ha hab hb1 (seq k))ᶜ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_range, Set.mem_compl_iff, m_fn]
        split_ifs with h
        · exact Nat.find_eq_iff h
        · exact ⟨fun h0 ↦ absurd h0.symm hm0, fun ⟨hm, _⟩ ↦ absurd ⟨m, hm⟩ h⟩
      rw [heq]
      exact (rankGe_ks_measurableSet μ Y K hKm S ha hab hb1 d (seq m)).inter
        (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
          (rankGe_ks_measurableSet μ Y K hKm S ha hab hb1 d (seq k)).compl)
  have hm_fn_idem : ∀ x z : D, κ x = κ z → m_fn x = m_fn z := by
    intro x z hxz
    have h_kt : ∀ p, K_T_fn μ Y K x p = K_T_fn μ Y K z p := fun p ↦ by
      simp only [K_T_fn]; exact congrArg (fun ν ↦ ∫ w, K (w, p.1) * K (w, p.2) ∂ν) hxz
    have h_pow1 : ∀ n p, K_pow1_fn μ Y K n x p = K_pow1_fn μ Y K n z p := fun n ↦ by
      induction n with
      | zero => exact h_kt
      | succ n ih =>
        intro p
        simp only [K_pow1_fn]
        have h_fn : (fun w ↦ K_pow1_fn μ Y K n x (p.1, w) * K_T_fn μ Y K x (w, p.2)) =
            fun w ↦ K_pow1_fn μ Y K n z (p.1, w) * K_T_fn μ Y K z (w, p.2) :=
          funext fun w ↦ by rw [ih, h_kt]
        rw [h_fn]
        exact congrArg (fun ν ↦ ∫ w, K_pow1_fn μ Y K n z (p.1, w) * K_T_fn μ Y K z (w, p.2) ∂ν) hxz
    have h_pi : ∀ P f g, poly_inner μ Y K P f g x = poly_inner μ Y K P f g z := by
      intro P f g
      have h_kp : ∀ p, K_poly_fn μ Y K P x p = K_poly_fn μ Y K P z p := fun p ↦
        Finset.sum_congr rfl fun n _ ↦ by rw [h_pow1]
      dsimp only [poly_inner]
      simp_rw [h_kp]
      exact congrArg (fun ν ↦ ∫ x_1, ⟪∫ y, (K_poly_fn μ Y K P z (x_1, y) : ℂ) * f y ∂ν,
        ∫ y, (K_poly_fn μ Y K P z (x_1, y) : ℂ) * g y ∂ν⟫_ℂ ∂ν) hxz
    have h_gap : x ∈ gapSet μ Y K S ha hab hb1 ↔ z ∈ gapSet μ Y K S ha hab hb1 := by
      simp only [gapSet, Set.mem_ofPred_eq]
      have h_int_eq : ∀ k, (∫ y, ‖S k y‖ ^ 2 ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m x)) =
          ∫ y, ‖S k y‖ ^ 2 ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) :=
        fun k ↦ congrArg (fun ν ↦ ∫ y, ‖S k y‖ ^ 2 ∂ν) hxz
      simp_rw [h_pi, h_int_eq]
    have h_rk_eq : ∀ m, x ∈ rankGe_ks μ Y K S ha hab hb1 (seq m) ↔
        z ∈ rankGe_ks μ Y K S ha hab hb1 (seq m) := fun m ↦ by
      simp only [rankGe_ks, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx_gap, q, hq⟩; refine ⟨h_gap.mp hx_gap, q, fun n hn ↦ ?_⟩
        simpa only [h_pi] using hq n hn
      · rintro ⟨hz_gap, q, hq⟩; refine ⟨h_gap.mpr hz_gap, q, fun n hn ↦ ?_⟩
        simpa only [← h_pi] using hq n hn
    dsimp only [m_fn]
    have h_ex : (∃ m, x ∈ rankGe_ks μ Y K S ha hab hb1 (seq m)) ↔
        (∃ m, z ∈ rankGe_ks μ Y K S ha hab hb1 (seq m)) := exists_congr h_rk_eq
    by_cases hx : ∃ m, x ∈ rankGe_ks μ Y K S ha hab hb1 (seq m)
    · have hz := h_ex.mp hx
      rw [dite_eq_left hx, dite_eq_left hz]
      congr 1; ext m; exact h_rk_eq m
    · rw [dite_eq_right hx, dite_eq_right (mt h_ex.mpr hx)]
  refine ⟨a, b, d, S, m_fn, seq, ha, hab, hb1, hd1, hS_dense, hm_fn_meas, hm_fn_idem, ?_⟩
  have h_rkd_ae : ∀ᵐ z ∂μ, z ∈ rankGe μ Y K S ha hab hb1 d := by
    refine ae_iff.mpr ?_
    have := measure_compl (hRank_meas d) (measure_ne_top μ _)
    rw [hRank_d_one, measure_univ, tsub_self] at this
    exact this
  have h_not_rkd1_ae : ∀ᵐ z ∂μ, z ∉ rankGe μ Y K S ha hab hb1 (d + 1) :=
    ae_iff.mpr (by simpa using hRank_d1_zero)
  filter_upwards [h_rkd_ae, h_not_rkd1_ae] with z hz_rkd hz_not
  have hz_gap : z ∈ gapSet μ Y K S ha hab hb1 :=
    ((rankGe_iff μ Y K hKm hKb S hS_lp ha hab hb1 d z).mp hz_rkd).1
  refine ⟨gapSet_V_eq μ Y K hKm hKb S hS_lp ha hab hb1 z hz_gap, ?_, ?_⟩
  · rw [rankGe_iff μ Y K hKm hKb S hS_lp] at hz_rkd hz_not
    push Not at hz_not
    have h1 := hz_rkd.2
    have h2 := hz_not hz_gap
    dsimp only at h1 h2 ⊢
    omega
  · intro _
    have hz_ex : ∃ m, z ∈ rankGe_ks μ Y K S ha hab hb1 (seq m) := by
      obtain ⟨_, ⟨ks, rfl⟩, hmem⟩ := hz_rkd
      obtain ⟨m, rfl⟩ := hseq_surj ks
      exact ⟨m, hmem⟩
    have h_spec : z ∈ rankGe_ks μ Y K S ha hab hb1 (seq (m_fn z)) := by
      dsimp only [m_fn]; rw [dite_eq_left hz_ex]; exact Nat.find_spec hz_ex
    exact ((rankGe_ks_iff μ Y K hKm hKb S hS_lp ha hab hb1 d (seq (m_fn z)) z).mp h_spec).2

/-! ### 3. Exhaustion and existence of an ergodic compact tower (Lemma 3.1) -/

section Exhaustion

private lemma condExp_memLp_two {μ : Measure D} [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (f : Lp ℂ 2 μ) : MemLp (μ[(f : D → ℂ) | Y.m]) 2 μ := by
  have hf : MemLp (f : D → ℂ) 2 μ := Lp.memLp f
  exact (eLpNorm_condExp_le_eLpNorm (p := 2) (m := Y.m) (μ := μ)
    (f : D → ℂ) one_le_two).trans_lt hf.eLpNorm_lt_top

private noncomputable def condExpLpClm (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (condExp_memLp_two Y f).toLp (μ[(f : D → ℂ) | Y.m])
      map_add' := fun f g ↦ by
        ext1
        have hf_int : Integrable (f : D → ℂ) μ := (Lp.memLp f).integrable one_le_two
        have hg_int : Integrable (g : D → ℂ) μ := (Lp.memLp g).integrable one_le_two
        have h1 : (MemLp.toLp (μ[((f + g : Lp ℂ 2 μ) : D → ℂ) | Y.m])
            (condExp_memLp_two Y (f + g)) : D → ℂ) =ᵐ[μ]
            μ[(f : D → ℂ) + (g : D → ℂ) | Y.m] :=
          (MemLp.coeFn_toLp _).trans (condExp_congr_ae (Lp.coeFn_add f g))
        have h2 : μ[(f : D → ℂ) + (g : D → ℂ) | Y.m] =ᵐ[μ]
            μ[(f : D → ℂ) | Y.m] + μ[(g : D → ℂ) | Y.m] :=
          condExp_add hf_int hg_int Y.m
        have h3 : ((MemLp.toLp (μ[(f : D → ℂ) | Y.m]) (condExp_memLp_two Y f) +
            MemLp.toLp (μ[(g : D → ℂ) | Y.m]) (condExp_memLp_two Y g) :
              Lp ℂ 2 μ) : D → ℂ) =ᵐ[μ]
            μ[(f : D → ℂ) | Y.m] + μ[(g : D → ℂ) | Y.m] :=
          (Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))
        exact h1.trans (h2.trans h3.symm)
      map_smul' := fun c f ↦ by
        ext1
        have h1 : (MemLp.toLp (μ[((c • f : Lp ℂ 2 μ) : D → ℂ) | Y.m])
            (condExp_memLp_two Y (c • f)) : D → ℂ) =ᵐ[μ]
            μ[c • (f : D → ℂ) | Y.m] :=
          (MemLp.coeFn_toLp _).trans (condExp_congr_ae (Lp.coeFn_smul c f))
        have h2 : μ[c • (f : D → ℂ) | Y.m] =ᵐ[μ] c • μ[(f : D → ℂ) | Y.m] :=
          condExp_smul c (f : D → ℂ) Y.m
        have h3 : ((c • MemLp.toLp (μ[(f : D → ℂ) | Y.m]) (condExp_memLp_two Y f) :
            Lp ℂ 2 μ) : D → ℂ) =ᵐ[μ] c • μ[(f : D → ℂ) | Y.m] :=
          (Lp.coeFn_smul c _).trans ((MemLp.coeFn_toLp _).const_smul c)
        exact h1.trans (h2.trans h3.symm) }
    1
    (fun f ↦ by
      rw [one_mul]
      change ‖(condExp_memLp_two Y f).toLp _‖ ≤ ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top ?_
      calc eLpNorm ((condExp_memLp_two Y f).toLp (μ[(f : D → ℂ) | Y.m])) 2 μ
          = eLpNorm (μ[(f : D → ℂ) | Y.m]) 2 μ :=
            eLpNorm_congr_ae (MemLp.coeFn_toLp _)
        _ ≤ eLpNorm (f : D → ℂ) 2 μ :=
            eLpNorm_condExp_le_eLpNorm (f : D → ℂ) one_le_two)

private noncomputable def lpSubspace (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := { f : Lp ℂ 2 μ | ∃ g : D → ℂ, StronglyMeasurable[Y.m] g ∧ (f : D → ℂ) =ᵐ[μ] g }
  add_mem' := fun ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩ ↦
    ⟨g₁ + g₂, hg₁.add hg₂, (Lp.coeFn_add _ _).trans (h₁.add h₂)⟩
  zero_mem' := ⟨0, stronglyMeasurable_zero, Lp.coeFn_zero _ _ _⟩
  smul_mem' := fun c _ ⟨g, hg, h⟩ ↦
    ⟨c • g, hg.const_smul c, (Lp.coeFn_smul c _).trans (h.const_smul c)⟩

private lemma mem_lpSubspace_iff_condExp {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (f : Lp ℂ 2 μ) :
    f ∈ lpSubspace μ Y ↔ condExpLpClm μ Y f = f := by
  constructor
  · rintro ⟨g, hg, hfg⟩
    ext1
    have hf_int : Integrable (f : D → ℂ) μ := (Lp.memLp f).integrable one_le_two
    have hg_int : Integrable g μ := hf_int.congr hfg
    have h1 : (condExpLpClm μ Y f : D → ℂ) =ᵐ[μ] μ[(f : D → ℂ) | Y.m] :=
      MemLp.coeFn_toLp (condExp_memLp_two Y f)
    have h2 : μ[(f : D → ℂ) | Y.m] =ᵐ[μ] μ[g | Y.m] := condExp_congr_ae hfg
    have h3 : μ[g | Y.m] = g := condExp_of_stronglyMeasurable Y.le hg hg_int
    rw [h3] at h2
    exact h1.trans (h2.trans hfg.symm)
  · intro h
    refine ⟨μ[(f : D → ℂ) | Y.m], stronglyMeasurable_condExp, ?_⟩
    have h1 : (f : D → ℂ) =ᵐ[μ] (condExpLpClm μ Y f : D → ℂ) :=
      ae_of_all _ fun d ↦ by rw [h]
    exact h1.trans (MemLp.coeFn_toLp (condExp_memLp_two Y f))

private lemma lpSubspace_isClosed (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor) :
    IsClosed (lpSubspace μ Y : Set (Lp ℂ 2 μ)) := by
  have heq : (lpSubspace μ Y : Set (Lp ℂ 2 μ)) =
      (fun f : Lp ℂ 2 μ ↦ condExpLpClm μ Y f - f) ⁻¹' {0} := by
    ext f
    simp [mem_lpSubspace_iff_condExp, sub_eq_zero]
  rw [heq]
  exact isClosed_singleton.preimage ((condExpLpClm μ Y).continuous.sub continuous_id)

private lemma lpSubspace_mono {μ : Measure D} [IsProbabilityMeasure μ] {Y₁ Y₂ : KAlgFactor}
    (hle : Y₁.m ≤ Y₂.m) : lpSubspace μ Y₁ ≤ lpSubspace μ Y₂ :=
  fun _ ⟨g, hg, hfg⟩ ↦ ⟨g, hg.mono hle, hfg⟩

private noncomputable def towerDefect (μ : Measure D) [IsProbabilityMeasure μ]
    (D_seq : ℕ → Lp ℂ 2 μ) (Y : KAlgFactor) : ℝ :=
  let S_Y := lpSubspace μ Y
  haveI : CompleteSpace S_Y := (lpSubspace_isClosed μ Y).completeSpace_coe
  haveI : S_Y.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S_Y
  ∑' k : ℕ, (1 / 2 : ℝ) ^ k / (1 + ‖D_seq k‖ ^ 2) *
    ‖D_seq k - S_Y.starProjection (D_seq k)‖ ^ 2

private lemma towerDefect_summable {μ : Measure D} [IsProbabilityMeasure μ]
    (D_seq : ℕ → Lp ℂ 2 μ) (Y : KAlgFactor) :
    let S_Y := lpSubspace μ Y
    haveI : CompleteSpace S_Y := (lpSubspace_isClosed μ Y).completeSpace_coe
    haveI : S_Y.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S_Y
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k / (1 + ‖D_seq k‖ ^ 2) *
      ‖D_seq k - S_Y.starProjection (D_seq k)‖ ^ 2) := by
  let S_Y := lpSubspace μ Y
  have : CompleteSpace S_Y := (lpSubspace_isClosed μ Y).completeSpace_coe
  have : S_Y.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S_Y
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  have hproj_le : ‖D_seq k - S_Y.starProjection (D_seq k)‖ ≤ ‖D_seq k‖ := by
    have h0 := S_Y.starProjection_inner_eq_zero (D_seq k) _
      (S_Y.starProjection_apply_mem (D_seq k))
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
    have hsum : (D_seq k - S_Y.starProjection (D_seq k)) + S_Y.starProjection (D_seq k) =
        D_seq k := sub_add_cancel _ _
    rw [hsum] at hpyth
    have hsq : ‖D_seq k - S_Y.starProjection (D_seq k)‖ ^ 2 ≤ ‖D_seq k‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(S_Y.starProjection (D_seq k) : Lp ℂ 2 μ)‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have h1 : ‖D_seq k - S_Y.starProjection (D_seq k)‖ ^ 2 / (1 + ‖D_seq k‖ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hsq : ‖D_seq k - S_Y.starProjection (D_seq k)‖ ^ 2 ≤ ‖D_seq k‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hproj_le 2
    linarith
  calc (1 / 2 : ℝ) ^ k / (1 + ‖D_seq k‖ ^ 2) * ‖D_seq k - S_Y.starProjection (D_seq k)‖ ^ 2
      = (1 / 2 : ℝ) ^ k * (‖D_seq k - S_Y.starProjection (D_seq k)‖ ^ 2 /
          (1 + ‖D_seq k‖ ^ 2)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ k * 1 := by gcongr
    _ = (1 / 2 : ℝ) ^ k := mul_one _

private lemma towerDefect_nonneg {μ : Measure D} [IsProbabilityMeasure μ]
    (D_seq : ℕ → Lp ℂ 2 μ) (Y : KAlgFactor) : 0 ≤ towerDefect μ D_seq Y :=
  tsum_nonneg fun _ ↦ by positivity

private lemma norm_sub_starProjection_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (x y : H) (hy : y ∈ K) :
    ‖x - K.starProjection x‖ ≤ ‖x - y‖ := by
  have h0 : ⟪x - K.starProjection x, K.starProjection x - y⟫_ℂ = 0 :=
    K.starProjection_inner_eq_zero x _ (K.sub_mem (K.starProjection_apply_mem x) hy)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  have hsum : (x - K.starProjection x) + (K.starProjection x - y) = x - y := by abel
  rw [hsum] at hpyth
  have hsq : ‖x - K.starProjection x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖K.starProjection x - y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma towerDefect_mono {μ : Measure D} [IsProbabilityMeasure μ]
    (D_seq : ℕ → Lp ℂ 2 μ) {Y₁ Y₂ : KAlgFactor} (hle : Y₁.m ≤ Y₂.m) :
    towerDefect μ D_seq Y₂ ≤ towerDefect μ D_seq Y₁ := by
  dsimp only [towerDefect]
  refine (towerDefect_summable D_seq Y₂).tsum_le_tsum (fun k ↦ ?_)
    (towerDefect_summable D_seq Y₁)
  have : CompleteSpace (lpSubspace μ Y₁) := (lpSubspace_isClosed μ Y₁).completeSpace_coe
  have : (lpSubspace μ Y₁).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have : CompleteSpace (lpSubspace μ Y₂) := (lpSubspace_isClosed μ Y₂).completeSpace_coe
  have : (lpSubspace μ Y₂).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hmem : ((lpSubspace μ Y₁).starProjection (D_seq k) : Lp ℂ 2 μ) ∈ lpSubspace μ Y₂ :=
    lpSubspace_mono hle ((lpSubspace μ Y₁).starProjection_apply_mem (D_seq k))
  have hle_norm := norm_sub_starProjection_le (lpSubspace μ Y₂) (D_seq k) _ hmem
  gcongr

private lemma towerDefect_strict_mono {μ : Measure D} [IsProbabilityMeasure μ]
    (D_seq : ℕ → Lp ℂ 2 μ) (hD : DenseRange D_seq) {Y₁ Y₂ : KAlgFactor}
    (hle : Y₁.m ≤ Y₂.m) (hlt : lpSubspace μ Y₁ < lpSubspace μ Y₂) :
    towerDefect μ D_seq Y₂ < towerDefect μ D_seq Y₁ := by
  have : CompleteSpace (lpSubspace μ Y₁) := (lpSubspace_isClosed μ Y₁).completeSpace_coe
  have : (lpSubspace μ Y₁).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have : CompleteSpace (lpSubspace μ Y₂) := (lpSubspace_isClosed μ Y₂).completeSpace_coe
  have : (lpSubspace μ Y₂).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  obtain ⟨f, hf₂, hf₁⟩ := IsConcreteLE.exists_of_lt hlt
  have hpos : 0 < ‖f - (lpSubspace μ Y₁).starProjection f‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    exact hf₁ (heq ▸ (lpSubspace μ Y₁).starProjection_apply_mem f)
  rw [Metric.denseRange_iff] at hD
  obtain ⟨k, hk⟩ := hD f (‖f - (lpSubspace μ Y₁).starProjection f‖ / 3) (by positivity)
  have h2_le : ‖D_seq k - (lpSubspace μ Y₂).starProjection (D_seq k)‖ <
      ‖f - (lpSubspace μ Y₁).starProjection f‖ / 3 := by
    calc ‖D_seq k - (lpSubspace μ Y₂).starProjection (D_seq k)‖
        ≤ ‖D_seq k - f‖ := norm_sub_starProjection_le (lpSubspace μ Y₂) (D_seq k) f hf₂
      _ = dist f (D_seq k) := by rw [dist_comm, dist_eq_norm]
      _ < ‖f - (lpSubspace μ Y₁).starProjection f‖ / 3 := hk
  have h1_ge : 2 / 3 * ‖f - (lpSubspace μ Y₁).starProjection f‖ <
      ‖D_seq k - (lpSubspace μ Y₁).starProjection (D_seq k)‖ := by
    have htri : ‖f - (lpSubspace μ Y₁).starProjection (D_seq k)‖ ≤
        ‖f - D_seq k‖ + ‖D_seq k - (lpSubspace μ Y₁).starProjection (D_seq k)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hmin : ‖f - (lpSubspace μ Y₁).starProjection f‖ ≤
        ‖f - (lpSubspace μ Y₁).starProjection (D_seq k)‖ :=
      norm_sub_starProjection_le (lpSubspace μ Y₁) f _
        ((lpSubspace μ Y₁).starProjection_apply_mem (D_seq k))
    have hfd : ‖f - D_seq k‖ < ‖f - (lpSubspace μ Y₁).starProjection f‖ / 3 := by
      simpa [dist_eq_norm] using hk
    linarith
  have hk_lt : (1 / 2 : ℝ) ^ k / (1 + ‖D_seq k‖ ^ 2) *
      ‖D_seq k - (lpSubspace μ Y₂).starProjection (D_seq k)‖ ^ 2 <
      (1 / 2 : ℝ) ^ k / (1 + ‖D_seq k‖ ^ 2) *
      ‖D_seq k - (lpSubspace μ Y₁).starProjection (D_seq k)‖ ^ 2 := by
    have hsq : ‖D_seq k - (lpSubspace μ Y₂).starProjection (D_seq k)‖ ^ 2 <
        ‖D_seq k - (lpSubspace μ Y₁).starProjection (D_seq k)‖ ^ 2 := by
      have h1 : ‖D_seq k - (lpSubspace μ Y₂).starProjection (D_seq k)‖ <
          ‖D_seq k - (lpSubspace μ Y₁).starProjection (D_seq k)‖ := by linarith
      nlinarith [norm_nonneg (D_seq k - (lpSubspace μ Y₂).starProjection (D_seq k))]
    have hc : 0 < (1 / 2 : ℝ) ^ k / (1 + ‖D_seq k‖ ^ 2) := by positivity
    exact mul_lt_mul_of_pos_left hsq hc
  dsimp only [towerDefect]
  exact (towerDefect_summable D_seq Y₂).tsum_lt_tsum (fun j ↦ by
    have hmem : ((lpSubspace μ Y₁).starProjection (D_seq j) : Lp ℂ 2 μ) ∈ lpSubspace μ Y₂ :=
      lpSubspace_mono hle ((lpSubspace μ Y₁).starProjection_apply_mem (D_seq j))
    have hle_norm := norm_sub_starProjection_le (lpSubspace μ Y₂) (D_seq j) _ hmem
    gcongr) hk_lt (towerDefect_summable D_seq Y₁)

private lemma exists_maximal_compact_tower_factor (μ : Measure D) [IsProbabilityMeasure μ] :
    ∃ Y : KAlgFactor, IsCompactTowerFactor μ Y ∧
      ∀ Y' : KAlgFactor, Y.m ≤ Y'.m → HasCompactApprox μ Y Y' →
        lpSubspace μ Y = lpSubspace μ Y' := by
  classical
  have := separableSpace_lp_D μ
  obtain ⟨D_seq, hD_seq⟩ := TopologicalSpace.exists_dense_seq (Lp ℂ 2 μ)
  let P (W : KAlgFactor) (n : ℕ) : KAlgFactor → Prop := fun Y' ↦
    IsCompactTowerFactor μ Y' ∧ W.m ≤ Y'.m
  let infVal (W : KAlgFactor) : ℝ :=
    sInf { t : ℝ | ∃ Y' : KAlgFactor, IsCompactTowerFactor μ Y' ∧ W.m ≤ Y'.m ∧
      t = towerDefect μ D_seq Y' }
  have h_step : ∀ W : KAlgFactor, IsCompactTowerFactor μ W → ∀ n : ℕ,
      ∃ Y' : KAlgFactor, IsCompactTowerFactor μ Y' ∧ W.m ≤ Y'.m ∧
        towerDefect μ D_seq Y' ≤ infVal W + 1 / ((n : ℝ) + 1) := by
    intro W hW n
    let S : Set ℝ := { t : ℝ | ∃ Y' : KAlgFactor, IsCompactTowerFactor μ Y' ∧ W.m ≤ Y'.m ∧
      t = towerDefect μ D_seq Y' }
    have hS_ne : S.Nonempty := ⟨towerDefect μ D_seq W, W, hW, le_rfl, rfl⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ⟨Y', _, _, ht⟩ ↦ ht ▸ towerDefect_nonneg D_seq Y'⟩
    obtain ⟨t, ⟨Y', hY', hWY', rfl⟩, ht_lt⟩ :=
      Real.lt_sInf_add_pos hS_ne (by positivity : 0 < 1 / ((n : ℝ) + 1))
    exact ⟨Y', hY', hWY', ht_lt.le⟩
  let seq_step : ℕ → { Y : KAlgFactor // IsCompactTowerFactor μ Y } :=
    Nat.rec ⟨KAlgFactor.bot, IsCompactTowerFactor.bot⟩ fun n prev ↦
      let h := h_step prev.1 prev.2 n
      ⟨h.choose, h.choose_spec.1⟩
  let Y_seq : ℕ → KAlgFactor := fun n ↦ (seq_step n).1
  have hY_tower : ∀ n, IsCompactTowerFactor μ (Y_seq n) := fun n ↦ (seq_step n).2
  have hY_mono : ∀ n, (Y_seq n).m ≤ (Y_seq (n + 1)).m := fun n ↦
    (h_step (seq_step n).1 (seq_step n).2 n).choose_spec.2.1
  have hY_defect : ∀ n, towerDefect μ D_seq (Y_seq (n + 1)) ≤
      infVal (Y_seq n) + 1 / ((n : ℝ) + 1) := fun n ↦
    (h_step (seq_step n).1 (seq_step n).2 n).choose_spec.2.2
  let Y_inf : KAlgFactor := KAlgFactor.iSup Y_seq
  refine ⟨Y_inf, IsCompactTowerFactor.iSup hY_tower hY_mono, fun Y' hle hca ↦ ?_⟩
  by_contra hne
  have hlt : lpSubspace μ Y_inf < lpSubspace μ Y' :=
    lt_of_le_of_ne (lpSubspace_mono hle) hne
  have h_gap : 0 < towerDefect μ D_seq Y_inf - towerDefect μ D_seq Y' :=
    sub_pos.mpr (towerDefect_strict_mono D_seq hD_seq hle hlt)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt h_gap
  have hY'_tower : IsCompactTowerFactor μ Y' :=
    IsCompactTowerFactor.succ (IsCompactTowerFactor.iSup hY_tower hY_mono) hle hca
  have hYN_le_inf : (Y_seq N).m ≤ Y_inf.m := KAlgFactor.le_iSup Y_seq N
  have hYN1_le_inf : (Y_seq (N + 1)).m ≤ Y_inf.m := KAlgFactor.le_iSup Y_seq (N + 1)
  have hYN_le_Y' : (Y_seq N).m ≤ Y'.m := hYN_le_inf.trans hle
  have h_inf_le : infVal (Y_seq N) ≤ towerDefect μ D_seq Y' := by
    refine csInf_le ⟨0, fun t ⟨W, _, _, ht⟩ ↦ ht ▸ towerDefect_nonneg D_seq W⟩ ?_
    exact ⟨Y', hY'_tower, hYN_le_Y', rfl⟩
  have h_d1 : towerDefect μ D_seq Y_inf ≤ towerDefect μ D_seq (Y_seq (N + 1)) :=
    towerDefect_mono D_seq hYN1_le_inf
  linarith [hY_defect N]

end Exhaustion

section CompactApproxClosure

private def HasCompactApproxFun (μ : Measure D) (W Y : KAlgFactor) (H : D → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (Hr : Fin q → D → ℂ) (B : ℝ),
      (∀ r, StronglyMeasurable[Y.m] (Hr r) ∧ ∃ M, ∀ d, ‖Hr r d‖ ≤ M) ∧ 0 ≤ B ∧
      ∀ u : KAlg, ∃ b : Fin q → D → ℂ,
        (∀ r, StronglyMeasurable[W.m] (b r) ∧ ∀ d, ‖b r d‖ ≤ B) ∧
        (∫ d, ‖H (u • d) - ∑ r, b r d * Hr r d‖ ^ 2 ∂μ) < ε ^ 2

private lemma hasCompactApproxFun_const (μ : Measure D) [IsProbabilityMeasure μ]
    (W Y : KAlgFactor) (c : ℂ) : HasCompactApproxFun μ W Y (fun _ ↦ c) := by
  intro ε hε
  refine ⟨1, fun _ _ ↦ 1, ‖c‖, fun _ ↦ ⟨stronglyMeasurable_const, ⟨1, fun _ ↦ by simp⟩⟩,
    norm_nonneg c, fun _ ↦ ⟨fun _ _ ↦ c, fun _ ↦ ⟨stronglyMeasurable_const, fun _ ↦ le_rfl⟩, ?_⟩⟩
  simp [hε]

private lemma hasCompactApproxFun_of_W (μ : Measure D) [IsProbabilityMeasure μ]
    (W Y : KAlgFactor) (_hle : W.m ≤ Y.m) {H : D → ℂ} (hH : StronglyMeasurable[W.m] H)
    (hH_bd : ∃ M, ∀ d, ‖H d‖ ≤ M) : HasCompactApproxFun μ W Y H := by
  intro ε hε
  obtain ⟨M, hM⟩ := hH_bd
  have hM0 : 0 ≤ M := (norm_nonneg (H default)).trans (hM default)
  refine ⟨1, fun _ _ ↦ 1, M, fun _ ↦ ⟨stronglyMeasurable_const, ⟨1, fun _ ↦ by simp⟩⟩,
    hM0, fun u ↦ ⟨fun _ d ↦ H (u • d), fun _ ↦ ⟨hH.comp_measurable (W.smul_measurable u),
      fun d ↦ hM (u • d)⟩, ?_⟩⟩
  simp [hε]

private lemma hasCompactApproxFun_smul (μ : Measure D) [IsProbabilityMeasure μ]
    (W Y : KAlgFactor) (c : ℂ) {H : D → ℂ} (hH : HasCompactApproxFun μ W Y H) :
    HasCompactApproxFun μ W Y (fun d ↦ c * H d) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc; simpa using hasCompactApproxFun_const μ W Y 0 ε hε
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨q, Hr, B, hHr, hB0, happrox⟩ := hH (ε / ‖c‖) (div_pos hε hc_pos)
  refine ⟨q, Hr, ‖c‖ * B, hHr, mul_nonneg hc_pos.le hB0, fun u ↦ ?_⟩
  obtain ⟨b, hb, hint⟩ := happrox u
  refine ⟨fun r d ↦ c * b r d, fun r ↦ ⟨(hb r).1.const_mul c, fun d ↦ ?_⟩, ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hb r).2 d) hc_pos.le
  · have h_eq : ∀ d, c * H (u • d) - ∑ r, (c * b r d) * Hr r d =
        c * (H (u • d) - ∑ r, b r d * Hr r d) := fun d ↦ by
      simp only [mul_assoc, ← Finset.mul_sum, mul_sub]
    simp_rw [h_eq, norm_mul, mul_pow, integral_const_mul]
    calc ‖c‖ ^ 2 * ∫ d, ‖H (u • d) - ∑ r, b r d * Hr r d‖ ^ 2 ∂μ
        < ‖c‖ ^ 2 * (ε / ‖c‖) ^ 2 := mul_lt_mul_of_pos_left hint (sq_pos_of_pos hc_pos)
      _ = ε ^ 2 := by field_simp

private lemma hasCompactApproxFun_star (μ : Measure D) [IsProbabilityMeasure μ]
    (W Y : KAlgFactor) {H : D → ℂ} (hH : HasCompactApproxFun μ W Y H) :
    HasCompactApproxFun μ W Y (fun d ↦ star (H d)) := by
  intro ε hε
  obtain ⟨q, Hr, B, hHr, hB0, happrox⟩ := hH ε hε
  refine ⟨q, fun r d ↦ star (Hr r d), B,
    fun r ↦ ⟨continuous_star.comp_stronglyMeasurable (hHr r).1, ?_⟩, hB0, fun u ↦ ?_⟩
  · obtain ⟨M, hM⟩ := (hHr r).2
    exact ⟨M, fun d ↦ by simpa using hM d⟩
  · obtain ⟨b, hb, hint⟩ := happrox u
    refine ⟨fun r d ↦ star (b r d),
      fun r ↦ ⟨continuous_star.comp_stronglyMeasurable (hb r).1,
        fun d ↦ by simpa using (hb r).2 d⟩, ?_⟩
    have h_eq : ∀ d, ‖star (H (u • d)) - ∑ r, star (b r d) * star (Hr r d)‖ ^ 2 =
        ‖H (u • d) - ∑ r, b r d * Hr r d‖ ^ 2 := fun d ↦ by
      rw [← norm_star (H (u • d) - ∑ r, b r d * Hr r d)]
      congr 1
      simp only [star_sub, star_sum, star_mul, mul_comm]
    have h_int_eq : (∫ d, ‖star (H (u • d)) - ∑ r, star (b r d) * star (Hr r d)‖ ^ 2 ∂μ) =
        ∫ d, ‖H (u • d) - ∑ r, b r d * Hr r d‖ ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all _ h_eq)
    rwa [h_int_eq]

private lemma hasCompactApproxFun_add (μ : Measure D) [IsProbabilityMeasure μ]
    (W Y : KAlgFactor) {H₁ H₂ : D → ℂ}
    (h₁_m : StronglyMeasurable[borelD] H₁) (h₁_bd : ∃ M, ∀ d, ‖H₁ d‖ ≤ M)
    (h₂_m : StronglyMeasurable[borelD] H₂) (h₂_bd : ∃ M, ∀ d, ‖H₂ d‖ ≤ M)
    (h₁ : HasCompactApproxFun μ W Y H₁) (h₂ : HasCompactApproxFun μ W Y H₂) :
    HasCompactApproxFun μ W Y (fun d ↦ H₁ d + H₂ d) := by
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := h₁_bd
  obtain ⟨M₂, hM₂⟩ := h₂_bd
  obtain ⟨q₁, Hr₁, B₁, hHr₁, hB₁, ha₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨q₂, Hr₂, B₂, hHr₂, hB₂, ha₂⟩ := h₂ (ε / 2) (half_pos hε)
  let Hr : Fin (q₁ + q₂) → D → ℂ := Fin.addCases Hr₁ Hr₂
  refine ⟨q₁ + q₂, Hr, max B₁ B₂, fun r ↦ ?_, le_max_of_le_left hB₁, fun u ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
    · dsimp only [Hr]; rw [Fin.addCases_left]; exact hHr₁ i
    · dsimp only [Hr]; rw [Fin.addCases_right]; exact hHr₂ j
  · obtain ⟨b₁, hb₁, hi₁⟩ := ha₁ u
    obtain ⟨b₂, hb₂, hi₂⟩ := ha₂ u
    let b : Fin (q₁ + q₂) → D → ℂ := Fin.addCases b₁ b₂
    refine ⟨b, fun r ↦ ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · dsimp only [b]; rw [Fin.addCases_left]
        exact ⟨(hb₁ i).1, fun d ↦ ((hb₁ i).2 d).trans (le_max_left _ _)⟩
      · dsimp only [b]; rw [Fin.addCases_right]
        exact ⟨(hb₂ j).1, fun d ↦ ((hb₂ j).2 d).trans (le_max_right _ _)⟩
    · have hsum : ∀ d, ∑ r, b r d * Hr r d =
          (∑ i, b₁ i d * Hr₁ i d) + (∑ j, b₂ j d * Hr₂ j d) := fun d ↦ by
        simp [b, Hr, Fin.sum_univ_add]
      simp_rw [hsum]
      let f₁ : D → ℂ := fun d ↦ H₁ (u • d) - ∑ i, b₁ i d * Hr₁ i d
      let f₂ : D → ℂ := fun d ↦ H₂ (u • d) - ∑ j, b₂ j d * Hr₂ j d
      have hf₁_m : StronglyMeasurable[borelD] f₁ := by
        refine (h₁_m.comp_measurable (continuous_const_smul u).measurable).sub ?_
        exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
          ((hb₁ i).1.mono W.le).mul ((hHr₁ i).1.mono Y.le)
      have hf₂_m : StronglyMeasurable[borelD] f₂ := by
        refine (h₂_m.comp_measurable (continuous_const_smul u).measurable).sub ?_
        exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          ((hb₂ j).1.mono W.le).mul ((hHr₂ j).1.mono Y.le)
      have hf₁_bd : ∃ C, ∀ d, ‖f₁ d‖ ^ 2 ≤ C := by
        choose Mr hMr using fun i ↦ (hHr₁ i).2
        refine ⟨(M₁ + ∑ i, B₁ * Mr i) ^ 2, fun d ↦ ?_⟩
        have hle : ‖f₁ d‖ ≤ M₁ + ∑ i, B₁ * Mr i := by
          calc ‖H₁ (u • d) - ∑ i, b₁ i d * Hr₁ i d‖
              ≤ ‖H₁ (u • d)‖ + ‖∑ i, b₁ i d * Hr₁ i d‖ := norm_sub_le _ _
            _ ≤ M₁ + ∑ i, ‖b₁ i d * Hr₁ i d‖ := add_le_add (hM₁ _) (norm_sum_le _ _)
            _ ≤ M₁ + ∑ i, B₁ * Mr i := by
                gcongr with i _
                rw [norm_mul]
                exact mul_le_mul ((hb₁ i).2 d) (hMr i d) (norm_nonneg _) hB₁
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hf₂_bd : ∃ C, ∀ d, ‖f₂ d‖ ^ 2 ≤ C := by
        choose Mr hMr using fun j ↦ (hHr₂ j).2
        refine ⟨(M₂ + ∑ j, B₂ * Mr j) ^ 2, fun d ↦ ?_⟩
        have hle : ‖f₂ d‖ ≤ M₂ + ∑ j, B₂ * Mr j := by
          calc ‖H₂ (u • d) - ∑ j, b₂ j d * Hr₂ j d‖
              ≤ ‖H₂ (u • d)‖ + ‖∑ j, b₂ j d * Hr₂ j d‖ := norm_sub_le _ _
            _ ≤ M₂ + ∑ j, ‖b₂ j d * Hr₂ j d‖ := add_le_add (hM₂ _) (norm_sum_le _ _)
            _ ≤ M₂ + ∑ j, B₂ * Mr j := by
                gcongr with j _
                rw [norm_mul]
                exact mul_le_mul ((hb₂ j).2 d) (hMr j d) (norm_nonneg _) hB₂
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hint1 : Integrable (fun d ↦ ‖f₁ d‖ ^ 2) μ :=
        Integrable.of_bound (hf₁_m.norm.pow 2).aestronglyMeasurable hf₁_bd.choose
          (ae_of_all _ fun d ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact hf₁_bd.choose_spec d)
      have hint2 : Integrable (fun d ↦ ‖f₂ d‖ ^ 2) μ :=
        Integrable.of_bound (hf₂_m.norm.pow 2).aestronglyMeasurable hf₂_bd.choose
          (ae_of_all _ fun d ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact hf₂_bd.choose_spec d)
      have hint_sum : Integrable (fun d ↦ ‖f₁ d + f₂ d‖ ^ 2) μ :=
        Integrable.of_bound ((hf₁_m.add hf₂_m).norm.pow 2).aestronglyMeasurable
          (2 * hf₁_bd.choose + 2 * hf₂_bd.choose)
          (ae_of_all _ fun d ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have htri := norm_add_le (f₁ d) (f₂ d)
            have hsq : ‖f₁ d + f₂ d‖ ^ 2 ≤ 2 * ‖f₁ d‖ ^ 2 + 2 * ‖f₂ d‖ ^ 2 := by
              nlinarith [htri, norm_nonneg (f₁ d + f₂ d), norm_nonneg (f₁ d),
                norm_nonneg (f₂ d), sq_nonneg (‖f₁ d‖ - ‖f₂ d‖)]
            linarith [hf₁_bd.choose_spec d, hf₂_bd.choose_spec d])
      have h_eq : (fun d ↦ ‖H₁ (u • d) + H₂ (u • d) -
          ((∑ i, b₁ i d * Hr₁ i d) + (∑ j, b₂ j d * Hr₂ j d))‖ ^ 2) =
          fun d ↦ ‖f₁ d + f₂ d‖ ^ 2 := by
        ext d; congr 1; simp only [f₁, f₂]; ring
      rw [h_eq]
      calc ∫ d, ‖f₁ d + f₂ d‖ ^ 2 ∂μ
          ≤ ∫ d, (2 * ‖f₁ d‖ ^ 2 + 2 * ‖f₂ d‖ ^ 2) ∂μ := by
            refine integral_mono hint_sum ((hint1.const_mul 2).add (hint2.const_mul 2)) fun d ↦ ?_
            have htri := norm_add_le (f₁ d) (f₂ d)
            nlinarith [htri, norm_nonneg (f₁ d + f₂ d), norm_nonneg (f₁ d),
              norm_nonneg (f₂ d), sq_nonneg (‖f₁ d‖ - ‖f₂ d‖)]
        _ = 2 * ∫ d, ‖f₁ d‖ ^ 2 ∂μ + 2 * ∫ d, ‖f₂ d‖ ^ 2 ∂μ := by
            rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ < 2 * (ε / 2) ^ 2 + 2 * (ε / 2) ^ 2 := by linarith [hi₁, hi₂]
        _ = ε ^ 2 := by ring

private lemma hasCompactApproxFun_mul (μ : Measure D) [IsProbabilityMeasure μ]
    (W Y : KAlgFactor) {H₁ H₂ : D → ℂ}
    (h₁_m : StronglyMeasurable[borelD] H₁) (h₁_bd : ∃ M, ∀ d, ‖H₁ d‖ ≤ M)
    (h₂_m : StronglyMeasurable[borelD] H₂) (h₂_bd : ∃ M, ∀ d, ‖H₂ d‖ ≤ M)
    (h₁ : HasCompactApproxFun μ W Y H₁) (h₂ : HasCompactApproxFun μ W Y H₂) :
    HasCompactApproxFun μ W Y (fun d ↦ H₁ d * H₂ d) := by
  intro ε hε
  obtain ⟨M₂, hM₂⟩ := h₂_bd
  let M₂' : ℝ := max M₂ 1
  have hM₂'_pos : 0 < M₂' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨q₁, Hr₁, B₁, hHr₁, hB₁, ha₁⟩ := h₁ (ε / (2 * M₂')) (div_pos hε (by positivity))
  choose Mr₁ hMr₁ using fun i ↦ (hHr₁ i).2
  let C₁ : ℝ := B₁ * (∑ i, max (Mr₁ i) 0) + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ B₁ * (∑ i, max (Mr₁ i) 0) :=
      mul_nonneg hB₁ (Finset.sum_nonneg fun i _ ↦ le_max_right _ _)
    linarith
  obtain ⟨q₂, Hr₂, B₂, hHr₂, hB₂, ha₂⟩ := h₂ (ε / (2 * C₁)) (div_pos hε (by positivity))
  choose Mr₂ hMr₂ using fun j ↦ (hHr₂ j).2
  let e := finProdFinEquiv (m := q₁) (n := q₂)
  let Hr : Fin (q₁ * q₂) → D → ℂ := fun p d ↦ Hr₁ (e.symm p).1 d * Hr₂ (e.symm p).2 d
  refine ⟨q₁ * q₂, Hr, B₁ * B₂, fun p ↦ ⟨(hHr₁ _).1.mul (hHr₂ _).1,
    ⟨max (Mr₁ (e.symm p).1) 0 * max (Mr₂ (e.symm p).2) 0, fun d ↦ ?_⟩⟩,
    mul_nonneg hB₁ hB₂, fun u ↦ ?_⟩
  · rw [norm_mul]
    exact mul_le_mul ((hMr₁ _ d).trans (le_max_left _ _))
      ((hMr₂ _ d).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  · obtain ⟨b₁, hb₁, hi₁⟩ := ha₁ u
    obtain ⟨b₂, hb₂, hi₂⟩ := ha₂ u
    let b : Fin (q₁ * q₂) → D → ℂ := fun p d ↦ b₁ (e.symm p).1 d * b₂ (e.symm p).2 d
    refine ⟨b, fun p ↦ ⟨(hb₁ _).1.mul (hb₂ _).1, fun d ↦ ?_⟩, ?_⟩
    · rw [norm_mul]; exact mul_le_mul ((hb₁ _).2 d) ((hb₂ _).2 d) (norm_nonneg _) hB₁
    · have hsum : ∀ d, ∑ p, b p d * Hr p d =
          (∑ i, b₁ i d * Hr₁ i d) * (∑ j, b₂ j d * Hr₂ j d) := fun d ↦ by
        rw [Fintype.sum_equiv e.symm _
          (fun p ↦ (b₁ p.1 d * Hr₁ p.1 d) * (b₂ p.2 d * Hr₂ p.2 d))
          (fun p ↦ by simp only [b, Hr]; ring)]
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
      simp_rw [hsum]
      let A₁ : D → ℂ := fun d ↦ ∑ i, b₁ i d * Hr₁ i d
      let A₂ : D → ℂ := fun d ↦ ∑ j, b₂ j d * Hr₂ j d
      let f₁ : D → ℂ := fun d ↦ H₁ (u • d) - A₁ d
      let f₂ : D → ℂ := fun d ↦ H₂ (u • d) - A₂ d
      have hA₁_m : StronglyMeasurable[borelD] A₁ :=
        Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
          ((hb₁ i).1.mono W.le).mul ((hHr₁ i).1.mono Y.le)
      have hA₂_m : StronglyMeasurable[borelD] A₂ :=
        Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          ((hb₂ j).1.mono W.le).mul ((hHr₂ j).1.mono Y.le)
      have hA₁_bd : ∀ d, ‖A₁ d‖ ≤ C₁ := fun d ↦ by
        calc ‖∑ i, b₁ i d * Hr₁ i d‖
            ≤ ∑ i, ‖b₁ i d * Hr₁ i d‖ := norm_sum_le _ _
          _ ≤ ∑ i, B₁ * max (Mr₁ i) 0 := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul]
              exact mul_le_mul ((hb₁ i).2 d) ((hMr₁ i d).trans (le_max_left _ _))
                (norm_nonneg _) hB₁
          _ = B₁ * (∑ i, max (Mr₁ i) 0) := by rw [← Finset.mul_sum]
          _ ≤ C₁ := by linarith
      obtain ⟨M₁, hM₁⟩ := h₁_bd
      have hf₁_m : StronglyMeasurable[borelD] f₁ :=
        (h₁_m.comp_measurable (continuous_const_smul u).measurable).sub hA₁_m
      have hf₂_m : StronglyMeasurable[borelD] f₂ :=
        (h₂_m.comp_measurable (continuous_const_smul u).measurable).sub hA₂_m
      have hf₁_bd : ∀ d, ‖f₁ d‖ ≤ M₁ + C₁ := fun d ↦
        (norm_sub_le _ _).trans (add_le_add (hM₁ _) (hA₁_bd d))
      have hA₂_bd : ∀ d, ‖A₂ d‖ ≤ B₂ * (∑ j, max (Mr₂ j) 0) + 1 := fun d ↦ by
        calc ‖∑ j, b₂ j d * Hr₂ j d‖
            ≤ ∑ j, ‖b₂ j d * Hr₂ j d‖ := norm_sum_le _ _
          _ ≤ ∑ j, B₂ * max (Mr₂ j) 0 := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul]
              exact mul_le_mul ((hb₂ j).2 d) ((hMr₂ j d).trans (le_max_left _ _))
                (norm_nonneg _) hB₂
          _ = B₂ * (∑ j, max (Mr₂ j) 0) := by rw [← Finset.mul_sum]
          _ ≤ _ := by linarith
      have hf₂_bd : ∀ d, ‖f₂ d‖ ≤ M₂ + (B₂ * (∑ j, max (Mr₂ j) 0) + 1) := fun d ↦
        (norm_sub_le _ _).trans (add_le_add (hM₂ _) (hA₂_bd d))
      have hint1 : Integrable (fun d ↦ ‖f₁ d‖ ^ 2) μ :=
        Integrable.of_bound (hf₁_m.norm.pow 2).aestronglyMeasurable ((M₁ + C₁) ^ 2)
          (ae_of_all _ fun d ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hf₁_bd d) 2)
      have hint2 : Integrable (fun d ↦ ‖f₂ d‖ ^ 2) μ :=
        Integrable.of_bound (hf₂_m.norm.pow 2).aestronglyMeasurable
          ((M₂ + (B₂ * (∑ j, max (Mr₂ j) 0) + 1)) ^ 2)
          (ae_of_all _ fun d ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hf₂_bd d) 2)
      have h_err_m : StronglyMeasurable[borelD] (fun d ↦ H₁ (u • d) * H₂ (u • d) - A₁ d * A₂ d) :=
        ((h₁_m.comp_measurable (continuous_const_smul u).measurable).mul
          (h₂_m.comp_measurable (continuous_const_smul u).measurable)).sub (hA₁_m.mul hA₂_m)
      have hint_err : Integrable (fun d ↦ ‖H₁ (u • d) * H₂ (u • d) - A₁ d * A₂ d‖ ^ 2) μ :=
        Integrable.of_bound (h_err_m.norm.pow 2).aestronglyMeasurable
          ((M₁ * M₂ + C₁ * (B₂ * (∑ j, max (Mr₂ j) 0) + 1)) ^ 2)
          (ae_of_all _ fun d ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
            rw [norm_mul, norm_mul]
            exact add_le_add (mul_le_mul (hM₁ _) (hM₂ _) (norm_nonneg _) (norm_nonneg (H₁ (u • d))
              |>.trans (hM₁ _)))
              (mul_le_mul (hA₁_bd d) (hA₂_bd d) (norm_nonneg _) hC₁_pos.le))
      calc ∫ d, ‖H₁ (u • d) * H₂ (u • d) - A₁ d * A₂ d‖ ^ 2 ∂μ
          ≤ ∫ d, (2 * M₂' ^ 2 * ‖f₁ d‖ ^ 2 + 2 * C₁ ^ 2 * ‖f₂ d‖ ^ 2) ∂μ := by
            refine integral_mono hint_err
              ((hint1.const_mul (2 * M₂' ^ 2)).add (hint2.const_mul (2 * C₁ ^ 2))) fun d ↦ ?_
            have hid : H₁ (u • d) * H₂ (u • d) - A₁ d * A₂ d =
                f₁ d * H₂ (u • d) + A₁ d * f₂ d := by simp only [f₁, f₂]; ring
            rw [hid]
            have h1 : ‖f₁ d * H₂ (u • d)‖ ≤ M₂' * ‖f₁ d‖ := by
              rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((hM₂ _).trans (le_max_left _ _)) (norm_nonneg _)
            have h2 : ‖A₁ d * f₂ d‖ ≤ C₁ * ‖f₂ d‖ := by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hA₁_bd d) (norm_nonneg _)
            have htri := (norm_add_le (f₁ d * H₂ (u • d)) (A₁ d * f₂ d)).trans (add_le_add h1 h2)
            have hsq : ‖f₁ d * H₂ (u • d) + A₁ d * f₂ d‖ ^ 2 ≤
                (M₂' * ‖f₁ d‖ + C₁ * ‖f₂ d‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (M₂' * ‖f₁ d‖ - C₁ * ‖f₂ d‖)]
        _ = 2 * M₂' ^ 2 * ∫ d, ‖f₁ d‖ ^ 2 ∂μ + 2 * C₁ ^ 2 * ∫ d, ‖f₂ d‖ ^ 2 ∂μ := by
            rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
              integral_const_mul, integral_const_mul]
        _ < 2 * M₂' ^ 2 * (ε / (2 * M₂')) ^ 2 + 2 * C₁ ^ 2 * (ε / (2 * C₁)) ^ 2 := by
            gcongr
        _ = ε ^ 2 := by field_simp; ring

private lemma hasCompactApproxFun_of_l2_limit (μ : Measure D) [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (W Y : KAlgFactor) {H : D → ℂ}
    (hH_m : StronglyMeasurable[borelD] H) (hH_bd : ∃ M, ∀ d, ‖H d‖ ≤ M)
    (h_approx : ∀ δ : ℝ, 0 < δ → ∃ H' : D → ℂ,
      StronglyMeasurable[borelD] H' ∧ (∃ M, ∀ d, ‖H' d‖ ≤ M) ∧
      HasCompactApproxFun μ W Y H' ∧ (∫ d, ‖H d - H' d‖ ^ 2 ∂μ) < δ ^ 2) :
    HasCompactApproxFun μ W Y H := by
  intro ε hε
  obtain ⟨H', hH'_m, ⟨M', hM'⟩, hH'_ca, h_l2⟩ := h_approx (ε / 2) (half_pos hε)
  obtain ⟨q, Hr, B, hHr, hB0, ha⟩ := hH'_ca (ε / 2) (half_pos hε)
  refine ⟨q, Hr, B, hHr, hB0, fun u ↦ ?_⟩
  obtain ⟨b, hb, hint⟩ := ha u
  refine ⟨b, hb, ?_⟩
  obtain ⟨M, hM⟩ := hH_bd
  let f₁ : D → ℂ := fun d ↦ H (u • d) - H' (u • d)
  let f₂ : D → ℂ := fun d ↦ H' (u • d) - ∑ r, b r d * Hr r d
  have hf₁_m : StronglyMeasurable[borelD] f₁ :=
    (hH_m.comp_measurable (continuous_const_smul u).measurable).sub
      (hH'_m.comp_measurable (continuous_const_smul u).measurable)
  have hf₂_m : StronglyMeasurable[borelD] f₂ := by
    refine (hH'_m.comp_measurable (continuous_const_smul u).measurable).sub ?_
    exact Finset.stronglyMeasurable_fun_sum _ fun r _ ↦
      ((hb r).1.mono W.le).mul ((hHr r).1.mono Y.le)
  choose Mr hMr using fun r ↦ (hHr r).2
  have hf₁_bd : ∀ d, ‖f₁ d‖ ≤ M + M' := fun d ↦
    (norm_sub_le _ _).trans (add_le_add (hM _) (hM' _))
  have hf₂_bd : ∀ d, ‖f₂ d‖ ≤ M' + ∑ r, B * max (Mr r) 0 := fun d ↦ by
    calc ‖H' (u • d) - ∑ r, b r d * Hr r d‖
        ≤ ‖H' (u • d)‖ + ‖∑ r, b r d * Hr r d‖ := norm_sub_le _ _
      _ ≤ M' + ∑ r, ‖b r d * Hr r d‖ := add_le_add (hM' _) (norm_sum_le _ _)
      _ ≤ M' + ∑ r, B * max (Mr r) 0 := by
          gcongr with r _
          rw [norm_mul]
          exact mul_le_mul ((hb r).2 d) ((hMr r d).trans (le_max_left _ _))
            (norm_nonneg _) hB0
  have hint1 : Integrable (fun d ↦ ‖f₁ d‖ ^ 2) μ :=
    Integrable.of_bound (hf₁_m.norm.pow 2).aestronglyMeasurable ((M + M') ^ 2)
      (ae_of_all _ fun d ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf₁_bd d) 2)
  have hint2 : Integrable (fun d ↦ ‖f₂ d‖ ^ 2) μ :=
    Integrable.of_bound (hf₂_m.norm.pow 2).aestronglyMeasurable
      ((M' + ∑ r, B * max (Mr r) 0) ^ 2)
      (ae_of_all _ fun d ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf₂_bd d) 2)
  have hint_sum : Integrable (fun d ↦ ‖f₁ d + f₂ d‖ ^ 2) μ :=
    Integrable.of_bound ((hf₁_m.add hf₂_m).norm.pow 2).aestronglyMeasurable
      (2 * (M + M') ^ 2 + 2 * (M' + ∑ r, B * max (Mr r) 0) ^ 2)
      (ae_of_all _ fun d ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri := norm_add_le (f₁ d) (f₂ d)
        have hsq : ‖f₁ d + f₂ d‖ ^ 2 ≤ 2 * ‖f₁ d‖ ^ 2 + 2 * ‖f₂ d‖ ^ 2 := by
          nlinarith [htri, norm_nonneg (f₁ d + f₂ d), norm_nonneg (f₁ d),
            norm_nonneg (f₂ d), sq_nonneg (‖f₁ d‖ - ‖f₂ d‖)]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hf₁_bd d) 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hf₂_bd d) 2
        linarith)
  have h_eq : (fun d ↦ ‖H (u • d) - ∑ r, b r d * Hr r d‖ ^ 2) =
      fun d ↦ ‖f₁ d + f₂ d‖ ^ 2 := by
    ext d; congr 1; simp only [f₁, f₂]; ring
  have hint1_eq : ∫ d, ‖f₁ d‖ ^ 2 ∂μ = ∫ d, ‖H d - H' d‖ ^ 2 ∂μ :=
    (hmp u).integral_comp (Homeomorph.measurableEmbedding (Homeomorph.smul u))
      (fun d ↦ ‖H d - H' d‖ ^ 2)
  rw [h_eq]
  calc ∫ d, ‖f₁ d + f₂ d‖ ^ 2 ∂μ
      ≤ ∫ d, (2 * ‖f₁ d‖ ^ 2 + 2 * ‖f₂ d‖ ^ 2) ∂μ := by
        refine integral_mono hint_sum ((hint1.const_mul 2).add (hint2.const_mul 2)) fun d ↦ ?_
        have htri := norm_add_le (f₁ d) (f₂ d)
        nlinarith [htri, norm_nonneg (f₁ d + f₂ d), norm_nonneg (f₁ d),
          norm_nonneg (f₂ d), sq_nonneg (‖f₁ d‖ - ‖f₂ d‖)]
    _ = 2 * ∫ d, ‖f₁ d‖ ^ 2 ∂μ + 2 * ∫ d, ‖f₂ d‖ ^ 2 ∂μ := by
        rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ < 2 * (ε / 2) ^ 2 + 2 * (ε / 2) ^ 2 := by linarith [hint1_eq, h_l2, hint]
    _ = ε ^ 2 := by ring

private lemma hasCompactApprox_of_generators {ι : Type*} (μ : Measure D) [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (W Y : KAlgFactor) (hle : W.m ≤ Y.m) (G : ι → D → ℂ)
    (hG_m : ∀ i, StronglyMeasurable[Y.m] (G i))
    (hG_bd : ∀ i, ∃ M, ∀ d, ‖G i d‖ ≤ M)
    (hG_ca : ∀ i, HasCompactApproxFun μ W Y (G i))
    (hY_le : Y.m ≤ W.m ⊔ ⨆ i, MeasurableSpace.comap (G i) inferInstance) :
    HasCompactApprox μ W Y := by
  let 𝒮 : MeasurableSpace D :=
    { MeasurableSet' := fun s ↦ MeasurableSet[Y.m] s ∧
        HasCompactApproxFun μ W Y (s.indicator (fun _ ↦ (1 : ℂ)))
      measurableSet_empty := ⟨@MeasurableSet.empty D Y.m, by
        simpa using hasCompactApproxFun_const μ W Y 0⟩
      measurableSet_compl := fun s ⟨hs_m, hs_ca⟩ ↦ by
        refine ⟨hs_m.compl, ?_⟩
        have h_eq : sᶜ.indicator (fun _ ↦ (1 : ℂ)) =
            fun d ↦ (1 : ℂ) + (-1 : ℂ) * s.indicator (fun _ ↦ (1 : ℂ)) d := by
          ext d; by_cases hd : d ∈ s <;> simp [hd]
        rw [h_eq]
        exact hasCompactApproxFun_add μ W Y stronglyMeasurable_const ⟨1, fun _ ↦ by simp⟩
          ((stronglyMeasurable_const.indicator hs_m).mono Y.le |>.const_mul _)
          ⟨1, fun d ↦ by by_cases hd : d ∈ s <;> simp [hd]⟩
          (hasCompactApproxFun_const μ W Y 1)
          (hasCompactApproxFun_smul μ W Y (-1) hs_ca)
      measurableSet_iUnion := fun s hs ↦ by
        refine ⟨MeasurableSet.iUnion fun n ↦ (hs n).1, ?_⟩
        have h_union : ∀ s₁ s₂ : Set D,
            MeasurableSet[Y.m] s₁ → HasCompactApproxFun μ W Y (s₁.indicator 1) →
            MeasurableSet[Y.m] s₂ → HasCompactApproxFun μ W Y (s₂.indicator 1) →
            HasCompactApproxFun μ W Y ((s₁ ∪ s₂).indicator 1) := by
          intro s₁ s₂ hm₁ hca₁ hm₂ hca₂
          have h_eq : (s₁ ∪ s₂).indicator (1 : D → ℂ) =
              fun d ↦ (s₁.indicator 1 d + s₂.indicator 1 d) +
                (-1 : ℂ) * (s₁.indicator 1 d * s₂.indicator 1 d) := by
            ext d
            by_cases h1 : d ∈ s₁ <;> by_cases h2 : d ∈ s₂ <;> simp [h1, h2]
          rw [h_eq]
          have hm1' : StronglyMeasurable[borelD] (s₁.indicator (fun _ ↦ (1 : ℂ))) :=
            (stronglyMeasurable_const.indicator hm₁).mono Y.le
          have hm2' : StronglyMeasurable[borelD] (s₂.indicator (fun _ ↦ (1 : ℂ))) :=
            (stronglyMeasurable_const.indicator hm₂).mono Y.le
          have hbd1 : ∃ M, ∀ d, ‖s₁.indicator (fun _ ↦ (1 : ℂ)) d‖ ≤ M :=
            ⟨1, fun d ↦ by by_cases hd : d ∈ s₁ <;> simp [hd]⟩
          have hbd2 : ∃ M, ∀ d, ‖s₂.indicator (fun _ ↦ (1 : ℂ)) d‖ ≤ M :=
            ⟨1, fun d ↦ by by_cases hd : d ∈ s₂ <;> simp [hd]⟩
          exact hasCompactApproxFun_add μ W Y (hm1'.add hm2') ⟨2, fun d ↦ by
              by_cases h1 : d ∈ s₁ <;> by_cases h2 : d ∈ s₂ <;> simp [h1, h2] <;> norm_num⟩
            ((hm1'.mul hm2').const_mul _) ⟨1, fun d ↦ by
              by_cases h1 : d ∈ s₁ <;> by_cases h2 : d ∈ s₂ <;> simp [h1, h2]⟩
            (hasCompactApproxFun_add μ W Y hm1' hbd1 hm2' hbd2 hca₁ hca₂)
            (hasCompactApproxFun_smul μ W Y (-1)
              (hasCompactApproxFun_mul μ W Y hm1' hbd1 hm2' hbd2 hca₁ hca₂))
        let t : ℕ → Set D := fun n ↦ ⋃ k ∈ Finset.range n, s k
        have ht : ∀ n, MeasurableSet[Y.m] (t n) ∧ HasCompactApproxFun μ W Y ((t n).indicator 1) :=
          by
          intro n
          induction n with
          | zero =>
            simp only [t, Finset.range_zero, Finset.notMem_empty, Set.iUnion_of_empty,
              Set.iUnion_empty]
            exact ⟨@MeasurableSet.empty D Y.m, by simpa using hasCompactApproxFun_const μ W Y 0⟩
          | succ n ih =>
            have ht_eq : t (n + 1) = t n ∪ s n := by
              ext d
              simp only [t, Finset.mem_range, Set.mem_iUnion, Set.mem_union]
              exact ⟨fun ⟨k, hk, hdk⟩ ↦ by
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
                · exact Or.inl ⟨k, hlt, hdk⟩
                · exact Or.inr hdk,
                fun h ↦ by
                  rcases h with ⟨k, hk, hdk⟩ | hdn
                  · exact ⟨k, Nat.lt_succ_of_lt hk, hdk⟩
                  · exact ⟨n, Nat.lt_succ_self n, hdn⟩⟩
            rw [ht_eq]
            exact ⟨ih.1.union (hs n).1, h_union _ _ ih.1 ih.2 (hs n).1 (hs n).2⟩
        refine hasCompactApproxFun_of_l2_limit μ hmp W Y
          ((stronglyMeasurable_const.indicator (MeasurableSet.iUnion fun n ↦ (hs n).1)).mono Y.le)
          ⟨1, fun d ↦ by by_cases hd : d ∈ ⋃ n, s n <;> simp [hd]⟩ fun δ hδ ↦ ?_
        have h_tend : Tendsto (fun n ↦ ∫ d, ‖(⋃ k, s k).indicator (fun _ ↦ (1 : ℂ)) d -
            (t n).indicator (fun _ ↦ (1 : ℂ)) d‖ ^ 2 ∂μ) atTop (𝓝 0) := by
          have h0 : (0 : ℝ) = ∫ _ : D, (0 : ℝ) ∂μ := by simp
          rw [h0]
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
            (fun n ↦ (((stronglyMeasurable_const.indicator
              (MeasurableSet.iUnion fun k ↦ (hs k).1)).mono Y.le).sub
              ((stronglyMeasurable_const.indicator (ht n).1).mono
                Y.le)).norm.pow 2 |>.aestronglyMeasurable)
            (integrable_const 4)
            (fun n ↦ ae_of_all _ fun d ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have hle2 : ‖(⋃ k, s k).indicator (fun _ ↦ (1 : ℂ)) d -
                  (t n).indicator (fun _ ↦ (1 : ℂ)) d‖ ≤ 2 := by
                refine (norm_sub_le _ _).trans ?_
                have h1 : ‖(⋃ k, s k).indicator (fun _ ↦ (1 : ℂ)) d‖ ≤ 1 := by
                  by_cases hd : d ∈ ⋃ k, s k <;> simp [hd]
                have h2 : ‖(t n).indicator (fun _ ↦ (1 : ℂ)) d‖ ≤ 1 := by
                  by_cases hd : d ∈ t n <;> simp [hd]
                linarith
              nlinarith [norm_nonneg ((⋃ k, s k).indicator (fun _ ↦ (1 : ℂ)) d -
                (t n).indicator (fun _ ↦ (1 : ℂ)) d)])
            (ae_of_all _ fun d ↦ ?_)
          by_cases hd : d ∈ ⋃ k, s k
          · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hd
            refine tendsto_const_nhds.congr' ?_
            rw [EventuallyEq, eventually_atTop]
            refine ⟨k + 1, fun n hn ↦ ?_⟩
            have hdt : d ∈ t n := Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), hk⟩
            simp [hd, hdt]
          · refine tendsto_const_nhds.congr' ?_
            rw [EventuallyEq, eventually_atTop]
            refine ⟨0, fun n _ ↦ ?_⟩
            have hdt : d ∉ t n := fun h ↦ hd (by
              obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp h; exact Set.mem_iUnion.mpr ⟨k, hk⟩)
            simp [hd, hdt]
        rw [Metric.tendsto_atTop] at h_tend
        obtain ⟨N, hN⟩ := h_tend (δ ^ 2) (sq_pos_of_pos hδ)
        refine ⟨(t N).indicator 1, (stronglyMeasurable_const.indicator (ht N).1).mono Y.le,
          ⟨1, fun d ↦ by by_cases hd : d ∈ t N <;> simp [hd]⟩, (ht N).2, ?_⟩
        have hlt := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt }
  have hY_sub : Y.m ≤ 𝒮 := by
    refine hY_le.trans (sup_le ?_ (iSup_le fun i ↦ ?_))
    · intro s hs
      refine ⟨hle _ hs, hasCompactApproxFun_of_W μ W Y hle (stronglyMeasurable_const.indicator hs)
        ⟨1, fun d ↦ by by_cases hd : d ∈ s <;> simp [hd]⟩⟩
    · intro s hs
      rw [MeasurableSpace.measurableSet_comap] at hs
      obtain ⟨B, hB, rfl⟩ := hs
      have hGi_m : @Measurable D ℂ 𝒮 inferInstance (G i) := by
        change @Measurable D ℂ 𝒮 (MeasurableSpace.generateFrom { s : Set ℂ | IsOpen s }) (G i)
        refine @measurable_generateFrom D ℂ 𝒮 _ _ fun U hU ↦ ?_
        have h_ball : ∀ c : ℂ, ∀ r : ℝ, 0 < r →
            MeasurableSet[𝒮] (G i ⁻¹' Metric.ball c r) := by
          intro c r hr
          refine ⟨(hG_m i).measurable (Metric.isOpen_ball.measurableSet), ?_⟩
          let φ : ℕ → C(ℂ, ℂ) := fun n ↦
            ⟨fun z ↦ ((min (1 : ℝ) ((n : ℝ) * max 0 (r - dist z c)) : ℝ) : ℂ),
              Complex.continuous_ofReal.comp (continuous_const.min (continuous_const.mul
                (continuous_const.max (continuous_const.sub (continuous_id.dist
                  continuous_const)))))⟩
          obtain ⟨M, hM⟩ := hG_bd i
          let M0 : ℝ := max M 0
          let K : Set ℂ := Metric.closedBall 0 M0
          have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 M0)
          let idK : C(K, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
          let A_alg : StarSubalgebra ℂ C(K, ℂ) := StarAlgebra.adjoin ℂ ({idK} : Set C(K, ℂ))
          have h_dense : A_alg.topologicalClosure = ⊤ := by
            refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
              A_alg fun x y hxy ↦ ?_
            refine ⟨idK, ⟨idK, StarAlgebra.self_mem_adjoin_singleton ℂ idK, rfl⟩, ?_⟩
            exact Subtype.coe_ne_coe.mpr hxy
          have h_poly_ca : ∀ P ∈ A_alg, HasCompactApproxFun μ W Y (fun d ↦
              P ⟨G i d, mem_closedBall_zero_iff.mpr ((hM d).trans (le_max_left _ _))⟩) := by
            intro P hP
            induction hP using StarAlgebra.adjoin_induction with
            | mem x hx =>
              rw [Set.mem_singleton_iff.mp hx]
              exact hG_ca i
            | algebraMap a =>
              simpa [Algebra.algebraMap_eq_smul_one] using hasCompactApproxFun_const μ W Y a
            | add x y _ _ ihx ihy =>
              have hg_m : @Measurable D K borelD inferInstance (fun d ↦ ⟨G i d,
                  mem_closedBall_zero_iff.mpr ((hM d).trans (le_max_left _ _))⟩) :=
                ((hG_m i).mono Y.le).measurable.subtype_mk
              exact hasCompactApproxFun_add μ W Y
                (x.continuous.measurable.comp hg_m).stronglyMeasurable
                ⟨‖x‖, fun d ↦ ContinuousMap.norm_coe_le_norm x _⟩
                (y.continuous.measurable.comp hg_m).stronglyMeasurable
                ⟨‖y‖, fun d ↦ ContinuousMap.norm_coe_le_norm y _⟩ ihx ihy
            | mul x y _ _ ihx ihy =>
              have hg_m : @Measurable D K borelD inferInstance (fun d ↦ ⟨G i d,
                  mem_closedBall_zero_iff.mpr ((hM d).trans (le_max_left _ _))⟩) :=
                ((hG_m i).mono Y.le).measurable.subtype_mk
              exact hasCompactApproxFun_mul μ W Y
                (x.continuous.measurable.comp hg_m).stronglyMeasurable
                ⟨‖x‖, fun d ↦ ContinuousMap.norm_coe_le_norm x _⟩
                (y.continuous.measurable.comp hg_m).stronglyMeasurable
                ⟨‖y‖, fun d ↦ ContinuousMap.norm_coe_le_norm y _⟩ ihx ihy
            | star x _ ihx =>
              exact hasCompactApproxFun_star μ W Y ihx
          refine hasCompactApproxFun_of_l2_limit μ hmp W Y
            ((stronglyMeasurable_const.indicator
              ((hG_m i).measurable Metric.isOpen_ball.measurableSet)).mono Y.le)
            ⟨1, fun d ↦ by by_cases hd : G i d ∈ Metric.ball c r <;> simp [hd]⟩ fun δ hδ ↦ ?_
          have h_tend : Tendsto (fun n ↦ ∫ d, ‖(G i ⁻¹' Metric.ball c r).indicator
              (fun _ ↦ (1 : ℂ)) d - φ n (G i d)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
            have h0 : (0 : ℝ) = ∫ _ : D, (0 : ℝ) ∂μ := by simp
            rw [h0]
            refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
              (fun n ↦ (((stronglyMeasurable_const.indicator
                ((hG_m i).measurable Metric.isOpen_ball.measurableSet)).mono Y.le).sub
                ((φ n).continuous.measurable.comp ((hG_m i).mono Y.le).measurable
                  |>.stronglyMeasurable)).norm.pow 2 |>.aestronglyMeasurable)
              (integrable_const 4)
              (fun n ↦ ae_of_all _ fun d ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                have h1 : ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d‖ ≤ 1 := by
                  by_cases hd : G i d ∈ Metric.ball c r <;> simp [hd]
                have h2 : ‖φ n (G i d)‖ ≤ 1 := by
                  dsimp only [φ, ContinuousMap.coe_mk]
                  rw [Complex.norm_real, Real.norm_of_nonneg]
                  · exact min_le_left _ _
                  · exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
                have hle2 : ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
                    φ n (G i d)‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
                nlinarith [norm_nonneg ((G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
                  φ n (G i d))])
              (ae_of_all _ fun d ↦ ?_)
            by_cases hd : G i d ∈ Metric.ball c r
            · have hpos : 0 < r - dist (G i d) c := sub_pos.mpr (Metric.mem_ball.mp hd)
              obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
              refine tendsto_const_nhds.congr' ?_
              rw [EventuallyEq, eventually_atTop]
              refine ⟨N + 1, fun n hn ↦ ?_⟩
              have h1 : 1 ≤ (n : ℝ) * max 0 (r - dist (G i d) c) := by
                rw [max_eq_right hpos.le]
                have hn1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
                have hinv : (r - dist (G i d) c)⁻¹ ≤ n := by
                  rw [← one_div]
                  exact ((one_div_lt (by positivity) hpos).mp hN).le.trans hn1
                calc (1 : ℝ) = (r - dist (G i d) c)⁻¹ * (r - dist (G i d) c) :=
                      (inv_mul_cancel₀ hpos.ne').symm
                  _ ≤ (n : ℝ) * (r - dist (G i d) c) := mul_le_mul_of_nonneg_right hinv hpos.le
              simp [φ, hd, min_eq_left h1]
            · have hle0 : r - dist (G i d) c ≤ 0 :=
                sub_nonpos.mpr (not_lt.mp (Metric.mem_ball.not.mp hd))
              refine tendsto_const_nhds.congr' ?_
              rw [EventuallyEq, eventually_atTop]
              refine ⟨0, fun n _ ↦ ?_⟩
              simp [φ, hd, max_eq_left hle0]
          rw [Metric.tendsto_atTop] at h_tend
          obtain ⟨N, hN⟩ := h_tend ((δ / 2) ^ 2) (sq_pos_of_pos (half_pos hδ))
          have h_mem_clos : (φ N).restrict K ∈ (A_alg.topologicalClosure : Set C(K, ℂ)) := by
            rw [h_dense]; trivial
          change (φ N).restrict K ∈ closure (A_alg : Set C(K, ℂ)) at h_mem_clos
          rw [Metric.mem_closure_iff] at h_mem_clos
          obtain ⟨P, hP_mem, hP_dist⟩ := h_mem_clos (δ / 2) (half_pos hδ)
          have hg_m : @Measurable D K borelD inferInstance (fun d ↦ ⟨G i d,
              mem_closedBall_zero_iff.mpr ((hM d).trans (le_max_left _ _))⟩) :=
            ((hG_m i).mono Y.le).measurable.subtype_mk
          let P_fun : D → ℂ := fun d ↦
            P ⟨G i d, mem_closedBall_zero_iff.mpr ((hM d).trans (le_max_left _ _))⟩
          refine ⟨P_fun, (P.continuous.measurable.comp hg_m).stronglyMeasurable,
            ⟨‖P‖, fun d ↦ ContinuousMap.norm_coe_le_norm P _⟩, h_poly_ca P hP_mem, ?_⟩
          have h1 : ∫ d, ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
              φ N (G i d)‖ ^ 2 ∂μ < (δ / 2) ^ 2 := by
            have hlt := hN N le_rfl
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
          have h2_pt : ∀ d, ‖φ N (G i d) - P_fun d‖ ≤ δ / 2 := fun d ↦ by
            have hd' := ContinuousMap.dist_apply_le_dist
              (f := (φ N).restrict K) (g := P)
              ⟨G i d, mem_closedBall_zero_iff.mpr ((hM d).trans (le_max_left _ _))⟩
            have h_le : ‖φ N (G i d) - P_fun d‖ ≤ dist ((φ N).restrict K) P := by
              simpa [dist_eq_norm, P_fun] using hd'
            exact h_le.trans hP_dist.le
          have hint_tot : Integrable (fun d ↦ ‖(G i ⁻¹' Metric.ball c r).indicator
              (fun _ ↦ (1 : ℂ)) d - P_fun d‖ ^ 2) μ := by
            refine Integrable.of_bound ((((stronglyMeasurable_const.indicator
              ((hG_m i).measurable Metric.isOpen_ball.measurableSet)).mono Y.le).sub
              (P.continuous.measurable.comp
                hg_m).stronglyMeasurable).norm.pow 2).aestronglyMeasurable
              ((1 + ‖P‖) ^ 2) (ae_of_all _ fun d ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hle1 : ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d‖ ≤ 1 := by
              by_cases hd : G i d ∈ Metric.ball c r <;> simp [hd]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sub_le _ _).trans (add_le_add hle1 (ContinuousMap.norm_coe_le_norm P _))) 2
          have hint1 : Integrable (fun d ↦ ‖(G i ⁻¹' Metric.ball c r).indicator
              (fun _ ↦ (1 : ℂ)) d - φ N (G i d)‖ ^ 2) μ :=
            Integrable.of_bound ((((stronglyMeasurable_const.indicator
              ((hG_m i).measurable Metric.isOpen_ball.measurableSet)).mono Y.le).sub
              ((φ N).continuous.measurable.comp ((hG_m i).mono Y.le).measurable
                |>.stronglyMeasurable)).norm.pow 2).aestronglyMeasurable 4
              (ae_of_all _ fun d ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                have h1' : ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d‖ ≤ 1 := by
                  by_cases hd : G i d ∈ Metric.ball c r <;> simp [hd]
                have h2' : ‖φ N (G i d)‖ ≤ 1 := by
                  dsimp only [φ, ContinuousMap.coe_mk]
                  rw [Complex.norm_real, Real.norm_of_nonneg]
                  · exact min_le_left _ _
                  · exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
                have hle2 : ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
                    φ N (G i d)‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
                nlinarith [norm_nonneg ((G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
                  φ N (G i d))])
          calc ∫ d, ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
                  P_fun d‖ ^ 2 ∂μ
              ≤ ∫ d, (2 * ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
                  φ N (G i d)‖ ^ 2 + 2 * (δ / 2) ^ 2) ∂μ := by
                refine integral_mono hint_tot ((hint1.const_mul 2).add (integrable_const _))
                  fun d ↦ ?_
                have htri : ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
                    P_fun d‖ ≤ ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
                    φ N (G i d)‖ + ‖φ N (G i d) - P_fun d‖ :=
                      norm_sub_le_norm_sub_add_norm_sub _ _ _
                have htri2 := htri.trans (add_le_add_right (h2_pt d) _)
                have hsq := pow_le_pow_left₀ (norm_nonneg _) htri2 2
                nlinarith [sq_nonneg (‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
                  φ N (G i d)‖ - δ / 2)]
            _ = 2 * ∫ d, ‖(G i ⁻¹' Metric.ball c r).indicator (fun _ ↦ (1 : ℂ)) d -
                  φ N (G i d)‖ ^ 2 ∂μ + 2 * (δ / 2) ^ 2 := by
                rw [integral_add (hint1.const_mul 2) (integrable_const _),
                  integral_const_mul, integral_const]; simp
            _ < 2 * (δ / 2) ^ 2 + 2 * (δ / 2) ^ 2 := by linarith
            _ = δ ^ 2 := by ring
        -- Every open set U in ℂ is a countable union of rational open balls
        let balls := { p : ℚ × ℚ × ℚ // 0 < (p.2.2 : ℝ) ∧
          Metric.ball ((p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I) p.2.2 ⊆ U }
        have hU_eq : U = ⋃ p : balls,
            Metric.ball ((p.1.1 : ℂ) + (p.1.2.1 : ℂ) * Complex.I) p.1.2.2 := by
          ext z
          simp only [Set.mem_iUnion, Subtype.exists, balls]
          constructor
          · intro hz
            have hU' : IsOpen U := hU
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU' z hz
            obtain ⟨q1, hq1⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re by linarith)
            obtain ⟨q2, hq2⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im by linarith)
            obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (ε / 4 : ℝ) < ε / 2 by linarith)
            let c : ℂ := (q1 : ℂ) + (q2 : ℂ) * Complex.I
            have hzc : dist z c < r := by
              rw [Complex.dist_eq]
              have hre : |z.re - q1| < ε / 8 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
              have him : |z.im - q2| < ε / 8 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
              have hle : ‖z - c‖ ≤ |z.re - q1| + |z.im - q2| := by
                have h1 := Complex.norm_le_abs_re_add_abs_im (z - c)
                simpa [c, Complex.sub_re, Complex.sub_im] using h1
              linarith
            have hsub : Metric.ball c r ⊆ U := fun w hw ↦ hball (by
              rw [Metric.mem_ball] at hw ⊢
              calc dist w z ≤ dist w c + dist c z := dist_triangle w c z
                _ < r + r := add_lt_add hw (by rwa [dist_comm])
                _ < ε := by linarith)
            exact ⟨⟨q1, q2, r⟩, ⟨by linarith, hsub⟩, hzc⟩
          · rintro ⟨_, ⟨_, hsub⟩, hz⟩
            exact hsub hz
        rw [hU_eq, Set.preimage_iUnion]
        exact @MeasurableSet.iUnion _ _ 𝒮 _ _ fun p ↦ h_ball _ _ p.2.1
      exact hGi_m hB
  intro H hH_m hH_bd
  obtain ⟨M, hM⟩ := hH_bd
  have hM0 : 0 ≤ M := (norm_nonneg (H default)).trans (hM default)
  refine hasCompactApproxFun_of_l2_limit μ hmp W Y (hH_m.mono Y.le) ⟨M, hM⟩ fun δ hδ ↦ ?_
  let f_seq := hH_m.approxBounded M
  have h_tend : Tendsto (fun n ↦ ∫ d, ‖H d - f_seq n d‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : D, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ 2)
      (fun n ↦ (((hH_m.sub (MeasureTheory.SimpleFunc.stronglyMeasurable _)).mono Y.le).norm.pow
        2).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun d ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hbd1 : ‖f_seq n d‖ ≤ M :=
          MeasureTheory.StronglyMeasurable.norm_approxBounded_le hH_m hM0 n d
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hM d])) 2)
      (ae_of_all _ fun d ↦ ?_)
    have ht := MeasureTheory.StronglyMeasurable.tendsto_approxBounded_of_norm_le hH_m (hM d)
    simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using ((tendsto_const_nhds (x := H d)).sub ht).norm.pow 2
  rw [Metric.tendsto_atTop] at h_tend
  obtain ⟨N, hN⟩ := h_tend (δ ^ 2) (sq_pos_of_pos hδ)
  have h_sf : ∀ (sf : @MeasureTheory.SimpleFunc D Y.m ℂ),
      HasCompactApproxFun μ W Y sf := fun sf ↦ by
    refine @MeasureTheory.SimpleFunc.induction D ℂ Y.m _
      (fun sf ↦ HasCompactApproxFun μ W Y sf) ?_ ?_ sf
    · intro c s hs
      have h_eq : (⇑(@MeasureTheory.SimpleFunc.piecewise D ℂ Y.m s hs
          (@MeasureTheory.SimpleFunc.const D ℂ Y.m c)
          (@MeasureTheory.SimpleFunc.const D ℂ Y.m 0)) : D → ℂ) =
          fun d ↦ c * s.indicator (fun _ ↦ (1 : ℂ)) d := by
        ext d; by_cases hd : d ∈ s <;> simp [hd]
      rw [h_eq]
      exact hasCompactApproxFun_smul μ W Y c (hY_sub s hs).2
    · intro f g _ ihf ihg
      have hm_f : StronglyMeasurable[borelD] (f : D → ℂ) :=
        (@MeasureTheory.SimpleFunc.stronglyMeasurable D ℂ Y.m _ f).mono Y.le
      have hm_g : StronglyMeasurable[borelD] (g : D → ℂ) :=
        (@MeasureTheory.SimpleFunc.stronglyMeasurable D ℂ Y.m _ g).mono Y.le
      obtain ⟨Mf, hMf⟩ := @MeasureTheory.SimpleFunc.exists_forall_norm_le D ℂ Y.m _ f
      obtain ⟨Mg, hMg⟩ := @MeasureTheory.SimpleFunc.exists_forall_norm_le D ℂ Y.m _ g
      exact hasCompactApproxFun_add μ W Y hm_f ⟨Mf, hMf⟩ hm_g ⟨Mg, hMg⟩ ihf ihg
  obtain ⟨Mf, hMf⟩ := @MeasureTheory.SimpleFunc.exists_forall_norm_le D ℂ Y.m _ (f_seq N)
  refine ⟨f_seq N,
    (@MeasureTheory.SimpleFunc.stronglyMeasurable D ℂ Y.m _ (f_seq N)).mono Y.le,
    ⟨Mf, hMf⟩, h_sf (f_seq N), ?_⟩
  have hlt := hN N le_rfl
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt

end CompactApproxClosure

section SpectralLift

private noncomputable def radialClamp (M : ℝ) (w : ℂ) : ℂ :=
  if ‖w‖ ≤ M then w else ((M / ‖w‖ : ℝ) : ℂ) * w

private lemma measurable_radialClamp (M : ℝ) : Measurable (radialClamp M) := by
  unfold radialClamp
  refine Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id ?_
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_const.div measurable_norm)).mul measurable_id

private lemma norm_radialClamp_le {M : ℝ} (hM : 0 ≤ M) (w : ℂ) : ‖radialClamp M w‖ ≤ M := by
  unfold radialClamp
  split_ifs with h
  · exact h
  · have hw : 0 < ‖w‖ := hM.trans_lt (lt_of_not_ge h)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM hw.le),
      div_mul_cancel₀ _ hw.ne']

private lemma norm_radialClamp_sub_le {M : ℝ} (hM : 0 ≤ M) {w v : ℂ} (hv : ‖v‖ ≤ M) :
    ‖radialClamp M w - v‖ ≤ ‖w - v‖ := by
  unfold radialClamp
  split_ifs with h
  · exact le_rfl
  · have hw : 0 < ‖w‖ := hM.trans_lt (lt_of_not_ge h)
    let t : ℝ := M / ‖w‖
    have ht0 : 0 ≤ t := div_nonneg hM hw.le
    have ht1 : t < 1 := (div_lt_one hw).mpr (lt_of_not_ge h)
    have hsq : ‖(t : ℂ) * w - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by
      have h1 : ‖w - v‖ ^ 2 = ‖w‖ ^ 2 + ‖v‖ ^ 2 - 2 * (star w * v).re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      have h2 : ‖(t : ℂ) * w - v‖ ^ 2 =
          t ^ 2 * ‖w‖ ^ 2 + ‖v‖ ^ 2 - 2 * t * (star w * v).re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
      have hre : (star w * v).re ≤ t * ‖w‖ ^ 2 := by
        calc (star w * v).re
            ≤ ‖star w * v‖ := Complex.re_le_norm _
          _ = ‖w‖ * ‖v‖ := by rw [norm_mul, norm_star]
          _ ≤ ‖w‖ * M := mul_le_mul_of_nonneg_left hv hw.le
          _ = t * ‖w‖ ^ 2 := by dsimp only [t]; field_simp
      rw [h1, h2]
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      nlinarith [mul_le_mul_of_nonneg_left hre h1t.le, sq_nonneg ((1 - t) * ‖w‖)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma orthonormal_fin_repr_sum {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 E)
    (c : Fin n → 𝕜) (i : Fin n) :
    e.repr (∑ j : Fin n, c j • e j) i = c i := by
  rw [OrthonormalBasis.repr_apply_apply, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [inner_smul_right]
    have h := orthonormal_iff_ite.mp e.orthonormal i i
    simp only [↓reduceIte] at h
    rw [h, mul_one]
  · intro j _ hj
    rw [inner_smul_right]
    have h := orthonormal_iff_ite.mp e.orthonormal i j
    simp only [hj.symm, ↓reduceIte] at h
    rw [h, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma orthonormal_inv_weighted_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ H)
    (μ_eig : Fin n → ℝ) {b : ℝ} (hb : 0 < b) (hμ_ge : ∀ i, b ≤ μ_eig i) (v : H) :
    ‖∑ i : Fin n, ((μ_eig i)⁻¹ : ℂ) • (e.repr v i • e i)‖ ≤ b⁻¹ * ‖v‖ := by
  let w : H := ∑ i : Fin n, ((μ_eig i)⁻¹ : ℂ) • (e.repr v i • e i)
  have hw_sq : ‖w‖ ^ 2 = ∑ i : Fin n, ‖((μ_eig i)⁻¹ : ℂ) * e.repr v i‖ ^ 2 := by
    rw [← e.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_eq_sum : w = ∑ j : Fin n, (((μ_eig j)⁻¹ : ℂ) * e.repr v j) • e j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    rw [h_eq_sum, orthonormal_fin_repr_sum e (fun j ↦ ((μ_eig j)⁻¹ : ℂ) * e.repr v j) i]
  have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin n, ‖e.repr v i‖ ^ 2 := by
    rw [← e.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  have h_le_sq : ‖w‖ ^ 2 ≤ (b⁻¹ * ‖v‖) ^ 2 := by
    rw [mul_pow, hw_sq, hv_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hμ_pos : 0 < μ_eig i := lt_of_lt_of_le hb (hμ_ge i)
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hμ_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hinv : (μ_eig i)⁻¹ ≤ b⁻¹ := (inv_le_inv₀ hμ_pos hb).mpr (hμ_ge i)
    exact pow_le_pow_left₀ (inv_nonneg.mpr hμ_pos.le) hinv 2
  exact le_of_sq_le_sq h_le_sq (by positivity)

private lemma eigenspace_preimage_bound (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    {b : ℝ} (hb : 0 < b)
    (v : ↥(⨆ (r : ℝ) (_ : b ≤ r), Module.End.eigenspace
      (((kernelOp ν K hKm ⟨1, hKb⟩).adjoint.comp
        (kernelOp ν K hKm ⟨1, hKb⟩) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :
        Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ))) :
    ∃ w : Lp ℂ 2 ν,
      ((kernelOp ν K hKm ⟨1, hKb⟩).adjoint.comp (kernelOp ν K hKm ⟨1, hKb⟩)) w = v.1 ∧
      ‖w‖ ≤ b⁻¹ * ‖v.1‖ := by
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  let T := A.adjoint.comp A
  let V : Submodule ℂ (Lp ℂ 2 ν) :=
    ⨆ (r : ℝ) (_ : b ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
  have : FiniteDimensional ℂ V := (bessel_eigenspace_finrank_le ν K hKm hKb hb).1
  obtain ⟨_, hT_symm, _⟩ := kernelOp_selfAdjoint_nonneg ν K hKm ⟨1, hKb⟩
  have hTV_mem : ∀ u ∈ V, T u ∈ V := by
    intro u hu
    induction hu using Submodule.iSup_induction' with
    | mem r w hw =>
      by_cases hr : b ≤ r
      · have heq : (⨆ (_ : b ≤ r), Module.End.eigenspace
            (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)) =
            Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ) := by simp [hr]
        rw [heq] at hw
        have hTw : T w = (r : ℂ) • w := Module.End.mem_eigenspace_iff.mp hw
        rw [hTw]
        exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr hw))
      · have heq : (⨆ (_ : b ≤ r), Module.End.eigenspace
            (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)) = ⊥ := by simp [hr]
        rw [heq, Submodule.mem_bot] at hw
        simp [hw]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
  let T_V : V →ₗ[ℂ] V :=
    { toFun := fun u ↦ ⟨T u.1, hTV_mem u.1 u.2⟩
      map_add' := fun x y ↦ Subtype.ext (T.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (T.map_smul c x.1) }
  have hTV_symm : T_V.IsSymmetric := fun x y ↦ hT_symm x.1 y.1
  let dV := Module.finrank ℂ V
  let e := hTV_symm.eigenvectorBasis rfl
  let μ_eig := hTV_symm.eigenvalues rfl
  have hμ_ge : ∀ i : Fin dV, b ≤ μ_eig i := by
    intro i
    by_contra hlt
    rw [not_le] at hlt
    have hev : T (e i : Lp ℂ 2 ν) = ((μ_eig i : ℝ) : ℂ) • (e i : Lp ℂ 2 ν) := by
      have h1 := hTV_symm.apply_eigenvectorBasis rfl i
      exact congrArg Subtype.val h1
    have hmem_eig : (e i : Lp ℂ 2 ν) ∈
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) ((μ_eig i : ℝ) : ℂ) :=
      Module.End.mem_eigenspace_iff.mpr hev
    have h_orth : ∀ u ∈ V, ⟪u, (e i : Lp ℂ 2 ν)⟫_ℂ = 0 := by
      intro u hu
      induction hu using Submodule.iSup_induction' with
      | mem r w hw =>
        by_cases hr : b ≤ r
        · have heq : (⨆ (_ : b ≤ r), Module.End.eigenspace
              (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)) =
              Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ) := by simp [hr]
          rw [heq] at hw
          have hne : (r : ℂ) ≠ ((μ_eig i : ℝ) : ℂ) := Complex.ofReal_injective.ne (by linarith)
          exact hT_symm.orthogonalFamily_eigenspaces hne ⟨w, hw⟩ ⟨_, hmem_eig⟩
        · have heq : (⨆ (_ : b ≤ r), Module.End.eigenspace
              (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)) = ⊥ := by simp [hr]
          rw [heq, Submodule.mem_bot] at hw
          simp [hw]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    have h0 := h_orth (e i : Lp ℂ 2 ν) (e i).2
    have h1 : ⟪(e i : Lp ℂ 2 ν), (e i : Lp ℂ 2 ν)⟫_ℂ = 1 := by
      change ⟪e i, e i⟫_ℂ = 1
      have h := orthonormal_iff_ite.mp e.orthonormal i i
      simpa only [↓reduceIte] using h
    rw [h0] at h1
    exact zero_ne_one h1
  let wV : V := ∑ i : Fin dV, ((μ_eig i)⁻¹ : ℂ) • (e.repr v i • e i)
  refine ⟨wV.1, ?_, ?_⟩
  · have hv_eq : v = ∑ i : Fin dV, e.repr v i • e i := (e.sum_repr v).symm
    have hTwV : T_V wV = ∑ i : Fin dV, T_V (((μ_eig i)⁻¹ : ℂ) • (e.repr v i • e i)) :=
      map_sum _ _ _
    have h_eqV : T_V wV = v := by
      rw [hTwV]
      conv_rhs => rw [hv_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, hTV_symm.apply_eigenvectorBasis rfl i, smul_smul, smul_smul]
      have hμ_ne : (μ_eig i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hμ_ge i])
      congr 1
      rw [mul_right_comm]
      change ((μ_eig i : ℂ)⁻¹ * (μ_eig i : ℂ)) * e.repr v i = e.repr v i
      rw [inv_mul_cancel₀ hμ_ne, one_mul]
    exact congrArg Subtype.val h_eqV
  · exact orthonormal_inv_weighted_norm_le e μ_eig hb hμ_ge v

private lemma starProjection_ae_norm_le (ν : Measure D) [IsProbabilityMeasure ν]
    (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    {b : ℝ} (hb : 0 < b) (f : C(D, ℂ)) :
    let A := kernelOp ν K hKm ⟨1, hKb⟩
    let T := A.adjoint.comp A
    let V : Submodule ℂ (Lp ℂ 2 ν) :=
      ⨆ (r : ℝ) (_ : b ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
    haveI : FiniteDimensional ℂ V := (bessel_eigenspace_finrank_le ν K hKm hKb hb).1
    haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
    haveI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
    ∀ᵐ x ∂ν, ‖((V.starProjection (ContinuousMap.toLp 2 ν ℂ f) : Lp ℂ 2 ν) : D → ℂ) x‖ ≤
      b⁻¹ * ‖f‖ := by
  dsimp only
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  let T := A.adjoint.comp A
  let V : Submodule ℂ (Lp ℂ 2 ν) :=
    ⨆ (r : ℝ) (_ : b ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
  have : FiniteDimensional ℂ V := (bessel_eigenspace_finrank_le ν K hKm hKb hb).1
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let v := V.starProjection (ContinuousMap.toLp 2 ν ℂ f)
  obtain ⟨w, hw_eq, hw_bd⟩ := eigenspace_preimage_bound ν K hKm hKb hb
    ⟨v, V.starProjection_apply_mem _⟩
  let K' : D × D → ℝ := fun p ↦ K (p.2, p.1)
  have hK'm : Measurable K' := hKm.comp measurable_swap
  have hK'b : ∃ M, ∀ p, |K' p| ≤ M := ⟨1, fun p ↦ hKb (p.2, p.1)⟩
  have hTw : (T w : Lp ℂ 2 ν) = kernelOp ν K' hK'm hK'b (A w) := by
    dsimp only [T, ContinuousLinearMap.comp_apply]
    rw [kernelOp_adjoint ν K hKm ⟨1, hKb⟩]
  have h_ae := kernelOp_ae_eq ν K' hK'm hK'b (A w)
  have hAw_bd : ‖A w‖ ≤ ‖w‖ := by
    have h_hs := kernelOp_norm_le_hs ν K hKm ⟨1, hKb⟩
    have h_int : ∫ p, (K p) ^ 2 ∂(ν.prod ν) ≤ 1 := by
      have h_prod : Integrable (fun p : D × D ↦ (K p) ^ 2) (ν.prod ν) :=
        Integrable.of_bound (hKm.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hKb p))
      calc ∫ p, (K p) ^ 2 ∂(ν.prod ν)
          ≤ ∫ _, (1 : ℝ) ∂(ν.prod ν) := integral_mono h_prod (integrable_const _) fun p ↦ by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hKb p)
        _ = 1 := by simp
    have hA_le : ‖A‖ ≤ 1 := by
      have hsq : ‖A‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [h_hs, h_int]
      exact le_of_sq_le_sq hsq zero_le_one
    calc ‖A w‖ ≤ ‖A‖ * ‖w‖ := A.le_opNorm w
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)
      _ = ‖w‖ := one_mul _
  have hv_le : ‖v‖ ≤ ‖f‖ := by
    have hproj : ‖v‖ ≤ ‖ContinuousMap.toLp 2 ν ℂ f‖ := by
      have h0 : ⟪ContinuousMap.toLp 2 ν ℂ f - v, v⟫_ℂ = 0 :=
        V.starProjection_inner_eq_zero _ v (V.starProjection_apply_mem _)
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
      rw [sub_add_cancel] at hpyth
      exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖ContinuousMap.toLp 2 ν ℂ f - v‖])
        (norm_nonneg _)
    have htoLp : ‖ContinuousMap.toLp 2 ν ℂ f‖ ≤ ‖f‖ := by
      have hsq : ‖ContinuousMap.toLp 2 ν ℂ f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [lp_norm_sq_c_eq]
        have hint : Integrable (fun y ↦ ‖f y‖ ^ 2) ν :=
          (f.continuous.norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc ∫ y, ‖f y‖ ^ 2 ∂ν ≤ ∫ _, ‖f‖ ^ 2 ∂ν :=
              integral_mono hint (integrable_const _) fun y ↦
                pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f y) 2
          _ = ‖f‖ ^ 2 := by simp
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    exact hproj.trans htoLp
  filter_upwards [h_ae] with x hx
  dsimp only at hw_eq hw_bd
  change ‖(v : D → ℂ) x‖ ≤ b⁻¹ * ‖f‖
  rw [← hw_eq, hTw, hx]
  calc ‖∫ y, (K' (x, y) : ℂ) * (A w : D → ℂ) y ∂ν‖
      ≤ ∫ y, ‖(K' (x, y) : ℂ) * (A w : D → ℂ) y‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖(A w : D → ℂ) y‖ ∂ν := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ norm_nonneg _)
          ((Lp.memLp (A w)).norm.integrable one_le_two) (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hKb (y, x))
    _ ≤ ‖A w‖ := integral_norm_le_lp_norm (A w)
    _ ≤ ‖w‖ := hAw_bd
    _ ≤ b⁻¹ * ‖v‖ := hw_bd
    _ ≤ b⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left hv_le (inv_nonneg.mpr hb.le)

end SpectralLift

section MainTheorem

private noncomputable def spectralApproxSeq (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b)
    (hb1 : (b : ℝ) ≤ 1) (f : C(D, ℂ)) (j : ℕ) (x : D) : ℂ :=
  let P := gapPoly ha' ha'b hb1 (2 ^ j)
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  radialClamp ((b : ℝ)⁻¹ * ‖f‖) (∫ y, (K_poly_fn μ Y K P x (x, y) : ℂ) * f y ∂(κ x))

private lemma spectralApproxSeq_measurable (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K) {a' b : ℚ} (ha' : 0 < (a' : ℝ))
    (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1) (f : C(D, ℂ)) (j : ℕ) :
    Measurable (spectralApproxSeq μ Y K ha' ha'b hb1 f j) := by
  unfold spectralApproxSeq
  refine (measurable_radialClamp _).comp ?_
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let κ₀ : @ProbabilityTheory.Kernel D D borelD borelD := κ.comap id (fun _ hs ↦ Y.le _ hs)
  have : ProbabilityTheory.IsMarkovKernel κ₀ := ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (κ
    x))⟩
  let P := gapPoly ha' ha'b hb1 (2 ^ j)
  have hm : Measurable (fun p : D × D ↦ (K_poly_fn μ Y K P p.1 (p.1, p.2) : ℂ) * f p.2) := by
    have h1 := (K_poly_fn_measurable μ Y K hKm P).comp
      (measurable_fst.prodMk (measurable_fst.prodMk measurable_snd))
    exact (Complex.continuous_ofReal.measurable.comp h1).mul (f.continuous.measurable.comp
      measurable_snd)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ₀)).measurable

private lemma spectralApproxSeq_norm_le (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b)
    (hb1 : (b : ℝ) ≤ 1) (f : C(D, ℂ)) (j : ℕ) (x : D) :
    ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x‖ ≤ (b : ℝ)⁻¹ * ‖f‖ :=
  norm_radialClamp_le (mul_nonneg (inv_nonneg.mpr (le_trans ha'.le (by exact_mod_cast ha'b.le)))
    (norm_nonneg f)) _

private lemma spectralApproxSeq_ae_l2 (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1)
    (hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν K hKm ⟨1, hKb⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ))
    (f : C(D, ℂ)) (j : ℕ) :
    ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν K hKm ⟨1, hKb⟩
      let T := A.adjoint.comp A
      let V : Submodule ℂ (Lp ℂ 2 ν) :=
        ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      haveI : FiniteDimensional ℂ V :=
        (bessel_eigenspace_finrank_le ν K hKm hKb (ha'.trans (by exact_mod_cast ha'b))).1
      haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
      haveI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      let Qv := V.starProjection (ContinuousMap.toLp 2 ν ℂ f)
      ∫ x, ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x - (Qv : D → ℂ) x‖ ^ 2 ∂ν ≤
        (1 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2 := by
  have hb_pos : 0 < (b : ℝ) := ha'.trans (by exact_mod_cast ha'b)
  filter_upwards [hV_ae, condExpKernel_idem_ae μ Y] with z hz_V hz_idem
  dsimp only
  let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  let T := A.adjoint.comp A
  let V : Submodule ℂ (Lp ℂ 2 ν) :=
    ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
  have : FiniteDimensional ℂ V :=
    (bessel_eigenspace_finrank_le ν K hKm hKb (ha'.trans (by exact_mod_cast ha'b))).1
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let Qv := V.starProjection (ContinuousMap.toLp 2 ν ℂ f)
  let P := gapPoly ha' ha'b hb1 (2 ^ j)
  have hP_spec := (exists_cutoff_poly_gap ha' (by exact_mod_cast ha'b) hb1 (2 ^ j)).choose_spec
  have hP0 : P.eval 0 = 0 := hP_spec.1
  have hP_lo : ∀ t ∈ Set.Icc (0 : ℝ) a', |P.eval t| ≤ 1 / (((2 ^ j : ℕ) : ℝ) + 1) := fun t ht ↦ by
    have h1 : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht.1, by linarith [ht.2, hb1, show (a' : ℝ) < b by exact_mod_cast ha'b]⟩
    have hab' : (a' : ℝ) < b := by exact_mod_cast ha'b
    have hle : (t - (a' : ℝ)) / ((b : ℝ) - (a' : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith [hab'])
    have hmax : max 0 (min 1 ((t - (a' : ℝ)) / ((b : ℝ) - (a' : ℝ)))) = 0 := by
      rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
    dsimp only [P, gapPoly]
    simpa [hmax] using hP_spec.2 t h1
  have hP_hi : ∀ t ∈ Set.Icc (b : ℝ) 1, |P.eval t - 1| ≤ 1 / (((2 ^ j : ℕ) : ℝ) + 1) := fun t ht ↦
    by
    have h1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hb_pos.le.trans ht.1, ht.2⟩
    have hge : 1 ≤ (t - (a' : ℝ)) / ((b : ℝ) - (a' : ℝ)) :=
      (one_le_div (by linarith [show (a' : ℝ) < b by exact_mod_cast ha'b])).mpr (by linarith [ht.1])
    have hmax : max 0 (min 1 ((t - (a' : ℝ)) / ((b : ℝ) - (a' : ℝ)))) = 1 := by
      rw [min_eq_left hge, max_eq_right zero_le_one]
    dsimp only [P, gapPoly]
    simpa [hmax] using hP_spec.2 t h1
  have h_cut := eigenspace_cutoff_approx ν K hKm hKb ha' (by exact_mod_cast ha'b)
    (by positivity) hz_V P hP_lo hP_hi
  have hzm : Measurable (K_poly_fn μ Y K P z) :=
    (K_poly_fn_measurable μ Y K hKm P).comp (Measurable.prodMk (measurable_const (a := z))
      measurable_id)
  have h_op := kernelOp_K_poly_fn μ Y K hKm hKb P hP0 z
  have h_ae_op := kernelOp_ae_eq ν (K_poly_fn μ Y K P z) hzm ⟨_, K_poly_fn_bound μ Y K hKb P z⟩
    (ContinuousMap.toLp 2 ν ℂ f)
  have h_toLp_ae : ((ContinuousMap.toLp 2 ν ℂ f : Lp ℂ 2 ν) : D → ℂ) =ᵐ[ν] f :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ) f
  have h_ker_eq : (fun x ↦ ∫ y, (K_poly_fn μ Y K P x (x, y) : ℂ) * f y ∂ν) =ᵐ[ν]
      ((Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T P
        (ContinuousMap.toLp 2 ν ℂ f) : Lp ℂ 2 ν) : D → ℂ) := by
    have h_ae_op' : ((Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T P
        (ContinuousMap.toLp 2 ν ℂ f) : Lp ℂ 2 ν) : D → ℂ) =ᵐ[ν]
        fun x ↦ ∫ y, (K_poly_fn μ Y K P z (x, y) : ℂ) *
          ((ContinuousMap.toLp 2 ν ℂ f : Lp ℂ 2 ν) : D → ℂ) y ∂ν := by
      have h_op' : kernelOp ν (K_poly_fn μ Y K P z) hzm ⟨_, K_poly_fn_bound μ Y K hKb P z⟩ =
          Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T P := h_op
      rw [← h_op']
      exact h_ae_op
    filter_upwards [hz_idem, h_ae_op'] with x hx hx_op
    rw [hx_op]
    have hx_k : K_poly_fn μ Y K P x = K_poly_fn μ Y K P z := by
      have h_kt : ∀ p, K_T_fn μ Y K x p = K_T_fn μ Y K z p := fun p ↦ by
        simp only [K_T_fn]; exact congrArg (fun ν' ↦ ∫ w, K (w, p.1) * K (w, p.2) ∂ν') hx
      have h_pow1 : ∀ n p, K_pow1_fn μ Y K n x p = K_pow1_fn μ Y K n z p := fun n ↦ by
        induction n with
        | zero => exact h_kt
        | succ n ih =>
          intro p; simp only [K_pow1_fn]
          have hfn : (fun w ↦ K_pow1_fn μ Y K n x (p.1, w) * K_T_fn μ Y K x (w, p.2)) =
              fun w ↦ K_pow1_fn μ Y K n z (p.1, w) * K_T_fn μ Y K z (w, p.2) :=
            funext fun w ↦ by rw [ih, h_kt]
          rw [hfn]
          exact congrArg (fun ν' ↦ ∫ w,
            K_pow1_fn μ Y K n z (p.1, w) * K_T_fn μ Y K z (w, p.2) ∂ν') hx
      ext p; simp only [K_poly_fn]; exact Finset.sum_congr rfl fun n _ ↦ by rw [h_pow1]
    rw [hx_k]
    refine integral_congr_ae ?_
    filter_upwards [h_toLp_ae] with y hy
    rw [hy]
  have hQv_bd := starProjection_ae_norm_le ν K hKm hKb hb_pos f
  let PTf := Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T P
    (ContinuousMap.toLp 2 ν ℂ f)
  have h_pt_le : (fun x ↦ ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x - (Qv : D → ℂ) x‖ ^ 2) ≤ᵐ[ν]
      fun x ↦ ‖(PTf : D → ℂ) x - (Qv : D → ℂ) x‖ ^ 2 := by
    filter_upwards [hz_idem, h_ker_eq, hQv_bd] with x hx hx_ker hx_bd
    have hseq_eq : spectralApproxSeq μ Y K ha' ha'b hb1 f j x =
        radialClamp ((b : ℝ)⁻¹ * ‖f‖) ((PTf : D → ℂ) x) := by
      dsimp only [spectralApproxSeq]
      rw [hx, hx_ker]
    rw [hseq_eq]
    have hcl := norm_radialClamp_sub_le (mul_nonneg (inv_nonneg.mpr hb_pos.le) (norm_nonneg f))
      (w := (PTf : D → ℂ) x) hx_bd
    exact pow_le_pow_left₀ (norm_nonneg _) hcl 2
  have hint_l : Integrable (fun x ↦ ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x -
      (Qv : D → ℂ) x‖ ^ 2) ν := by
    have hm_s := (spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f j).stronglyMeasurable
    have hmem : MemLp (fun x ↦ spectralApproxSeq μ Y K ha' ha'b hb1 f j x - (Qv : D → ℂ) x) 2 ν :=
      (MemLp.of_bound hm_s.aestronglyMeasurable ((b : ℝ)⁻¹ * ‖f‖) (ae_of_all _ fun x ↦
        spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f j x)).sub (Lp.memLp Qv)
    exact hmem.integrable_norm_pow (by norm_num)
  have hint_r : Integrable (fun x ↦ ‖(PTf : D → ℂ) x - (Qv : D → ℂ) x‖ ^ 2) ν :=
    ((Lp.memLp PTf).sub (Lp.memLp Qv)).integrable_norm_pow (by norm_num)
  have h_norm_sub : ∫ x, ‖(PTf : D → ℂ) x - (Qv : D → ℂ) x‖ ^ 2 ∂ν = ‖PTf - Qv‖ ^ 2 := by
    rw [lp_norm_sq_eq (PTf - Qv)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub PTf Qv] with x hx
    rw [hx, Pi.sub_apply]
  have h_toLp_norm : ‖ContinuousMap.toLp 2 ν ℂ f‖ ≤ ‖f‖ := by
    have hsq : ‖ContinuousMap.toLp 2 ν ℂ f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [lp_norm_sq_c_eq]
      have hint : Integrable (fun y ↦ ‖f y‖ ^ 2) ν :=
        (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace
          _)
      calc ∫ y, ‖f y‖ ^ 2 ∂ν ≤ ∫ _, ‖f‖ ^ 2 ∂ν :=
            integral_mono hint (integrable_const _) fun y ↦
              pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f y) 2
        _ = ‖f‖ ^ 2 := by simp
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have h_op_le : ‖PTf - Qv‖ ≤ 1 / (((2 ^ j : ℕ) : ℝ) + 1) * ‖f‖ := by
    calc ‖PTf - Qv‖
        = ‖(Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T P -
            V.starProjection) (ContinuousMap.toLp 2 ν ℂ f)‖ := rfl
      _ ≤ ‖Polynomial.eval₂ (algebraMap ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) T P -
            V.starProjection‖ * ‖ContinuousMap.toLp 2 ν ℂ f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 / (((2 ^ j : ℕ) : ℝ) + 1) * ‖f‖ :=
          mul_le_mul h_cut h_toLp_norm (norm_nonneg _) (by positivity)
  calc ∫ x, ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x - (Qv : D → ℂ) x‖ ^ 2 ∂ν
      ≤ ∫ x, ‖(PTf : D → ℂ) x - (Qv : D → ℂ) x‖ ^ 2 ∂ν :=
        integral_mono_ae hint_l hint_r h_pt_le
    _ = ‖PTf - Qv‖ ^ 2 := h_norm_sub
    _ ≤ (1 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2 := by
        have h1 : (1 / (((2 ^ j : ℕ) : ℝ) + 1) * ‖f‖) ^ 2 =
            (1 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2 := by push_cast; ring
        rw [← h1]
        exact pow_le_pow_left₀ (norm_nonneg _) h_op_le 2

open Classical in
private noncomputable def spectralProjRaw (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b)
    (hb1 : (b : ℝ) ≤ 1) (f : C(D, ℂ)) (x : D) : ℂ :=
  if h : ∃ l : ℂ, Tendsto (fun j ↦ spectralApproxSeq μ Y K ha' ha'b hb1 f j x) atTop (𝓝 l)
  then h.choose else 0

private lemma spectralApproxSeq_tendsto_ae (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1)
    (hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν K hKm ⟨1, hKb⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ))
    (f : C(D, ℂ)) :
    ∀ᵐ x ∂μ, Tendsto (fun j ↦ spectralApproxSeq μ Y K ha' ha'b hb1 f j x) atTop
      (𝓝 (spectralProjRaw μ Y K ha' ha'b hb1 f x)) := by
  let S_seq := spectralApproxSeq μ Y K ha' ha'b hb1 f
  have h_diff_l2 : ∀ j : ℕ, ∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ^ 2 ∂μ ≤
      (2 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2 := by
    intro j
    have h1 := spectralApproxSeq_ae_l2 μ Y K hKm hKb ha' ha'b hb1 hV_ae f (j + 1)
    have h2 := spectralApproxSeq_ae_l2 μ Y K hKm hKb ha' ha'b hb1 hV_ae f j
    have hm_diff : Measurable (fun x ↦ ‖S_seq (j + 1) x - S_seq j x‖ ^ 2) :=
      ((spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f (j + 1)).sub
        (spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f j)).norm.pow_const 2
    have h_int_mu : Integrable (fun x ↦ ‖S_seq (j + 1) x - S_seq j x‖ ^ 2) μ :=
      Integrable.of_bound hm_diff.aestronglyMeasurable ((2 * ((b : ℝ)⁻¹ * ‖f‖)) ^ 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb1' := spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f (j + 1) x
          have hb2' := spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f j x
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
    rw [← integral_condExp Y.le (μ := μ) (f := fun x ↦ ‖S_seq (j + 1) x - S_seq j x‖ ^ 2),
      integral_congr_ae (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le h_int_mu)]
    have h_z_le : ∀ᵐ z ∂μ, ∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ^ 2
        ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) ≤
        (2 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2 := by
      filter_upwards [h1, h2] with z hz1 hz2
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν K hKm ⟨1, hKb⟩
      let T := A.adjoint.comp A
      let V : Submodule ℂ (Lp ℂ 2 ν) :=
        ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      have : FiniteDimensional ℂ V :=
        (bessel_eigenspace_finrank_le ν K hKm hKb (ha'.trans (by exact_mod_cast ha'b))).1
      have : CompleteSpace V := FiniteDimensional.complete ℂ V
      have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      let Qv := V.starProjection (ContinuousMap.toLp 2 ν ℂ f)
      have hint_a : Integrable (fun x ↦ ‖S_seq (j + 1) x - (Qv : D → ℂ) x‖ ^ 2) ν := by
        have hm_s := (spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f (j +
          1)).stronglyMeasurable
        exact ((MemLp.of_bound hm_s.aestronglyMeasurable ((b : ℝ)⁻¹ * ‖f‖) (ae_of_all _ fun x ↦
          spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f (j + 1) x)).sub (Lp.memLp
            Qv)).integrable_norm_pow
          (by norm_num)
      have hint_b : Integrable (fun x ↦ ‖S_seq j x - (Qv : D → ℂ) x‖ ^ 2) ν := by
        have hm_s := (spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f j).stronglyMeasurable
        exact ((MemLp.of_bound hm_s.aestronglyMeasurable ((b : ℝ)⁻¹ * ‖f‖) (ae_of_all _ fun x ↦
          spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f j x)).sub (Lp.memLp
            Qv)).integrable_norm_pow
          (by norm_num)
      have hint_d : Integrable (fun x ↦ ‖S_seq (j + 1) x - S_seq j x‖ ^ 2) ν :=
        Integrable.of_bound hm_diff.aestronglyMeasurable ((2 * ((b : ℝ)⁻¹ * ‖f‖)) ^ 2)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hb1' := spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f (j + 1) x
            have hb2' := spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f j x
            exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
      have h_le_z : ∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ^ 2 ∂ν ≤
          2 * ∫ x, ‖S_seq (j + 1) x - (Qv : D → ℂ) x‖ ^ 2 ∂ν +
          2 * ∫ x, ‖S_seq j x - (Qv : D → ℂ) x‖ ^ 2 ∂ν := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint_a.const_mul 2)
          (hint_b.const_mul 2)]
        refine integral_mono hint_d ((hint_a.const_mul 2).add (hint_b.const_mul 2)) fun x ↦ ?_
        have htri : ‖S_seq (j + 1) x - S_seq j x‖ ≤
            ‖S_seq (j + 1) x - (Qv : D → ℂ) x‖ + ‖S_seq j x - (Qv : D → ℂ) x‖ := by
          have := norm_sub_le (S_seq (j + 1) x - (Qv : D → ℂ) x) (S_seq j x - (Qv : D → ℂ) x)
          simpa using this
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖S_seq (j + 1) x - (Qv : D → ℂ) x‖ - ‖S_seq j x - (Qv : D → ℂ) x‖)]
      have h_pow_le : (1 / ((2 ^ (j + 1) : ℝ) + 1)) ^ 2 ≤ (1 / ((2 ^ j : ℝ) + 1)) ^ 2 := by
        gcongr; norm_num; omega
      have h2_eq : 2 * ((1 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2) +
          2 * ((1 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2) =
          (2 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2 := by ring
      nlinarith [hz1, hz2, sq_nonneg ‖f‖]
    calc ∫ z, ∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ^ 2
            ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) ∂μ
        ≤ ∫ _, (2 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2 ∂μ :=
          integral_mono_ae (integrable_condExp.congr
            (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le h_int_mu))
            (integrable_const _) h_z_le
      _ = (2 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2 := by simp
  have h_l1 : ∀ j : ℕ, ∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ∂μ ≤
      (2 / ((2 ^ j : ℝ) + 1)) * ‖f‖ := fun j ↦ by
    have hm1 : Measurable (fun x ↦ ‖S_seq (j + 1) x - S_seq j x‖) :=
      ((spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f (j + 1)).sub
        (spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f j)).norm
    have hint1 : Integrable (fun x ↦ ‖S_seq (j + 1) x - S_seq j x‖) μ :=
      Integrable.of_bound hm1.aestronglyMeasurable (2 * ((b : ℝ)⁻¹ * ‖f‖))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by
            linarith [spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f (j + 1) x,
              spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f j x]))
    have hint2 : Integrable (fun x ↦ ‖S_seq (j + 1) x - S_seq j x‖ ^ 2) μ :=
      Integrable.of_bound (hm1.pow_const 2).aestronglyMeasurable ((2 * ((b : ℝ)⁻¹ * ‖f‖)) ^ 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
            linarith [spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f (j + 1) x,
              spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f j x])) 2)
    have h_cs : (∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ∂μ) ^ 2 ≤
        ∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ^ 2 ∂μ := by
      let c := ∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ∂μ
      have hint_sq : Integrable (fun x ↦ (‖S_seq (j + 1) x - S_seq j x‖ - c) ^ 2) μ := by
        have : (fun x ↦ (‖S_seq (j + 1) x - S_seq j x‖ - c) ^ 2) =
            fun x ↦ ‖S_seq (j + 1) x - S_seq j x‖ ^ 2 -
              2 * c * ‖S_seq (j + 1) x - S_seq j x‖ + c ^ 2 := by
          ext x; ring
        rw [this]
        exact (hint2.sub (hint1.const_mul (2 * c))).add (integrable_const _)
      have h0 : 0 ≤ ∫ x, (‖S_seq (j + 1) x - S_seq j x‖ - c) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ x, (‖S_seq (j + 1) x - S_seq j x‖ - c) ^ 2 ∂μ =
          (∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ^ 2 ∂μ) - c ^ 2 := by
        have : (fun x ↦ (‖S_seq (j + 1) x - S_seq j x‖ - c) ^ 2) =
            fun x ↦ (‖S_seq (j + 1) x - S_seq j x‖ ^ 2 -
              2 * c * ‖S_seq (j + 1) x - S_seq j x‖) + c ^ 2 := by
          ext x; ring
        rw [this, integral_add
          (f := fun x ↦ ‖S_seq (j + 1) x - S_seq j x‖ ^ 2 - 2 * c * ‖S_seq (j + 1) x - S_seq j x‖)
          (g := fun _ ↦ c ^ 2) (hint2.sub (hint1.const_mul (2 * c))) (integrable_const _),
          integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul, integral_const]
        simp [c]; ring
      linarith
    have hsq_le : (∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ∂μ) ^ 2 ≤
        ((2 / ((2 ^ j : ℝ) + 1)) * ‖f‖) ^ 2 := by
      calc (∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ∂μ) ^ 2
          ≤ ∫ x, ‖S_seq (j + 1) x - S_seq j x‖ ^ 2 ∂μ := h_cs
        _ ≤ (2 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2 := h_diff_l2 j
        _ = ((2 / ((2 ^ j : ℝ) + 1)) * ‖f‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (by positivity)
  have h_sum_lt : (∑' j : ℕ, ∫⁻ x, ‖S_seq (j + 1) x - S_seq j x‖ₑ ∂μ) < ⊤ := by
    have h_le : ∀ j : ℕ, ∫⁻ x, ‖S_seq (j + 1) x - S_seq j x‖ₑ ∂μ ≤
        ENNReal.ofReal ((2 * ‖f‖) * (1 / 2 : ℝ) ^ j) := fun j ↦ by
      have hm_diff : Measurable (fun x ↦ S_seq (j + 1) x - S_seq j x) :=
        (spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f (j + 1)).sub
          (spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f j)
      have hint_diff : Integrable (fun x ↦ S_seq (j + 1) x - S_seq j x) μ :=
        Integrable.of_bound hm_diff.aestronglyMeasurable (2 * ((b : ℝ)⁻¹ * ‖f‖))
          (ae_of_all _ fun x ↦ (norm_sub_le _ _).trans (by
            linarith [spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f (j + 1) x,
              spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f j x]))
      rw [← ofReal_integral_norm_eq_lintegral_enorm hint_diff]
      refine ENNReal.ofReal_le_ofReal ((h_l1 j).trans ?_)
      have h_pow : (2 : ℝ) / ((2 ^ j : ℝ) + 1) ≤ 2 * (1 / 2 : ℝ) ^ j := by
        rw [one_div, inv_pow, ← div_eq_mul_inv]
        gcongr; linarith
      calc (2 / ((2 ^ j : ℝ) + 1)) * ‖f‖
          ≤ (2 * (1 / 2 : ℝ) ^ j) * ‖f‖ := mul_le_mul_of_nonneg_right h_pow (norm_nonneg _)
        _ = (2 * ‖f‖) * (1 / 2 : ℝ) ^ j := by ring
    have h_summ : Summable (fun j : ℕ ↦ (2 * ‖f‖) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
    calc ∑' j : ℕ, ∫⁻ x, ‖S_seq (j + 1) x - S_seq j x‖ₑ ∂μ
        ≤ ∑' j : ℕ, ENNReal.ofReal ((2 * ‖f‖) * (1 / 2 : ℝ) ^ j) :=
          ENNReal.tsum_le_tsum h_le
      _ = ENNReal.ofReal (∑' j : ℕ, (2 * ‖f‖) * (1 / 2 : ℝ) ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) h_summ).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hm_enorm : ∀ j : ℕ, Measurable (fun x ↦ ‖S_seq (j + 1) x - S_seq j x‖ₑ) := fun j ↦
    ((spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f (j + 1)).sub
      (spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f j)).enorm
  rw [← lintegral_tsum (fun j ↦ (hm_enorm j).aemeasurable)] at h_sum_lt
  have h_ae_lt : ∀ᵐ x ∂μ, ∑' j : ℕ, ‖S_seq (j + 1) x - S_seq j x‖ₑ < ⊤ :=
    ae_lt_top (Measurable.tsum hm_enorm) h_sum_lt.ne
  filter_upwards [h_ae_lt] with x hx
  have h_summ : Summable (fun j : ℕ ↦ S_seq (j + 1) x - S_seq j x) := by
    have hnn : Summable (fun j : ℕ ↦ ‖S_seq (j + 1) x - S_seq j x‖₊) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne
    exact Summable.of_norm (by simpa [coe_nnnorm] using NNReal.summable_coe.mpr hnn)
  have h_conv : ∃ l : ℂ, Tendsto (fun j ↦ S_seq j x) atTop (𝓝 l) := by
    have h_cauchy : CauchySeq (fun j ↦ S_seq j x) := cauchySeq_of_summable_dist (by
      simpa only [dist_eq_norm, norm_sub_rev] using h_summ.norm)
    exact cauchySeq_tendsto_of_complete h_cauchy
  dsimp only [spectralProjRaw]
  rw [dite_eq_left h_conv]
  exact h_conv.choose_spec

open Classical in
private noncomputable def spectralProjFun (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b)
    (hb1 : (b : ℝ) ≤ 1) (f : C(D, ℂ)) : D → ℂ :=
  if h : AEStronglyMeasurable (spectralProjRaw μ Y K ha' ha'b hb1 f) μ
  then fun x ↦ radialClamp ((b : ℝ)⁻¹ * ‖f‖) (h.mk _ x)
  else fun _ ↦ 0

private lemma spectralProjFun_measurable (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b)
    (hb1 : (b : ℝ) ≤ 1) (f : C(D, ℂ)) :
    Measurable (spectralProjFun μ Y K ha' ha'b hb1 f) := by
  unfold spectralProjFun
  split_ifs with h
  · exact (measurable_radialClamp _).comp h.stronglyMeasurable_mk.measurable
  · exact measurable_const

private lemma spectralProjFun_norm_le (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b)
    (hb1 : (b : ℝ) ≤ 1) (f : C(D, ℂ)) (x : D) :
    ‖spectralProjFun μ Y K ha' ha'b hb1 f x‖ ≤ (b : ℝ)⁻¹ * ‖f‖ := by
  have hb_pos : 0 < (b : ℝ) := ha'.trans (by exact_mod_cast ha'b)
  have hM : 0 ≤ (b : ℝ)⁻¹ * ‖f‖ := mul_nonneg (inv_nonneg.mpr hb_pos.le) (norm_nonneg f)
  unfold spectralProjFun
  split_ifs with h
  · exact norm_radialClamp_le hM _
  · simpa using hM

private lemma spectralProjFun_ae_eq_raw (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1)
    (hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν K hKm ⟨1, hKb⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ))
    (f : C(D, ℂ)) :
    spectralProjFun μ Y K ha' ha'b hb1 f =ᵐ[μ] spectralProjRaw μ Y K ha' ha'b hb1 f := by
  have h_tend := spectralApproxSeq_tendsto_ae μ Y K hKm hKb ha' ha'b hb1 hV_ae f
  have h_aesm : AEStronglyMeasurable (spectralProjRaw μ Y K ha' ha'b hb1 f) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun j ↦ (spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f j).aestronglyMeasurable)
      h_tend
  have h_bd_raw : ∀ᵐ x ∂μ, ‖spectralProjRaw μ Y K ha' ha'b hb1 f x‖ ≤ (b : ℝ)⁻¹ * ‖f‖ := by
    filter_upwards [h_tend] with x hx
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hx) (Eventually.of_forall fun j ↦
      spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f j x)
  unfold spectralProjFun
  rw [dite_eq_left h_aesm]
  filter_upwards [h_aesm.ae_eq_mk, h_bd_raw] with x hx hx_bd
  rw [← hx]
  unfold radialClamp
  rw [ite_eq_left hx_bd]

private lemma spectralProjFun_ae_fiber (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1)
    (hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν K hKm ⟨1, hKb⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ))
    (f : C(D, ℂ)) :
    ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν K hKm ⟨1, hKb⟩
      let T := A.adjoint.comp A
      let V : Submodule ℂ (Lp ℂ 2 ν) :=
        ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      haveI : FiniteDimensional ℂ V :=
        (bessel_eigenspace_finrank_le ν K hKm hKb (ha'.trans (by exact_mod_cast ha'b))).1
      haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
      haveI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      ∀ᵐ x ∂ν, spectralProjFun μ Y K ha' ha'b hb1 f x =
        ((V.starProjection (ContinuousMap.toLp 2 ν ℂ f) : Lp ℂ 2 ν) : D → ℂ) x := by
  let Q_f := spectralProjFun μ Y K ha' ha'b hb1 f
  have hQ_m := spectralProjFun_measurable μ Y K ha' ha'b hb1 f
  have hQ_bd := spectralProjFun_norm_le μ Y K ha' ha'b hb1 f
  have h_tend := spectralApproxSeq_tendsto_ae μ Y K hKm hKb ha' ha'b hb1 hV_ae f
  have h_eq_raw := spectralProjFun_ae_eq_raw μ Y K hKm hKb ha' ha'b hb1 hV_ae f
  have h_tend_Q : ∀ᵐ x ∂μ, Tendsto (fun j ↦ spectralApproxSeq μ Y K ha' ha'b hb1 f j x)
      atTop (𝓝 (Q_f x)) := by
    filter_upwards [h_tend, h_eq_raw] with x hx1 hx2
    dsimp only [Q_f]; rwa [hx2]
  have h_l2_Q : Tendsto (fun j ↦ ∫ x, ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x - Q_f x‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : D, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * ((b : ℝ)⁻¹ * ‖f‖)) ^ 2)
      (fun j ↦ (((spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f j).sub
        hQ_m).norm.pow_const 2 |>.aestronglyMeasurable))
      (integrable_const _)
      (fun j ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
          linarith [spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f j x, hQ_bd x])) 2)
      (by filter_upwards [h_tend_Q] with x hx
          simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow] using (hx.sub (tendsto_const_nhds (x := Q_f x))).norm.pow 2)
  have h_all_j : ∀ᵐ z ∂μ, ∀ j : ℕ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν K hKm ⟨1, hKb⟩
      let T := A.adjoint.comp A
      let V : Submodule ℂ (Lp ℂ 2 ν) :=
        ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      haveI : FiniteDimensional ℂ V :=
        (bessel_eigenspace_finrank_le ν K hKm hKb (ha'.trans (by exact_mod_cast ha'b))).1
      haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
      haveI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      ∫ x, ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x -
        ((V.starProjection (ContinuousMap.toLp 2 ν ℂ f) : Lp ℂ 2 ν) : D → ℂ) x‖ ^ 2 ∂ν ≤
        (1 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2 :=
    ae_all_iff.mpr fun j ↦ spectralApproxSeq_ae_l2 μ Y K hKm hKb ha' ha'b hb1 hV_ae f j
  let bad : Set D := { x | ¬ Tendsto (fun j ↦ spectralApproxSeq μ Y K ha' ha'b hb1 f j x)
      atTop (𝓝 (Q_f x)) }
  have hbad_meas : MeasurableSet bad := by
    have h_eq : badᶜ = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j),
        { x | dist (spectralApproxSeq μ Y K ha' ha'b hb1 f j x) (Q_f x) < 1 / ((k : ℝ) + 1) } := by
      ext x
      simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Metric.tendsto_atTop,
        Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro h k
        obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
        exact ⟨N, fun j hj ↦ hN j hj⟩
      · intro h ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun j hj ↦ (hN j hj).trans hk⟩
    rw [← MeasurableSet.compl_iff, h_eq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact ((spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f j).dist hQ_m)
      measurableSet_Iio
  have hbad_zero : μ bad = 0 := ae_iff.mp h_tend_Q
  have hbad_fiber : ∀ᵐ z ∂μ, (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) bad = 0 := by
    have h_int_0 : ∫ z, ∫ x, bad.indicator (fun _ ↦ (1 : ℝ)) x
        ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) ∂μ = 0 := by
      have hint : Integrable (bad.indicator (fun _ ↦ (1 : ℝ))) μ :=
        Integrable.indicator (integrable_const 1) hbad_meas
      rw [← integral_congr_ae (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hint),
        integral_condExp Y.le, integral_indicator hbad_meas]
      simp [Measure.real_def, hbad_zero]
    have h_nonneg : ∀ᵐ z ∂μ, 0 ≤ ∫ x, bad.indicator (fun _ ↦ (1 : ℝ)) x
        ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) :=
      ae_of_all _ fun z ↦ integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have h_int_z : Integrable (fun z ↦ ∫ x, bad.indicator (fun _ ↦ (1 : ℝ)) x
        ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)) μ :=
      integrable_condExp.congr (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le
        (Integrable.indicator (integrable_const 1) hbad_meas))
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int_z).mp h_int_0] with z hz
    rw [integral_indicator hbad_meas, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def] at hz
    change (((@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m) z) bad).toReal = 0 at hz
    rw [ENNReal.toReal_eq_zero_iff] at hz
    exact hz.resolve_right (measure_ne_top _ _)
  filter_upwards [h_all_j, hbad_fiber] with z hz_j hz_bad
  dsimp only
  let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
  let A := kernelOp ν K hKm ⟨1, hKb⟩
  let T := A.adjoint.comp A
  let V : Submodule ℂ (Lp ℂ 2 ν) :=
    ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
  have : FiniteDimensional ℂ V :=
    (bessel_eigenspace_finrank_le ν K hKm hKb (ha'.trans (by exact_mod_cast ha'b))).1
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let Qv := V.starProjection (ContinuousMap.toLp 2 ν ℂ f)
  have h_tend_ν : ∀ᵐ x ∂ν, Tendsto (fun j ↦ spectralApproxSeq μ Y K ha' ha'b hb1 f j x)
      atTop (𝓝 (Q_f x)) := ae_iff.mpr hz_bad
  have hQv_bd := starProjection_ae_norm_le ν K hKm hKb (ha'.trans (Rat.cast_lt.mpr ha'b)) f
  have h_tend_int : Tendsto (fun j ↦ ∫ x, ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x -
      (Qv : D → ℂ) x‖ ^ 2 ∂ν) atTop (𝓝 (∫ x, ‖Q_f x - (Qv : D → ℂ) x‖ ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (2 * ((b : ℝ)⁻¹ * ‖f‖) + ‖(Qv : D → ℂ) x‖) ^ 2)
      (fun j ↦ (((spectralApproxSeq_measurable μ Y K hKm ha' ha'b hb1 f j).aestronglyMeasurable.sub
        (Lp.memLp Qv).aestronglyMeasurable).norm.pow 2))
      (by
        have hmem : MemLp (fun x ↦ 2 * ((b : ℝ)⁻¹ * ‖f‖) + ‖(Qv : D → ℂ) x‖) 2 ν :=
          (memLp_const (2 * ((b : ℝ)⁻¹ * ‖f‖))).add (Lp.memLp Qv).norm
        have h_nn : ∀ x, 0 ≤ 2 * ((b : ℝ)⁻¹ * ‖f‖) + ‖(Qv : D → ℂ) x‖ := fun x ↦
          add_nonneg (mul_nonneg zero_le_two
            (mul_nonneg (inv_nonneg.mpr (ha'.trans (Rat.cast_lt.mpr ha'b)).le) (norm_nonneg _)))
            (norm_nonneg _)
        exact hmem.integrable_norm_pow (by norm_num) |>.congr (ae_of_all _ fun x ↦ by
          dsimp only
          rw [Real.norm_of_nonneg (h_nn x)]))
      (fun j ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x‖ ≤ (b : ℝ)⁻¹ * ‖f‖ :=
          spectralApproxSeq_norm_le μ Y K ha' ha'b hb1 f j x
        have h2 : ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x - (Qv : D → ℂ) x‖ ≤
            2 * ((b : ℝ)⁻¹ * ‖f‖) + ‖(Qv : D → ℂ) x‖ := by
          calc ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x - (Qv : D → ℂ) x‖
              ≤ ‖spectralApproxSeq μ Y K ha' ha'b hb1 f j x‖ + ‖(Qv : D → ℂ) x‖ :=
                norm_sub_le _ _
            _ ≤ (b : ℝ)⁻¹ * ‖f‖ + ‖(Qv : D → ℂ) x‖ := by gcongr
            _ ≤ 2 * ((b : ℝ)⁻¹ * ‖f‖) + ‖(Qv : D → ℂ) x‖ := by
                linarith [mul_nonneg (inv_nonneg.mpr (ha'.trans (Rat.cast_lt.mpr ha'b)).le)
                  (norm_nonneg f)]
        exact pow_le_pow_left₀ (norm_nonneg _) h2 2)
      (by filter_upwards [h_tend_ν] with x hx
          exact (hx.sub (tendsto_const_nhds (x := (Qv : D → ℂ) x))).norm.pow 2)
  have h_tend_0 : Tendsto (fun j ↦ (1 / ((2 ^ j : ℝ) + 1)) ^ 2 * ‖f‖ ^ 2) atTop (𝓝 0) := by
    have h_base : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((2 ^ j : ℝ) + 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact Tendsto.atTop_add (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)) tendsto_const_nhds
    simpa using (h_base.pow 2).mul_const (‖f‖ ^ 2)
  have h_int_0 : ∫ x, ‖Q_f x - (Qv : D → ℂ) x‖ ^ 2 ∂ν = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto h_tend_int h_tend_0 (Eventually.of_forall hz_j))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hint_q : Integrable (fun x ↦ ‖Q_f x - (Qv : D → ℂ) x‖ ^ 2) ν :=
    ((MemLp.of_bound hQ_m.aestronglyMeasurable ((b : ℝ)⁻¹ * ‖f‖) (ae_of_all _ hQ_bd)).sub
      (Lp.memLp Qv)).integrable_norm_pow (by norm_num)
  have h_ae_sq := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint_q).mp
    h_int_0
  filter_upwards [h_ae_sq] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

private lemma spectralProjFun_smul_ae (μ : Measure D) [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (K : D × D → ℝ) (hKm : Measurable K) (hKb : ∀ p, |K p| ≤ 1)
    (hK_inv : ∀ u : KAlg, ∀ p : D × D, K (u • p.1, u • p.2) = K p)
    {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1)
    (hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν K hKm ⟨1, hKb⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ))
    (f : C(D, ℂ)) (u : KAlg) :
    let fu : C(D, ℂ) := f.comp ⟨(u • ·), continuous_const_smul u⟩
    ∀ᵐ x ∂μ, spectralProjFun μ Y K ha' ha'b hb1 f (u • x) =
      spectralProjFun μ Y K ha' ha'b hb1 fu x := by
  intro fu
  have h_seq_ae : ∀ j : ℕ, ∀ᵐ x ∂μ,
      spectralApproxSeq μ Y K ha' ha'b hb1 f j (u • x) =
        spectralApproxSeq μ Y K ha' ha'b hb1 fu j x := by
    intro j
    let P := gapPoly ha' ha'b hb1 (2 ^ j)
    filter_upwards [condExpKernel_smul_ae hmp Y u,
      K_poly_fn_smul_ae μ hmp Y K hKm hK_inv P u] with x hx_k hx_p
    dsimp only [spectralApproxSeq]
    have hnorm : ‖fu‖ = ‖f‖ := by
      refine le_antisymm ?_ ?_
      · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
        intro d; exact ContinuousMap.norm_coe_le_norm f (u • d)
      · rw [ContinuousMap.norm_le _ (norm_nonneg fu)]
        intro d
        have h1 := ContinuousMap.norm_coe_le_norm fu (u⁻¹ • d)
        simpa [fu, ← mul_smul] using h1
    rw [hnorm, ← hx_k, integral_map
      (f := fun y ↦ (K_poly_fn μ Y K P (u • x) (u • x, y) : ℂ) * f y)
      (continuous_const_smul u).aemeasurable
      (((Complex.continuous_ofReal.measurable.comp ((K_poly_fn_measurable μ Y K hKm P).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
        f.continuous.measurable).aestronglyMeasurable)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [fu]
    rw [hx_p (x, y)]
    rfl
  have h_all : ∀ᵐ x ∂μ, ∀ j : ℕ,
      spectralApproxSeq μ Y K ha' ha'b hb1 f j (u • x) =
        spectralApproxSeq μ Y K ha' ha'b hb1 fu j x := ae_all_iff.mpr h_seq_ae
  have h_t1 := (hmp u).quasiMeasurePreserving.ae
    (spectralApproxSeq_tendsto_ae μ Y K hKm hKb ha' ha'b hb1 hV_ae f)
  have h_t2 := spectralApproxSeq_tendsto_ae μ Y K hKm hKb ha' ha'b hb1 hV_ae fu
  have h_q1 := (hmp u).quasiMeasurePreserving.ae
    (spectralProjFun_ae_eq_raw μ Y K hKm hKb ha' ha'b hb1 hV_ae f)
  have h_q2 := spectralProjFun_ae_eq_raw μ Y K hKm hKb ha' ha'b hb1 hV_ae fu
  filter_upwards [h_all, h_t1, h_t2, h_q1, h_q2] with x hx_j ht1 ht2 hq1 hq2
  rw [hq1, hq2]
  have ht1' : Tendsto (fun j ↦ spectralApproxSeq μ Y K ha' ha'b hb1 fu j x) atTop
      (𝓝 (spectralProjRaw μ Y K ha' ha'b hb1 f (u • x))) := by
    simpa only [← hx_j _] using ht1
  exact tendsto_nhds_unique ht1' ht2

private lemma condExp_ae_eq_of_kernel_idem {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {f : D → ℂ} (hf_m : Measurable f) (hf_bd : ∃ M, ∀ d, ‖f d‖ ≤ M)
    (hf_idem : ∀ x z : D, @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m x =
      @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z → f x = f z) :
    μ[f | Y.m] =ᵐ[μ] f := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  obtain ⟨M, hM⟩ := hf_bd
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_m.aestronglyMeasurable M (ae_of_all _ hM)
  have h_ker := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hf_int
  filter_upwards [h_ker, condExpKernel_idem_ae μ Y] with z hz_k hz_i
  rw [hz_k]
  have h_const : (fun x ↦ f x) =ᵐ[κ z] fun _ ↦ f z := by
    filter_upwards [hz_i] with x hx
    exact hf_idem x z hx
  rw [integral_congr_ae h_const, integral_const]
  simp

private lemma mem_lpSubspace_ae_const_on_fiber {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {f : D → ℂ} (hf_m : Measurable f) (hf_bd : ∃ M, ∀ d, ‖f d‖ ≤ M)
    (hf_mem : (MemLp.of_bound hf_m.aestronglyMeasurable hf_bd.choose
      (ae_of_all _ hf_bd.choose_spec)).toLp f ∈ lpSubspace μ Y) :
    ∀ᵐ z ∂μ, ∃ c : ℂ, ∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z), f x = c := by
  obtain ⟨g, hg_m, hg_ae⟩ := hf_mem
  have hfg : f =ᵐ[μ] g := (MemLp.coeFn_toLp _).symm.trans hg_ae
  let bad : Set D := { x | f x ≠ g x }
  have hbad_m : MeasurableSet bad := by
    have h_eq : bad = (fun x ↦ f x - g x) ⁻¹' ({(0 : ℂ)}ᶜ) := by
      ext x; simp [bad, sub_eq_zero]
    rw [h_eq]
    exact (hf_m.sub (hg_m.mono Y.le).measurable) (measurableSet_singleton (0 : ℂ)).compl
  have hbad0 : μ bad = 0 := ae_iff.mp hfg
  have h_int_0 : ∫ z, ∫ x, bad.indicator (fun _ ↦ (1 : ℝ)) x
      ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) ∂μ = 0 := by
    have hint : Integrable (bad.indicator (fun _ ↦ (1 : ℝ))) μ :=
      Integrable.indicator (integrable_const 1) hbad_m
    rw [← integral_congr_ae (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hint),
      integral_condExp Y.le, integral_indicator hbad_m]
    simp [Measure.real_def, hbad0]
  have h_nonneg : ∀ᵐ z ∂μ, 0 ≤ ∫ x, bad.indicator (fun _ ↦ (1 : ℝ)) x
      ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) :=
    ae_of_all _ fun z ↦ integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h_int_z : Integrable (fun z ↦ ∫ x, bad.indicator (fun _ ↦ (1 : ℝ)) x
      ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)) μ :=
    integrable_condExp.congr (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le
      (Integrable.indicator (integrable_const 1) hbad_m))
  have hbad_fiber : ∀ᵐ z ∂μ, (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) bad = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int_z).mp h_int_0] with z hz
    rw [integral_indicator hbad_m, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def] at hz
    change (((@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m) z) bad).toReal = 0 at hz
    rw [ENNReal.toReal_eq_zero_iff] at hz
    exact hz.resolve_right (measure_ne_top _ _)
  let g_b : D → ℂ := fun d ↦ radialClamp hf_bd.choose (g d)
  have hg_b_m : StronglyMeasurable[Y.m] g_b :=
    ((measurable_radialClamp _).comp hg_m.measurable).stronglyMeasurable
  have hg_b_bd : ∀ d, ‖g_b d‖ ≤ hf_bd.choose := fun d ↦
    norm_radialClamp_le ((norm_nonneg (f default)).trans (hf_bd.choose_spec default)) _
  have hfg_b : f =ᵐ[μ] g_b := by
    filter_upwards [hfg] with d hd
    dsimp only [g_b]; rw [← hd]; unfold radialClamp; rw [ite_eq_left (hf_bd.choose_spec d)]
  have h_const_g : ∀ᵐ z ∂μ, ∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z),
      g_b x = g_b z := by
    have hint1 : Integrable g_b μ :=
      Integrable.of_bound (hg_b_m.mono Y.le).aestronglyMeasurable hf_bd.choose (ae_of_all _ hg_b_bd)
    have hce1 : μ[g_b | Y.m] = g_b := condExp_of_stronglyMeasurable Y.le hg_b_m hint1
    have hker1 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hint1
    have hint2 : Integrable (fun x ↦ ‖g_b x‖ ^ 2) μ :=
      Integrable.of_bound ((hg_b_m.mono Y.le).norm.pow 2).aestronglyMeasurable (hf_bd.choose ^ 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hg_b_bd x) 2)
    have hce2 : μ[fun x ↦ ‖g_b x‖ ^ 2 | Y.m] = fun x ↦ ‖g_b x‖ ^ 2 :=
      condExp_of_stronglyMeasurable Y.le (hg_b_m.norm.pow 2) hint2
    have hker2 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hint2
    filter_upwards [hker1, hker2] with z hz1 hz2
    rw [hce1] at hz1; rw [hce2] at hz2
    let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
    have h_int_eq : ∫ x, ‖g_b x - g_b z‖ ^ 2 ∂ν = 0 := by
      have h_eq : (fun x ↦ ‖g_b x - g_b z‖ ^ 2) =
          fun x ↦ (‖g_b x‖ ^ 2 - 2 * (star (g_b z) * g_b x).re) + ‖g_b z‖ ^ 2 := by
        ext x
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hi1 : Integrable (fun x ↦ ‖g_b x‖ ^ 2) ν :=
        Integrable.of_bound ((hg_b_m.mono Y.le).norm.pow 2).aestronglyMeasurable (hf_bd.choose ^ 2)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hg_b_bd x) 2)
      have hi2 : Integrable (fun x ↦ 2 * (star (g_b z) * g_b x).re) ν := by
        refine Integrable.of_bound (((Complex.reCLM.comp
          ((ContinuousLinearMap.mul ℂ ℂ (star (g_b z))).restrictScalars
            ℝ)).continuous.comp_stronglyMeasurable
          (hg_b_m.mono Y.le)).const_mul 2).aestronglyMeasurable (2 * hf_bd.choose ^ 2)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_two]
        have hre : |(star (g_b z) * g_b x).re| ≤ hf_bd.choose ^ 2 := by
          calc |(star (g_b z) * g_b x).re|
              ≤ ‖star (g_b z) * g_b x‖ := Complex.abs_re_le_norm _
            _ = ‖g_b z‖ * ‖g_b x‖ := by rw [norm_mul, norm_star]
            _ ≤ hf_bd.choose * hf_bd.choose :=
                mul_le_mul (hg_b_bd z) (hg_b_bd x) (norm_nonneg _)
                  ((norm_nonneg (g_b z)).trans (hg_b_bd z))
            _ = hf_bd.choose ^ 2 := (sq _).symm
        linarith
      have hre_int : ∫ x, (star (g_b z) * g_b x).re ∂ν =
          (star (g_b z) * ∫ x, g_b x ∂ν).re := by
        let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
          ((ContinuousLinearMap.mul ℂ ℂ (star (g_b z))).restrictScalars ℝ)
        exact L.integral_comp_comm (Integrable.of_bound (hg_b_m.mono Y.le).aestronglyMeasurable
          hf_bd.choose (ae_of_all _ hg_b_bd))
      rw [h_eq, integral_add
        (f := fun x ↦ ‖g_b x‖ ^ 2 - 2 * (star (g_b z) * g_b x).re)
        (g := fun _ ↦ ‖g_b z‖ ^ 2) (hi1.sub hi2) (integrable_const _),
        integral_sub hi1 hi2, integral_const_mul, hre_int, ← hz1, ← hz2, integral_const]
      have h_mul : (star (g_b z) * g_b z).re = ‖g_b z‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [h_mul]
      simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      ring
    have hi_sub : Integrable (fun x ↦ ‖g_b x - g_b z‖ ^ 2) ν :=
      Integrable.of_bound (((hg_b_m.mono Y.le).sub stronglyMeasurable_const).norm.pow
        2).aestronglyMeasurable
        ((2 * hf_bd.choose) ^ 2) (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by
            linarith [hg_b_bd x, hg_b_bd z])) 2)
    have h_ae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hi_sub).mp
      h_int_eq
    filter_upwards [h_ae0] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  filter_upwards [hbad_fiber, h_const_g] with z hz_bad hz_c
  refine ⟨g_b z, ?_⟩
  have hfg_ν : ∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z), f x = g x := by
    have hnot : ∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z), x ∉ bad :=
      ae_iff.mpr (by simpa [bad] using hz_bad)
    filter_upwards [hnot] with x hx
    by_contra hne; exact hx hne
  filter_upwards [hfg_ν, hz_c] with x h1 h2
  rw [h1]
  have heq : g_b x = g x := by
    dsimp only [g_b]; rw [← h1]; unfold radialClamp; rw [ite_eq_left (hf_bd.choose_spec x)]
  rw [← heq, h2]

private lemma integral_condExpKernel_prod_measurable {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {f : D → ℂ} (hf : Measurable f) :
    Measurable (fun z ↦ ∫ x, f x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)) := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let κ₀ : @ProbabilityTheory.Kernel D D borelD borelD := κ.comap id (fun _ hs ↦ Y.le _ hs)
  have : ProbabilityTheory.IsMarkovKernel κ₀ :=
    ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (κ x))⟩
  exact ((hf.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ₀)).measurable

private lemma measurable_matrix_inv_mulVec {d : ℕ}
    {G_mat : D → Matrix (Fin d) (Fin d) ℂ}
    {r_vec : D → Fin d → ℂ}
    (hG : ∀ i j : Fin d, Measurable (fun z ↦ G_mat z i j))
    (hr : ∀ j : Fin d, Measurable (fun z ↦ r_vec z j))
    (i : Fin d) :
    Measurable (fun z ↦ ((G_mat z)⁻¹.mulVec (r_vec z)) i) := by
  have hdet : Measurable (fun z ↦ (G_mat z).det) := by
    have heq : (fun z ↦ (G_mat z).det) =
        fun z ↦ ∑ σ : Equiv.Perm (Fin d),
          Equiv.Perm.sign σ • ∏ r : Fin d, G_mat z (σ r) r := by
      ext z; exact Matrix.det_apply _
    rw [heq]
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
    exact Finset.measurable_prod _ fun r _ ↦ hG (σ r) r
  have hadj : ∀ i' j' : Fin d, Measurable (fun z ↦ (G_mat z).adjugate i' j') := fun i' j' ↦ by
    have heq : (fun z ↦ (G_mat z).adjugate i' j') =
        fun z ↦ ∑ σ : Equiv.Perm (Fin d),
          Equiv.Perm.sign σ • ∏ r : Fin d,
            ((G_mat z).updateRow j' (Pi.single i' 1)) (σ r) r := by
      ext z; rw [Matrix.adjugate_apply, Matrix.det_apply]
    rw [heq]
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
    refine Finset.measurable_prod _ fun r _ ↦ ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact measurable_const
    · exact hG (σ r) r
  have hinv : ∀ i' j' : Fin d, Measurable (fun z ↦ (G_mat z)⁻¹ i' j') := fun i' j' ↦ by
    have heq : (fun z ↦ (G_mat z)⁻¹ i' j') =
        fun z ↦ (G_mat z).det⁻¹ * (G_mat z).adjugate i' j' := by
      ext z; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [heq]
    exact hdet.inv.mul (hadj i' j')
  dsimp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ ↦ (hinv i j).mul (hr j)

private lemma matrix_inv_mulVec_norm_le {d : ℕ} (G : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℂ)
    {C_N Mk N_r : ℝ} (hC_N : 0 ≤ C_N) (hMk : 0 ≤ Mk) (hN_r : 0 ≤ N_r)
    (hG_entry : ∀ a b' : Fin d, ‖G a b'‖ ≤ C_N ^ 2)
    (hr_bd : ∀ j : Fin d, ‖r j‖ ≤ C_N * Mk)
    (hdet_ge : 1 / (N_r + 1) ≤ ‖G.det‖) (i : Fin d) :
    ‖(G⁻¹.mulVec r) i‖ ≤
      (N_r + 1) * (d : ℝ) * (Nat.factorial d : ℝ) * (max (C_N ^ 2) 1) ^ d * (C_N * Mk) + 1 := by
  have hadj_entry : ∀ a b' : Fin d, ‖G.adjugate a b'‖ ≤
      (Nat.factorial d : ℝ) * (max (C_N ^ 2) 1) ^ d := fun a b' ↦ by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    calc ‖∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ •
          ∏ r' : Fin d, (G.updateRow b' (Pi.single a 1)) (σ r') r'‖
        ≤ ∑ σ : Equiv.Perm (Fin d), ‖Equiv.Perm.sign σ •
            ∏ r' : Fin d, (G.updateRow b' (Pi.single a 1)) (σ r') r'‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin d), (max (C_N ^ 2) 1) ^ d := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have h_sgn : ‖Equiv.Perm.sign σ •
              ∏ r' : Fin d, (G.updateRow b' (Pi.single a 1)) (σ r') r'‖ =
              ‖∏ r' : Fin d, (G.updateRow b' (Pi.single a 1)) (σ r') r'‖ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
            · rw [hσ, one_smul]
            · rw [hσ, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, norm_neg]
          rw [h_sgn, norm_prod]
          trans (∏ _r' : Fin d, max (C_N ^ 2) 1)
          · refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r' _ ↦ ?_
            simp only [Matrix.updateRow_apply]
            split_ifs with hr'
            · by_cases ha_r : r' = a
              · rw [ha_r, Pi.single_eq_same, norm_one]; exact le_max_right _ _
              · rw [Pi.single_eq_of_ne ha_r, norm_zero]
                exact le_trans zero_le_one (le_max_right _ _)
            · exact (hG_entry (σ r') r').trans (le_max_left _ _)
          · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, le_rfl]
      _ = (Nat.factorial d : ℝ) * (max (C_N ^ 2) 1) ^ d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  have hdet_inv : ‖G.det⁻¹‖ ≤ N_r + 1 := by
    rw [norm_inv, inv_eq_one_div]
    calc 1 / ‖G.det‖ ≤ 1 / (1 / (N_r + 1)) :=
          one_div_le_one_div_of_le (by positivity) hdet_ge
      _ = N_r + 1 := one_div_one_div (N_r + 1)
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  calc ‖∑ j : Fin d, (G.det⁻¹ • G.adjugate) i j * r j‖
      ≤ ∑ j : Fin d, ‖(G.det⁻¹ • G.adjugate) i j * r j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, (N_r + 1) * ((Nat.factorial d : ℝ) * (max (C_N ^ 2) 1) ^ d) *
          (C_N * Mk) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, Matrix.smul_apply, smul_eq_mul, norm_mul]
        refine mul_le_mul (mul_le_mul hdet_inv (hadj_entry i j) (norm_nonneg _) (by positivity))
          (hr_bd j) (norm_nonneg _) (by positivity)
    _ = (d : ℝ) * ((N_r + 1) * ((Nat.factorial d : ℝ) * (max (C_N ^ 2) 1) ^ d) *
          (C_N * Mk)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (N_r + 1) * (d : ℝ) * (Nat.factorial d : ℝ) * (max (C_N ^ 2) 1) ^ d * (C_N * Mk) + 1 := by
        linarith

private lemma gram_det_pos_ae
    (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (L : D × D → ℝ) (hL_meas : Measurable L) (hL_bd : ∀ p, |L p| ≤ 1)
    {a b : ℚ} {d : ℕ} {S : ℕ → C(D, ℂ)} {m_fn : D → ℕ} {seq : ℕ → Fin d → ℕ}
    {a' : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1)
    (h_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a : ℝ) = V (b : ℝ) ∧ Module.finrank ℂ (V (b : ℝ)) = d ∧
      ∀ hb_pos : 0 < (b : ℝ),
        LinearIndependent ℂ (fun i : Fin d ↦
          letI : Module.Finite ℂ (V (b : ℝ)) :=
            (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
          letI : CompleteSpace (V (b : ℝ)) := FiniteDimensional.complete ℂ (V (b : ℝ))
          letI : (V (b : ℝ)).HasOrthogonalProjection :=
            Submodule.HasOrthogonalProjection.ofCompleteSpace (V (b : ℝ))
          (V (b : ℝ)).starProjection (ContinuousMap.toLp 2 ν ℂ (S (seq (m_fn z) i)))))
    (hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ)) :
    ∀ᵐ z ∂μ,
      let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
      let Q_f := spectralProjFun μ Y L ha' ha'b hb1
      0 < ‖(Matrix.of (fun i j : Fin d ↦
        ∫ x, star (Q_f (S (seq (m_fn z) i)) x) *
          Q_f (S (seq (m_fn z) j)) x ∂(κ z))).det‖ := by
  have hb_pos : 0 < (b : ℝ) := ha'.trans (by exact_mod_cast ha'b)
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let Q_f := spectralProjFun μ Y L ha' ha'b hb1
  have h_all_f : ∀ᵐ z ∂μ, ∀ m : ℕ, ∀ i : Fin d,
      let ν := κ z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V : Submodule ℂ (Lp ℂ 2 ν) :=
        ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
          (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      haveI : FiniteDimensional ℂ V := (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
      haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
      haveI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      ∀ᵐ x ∂ν, Q_f (S (seq m i)) x =
        ((V.starProjection (ContinuousMap.toLp 2 ν ℂ (S (seq m i))) : Lp ℂ 2 ν) : D → ℂ) x :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun i ↦
      spectralProjFun_ae_fiber μ Y L hL_meas hL_bd ha' ha'b hb1 hV_ae (S (seq m i))
  filter_upwards [h_ae, h_all_f] with z hz hz_f
  obtain ⟨_, _, h_li⟩ := hz
  have h_li' := h_li hb_pos
  let ν := κ z
  let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
  let T := A.adjoint.comp A
  let V : Submodule ℂ (Lp ℂ 2 ν) :=
    ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
      (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
  have : FiniteDimensional ℂ V := (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let w : Fin d → Lp ℂ 2 ν := fun i ↦
    (V.starProjection (ContinuousMap.toLp 2 ν ℂ (S (seq (m_fn z) i))) : Lp ℂ 2 ν)
  have h_mat_eq : Matrix.of (fun i j : Fin d ↦
        ∫ x, star (Q_f (S (seq (m_fn z) i)) x) * Q_f (S (seq (m_fn z) j)) x ∂(κ z)) =
      Matrix.of (fun i j : Fin d ↦ ⟪w i, w j⟫_ℂ) := by
    ext i j
    dsimp only [Matrix.of_apply]
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hz_f (m_fn z) i, hz_f (m_fn z) j] with x hxi hxj
    rw [hxi, hxj]
    rw [RCLike.inner_apply, mul_comm]; rfl
  dsimp only
  rw [h_mat_eq, norm_pos_iff]
  exact (gram_det_ne_zero_iff_linearIndependent w).mpr h_li'

private lemma spectralProjFun_all_ae_fiber
    (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    (L : D × D → ℝ) (hL_meas : Measurable L) (hL_bd : ∀ p, |L p| ≤ 1)
    {d : ℕ} (S : ℕ → C(D, ℂ)) (seq : ℕ → Fin d → ℕ)
    {a' b : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1)
    (hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ))
    (fu : C(D, ℂ)) (N : ℕ) :
    ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V : Submodule ℂ (Lp ℂ 2 ν) :=
        ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
          (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      haveI : FiniteDimensional ℂ V :=
        (bessel_eigenspace_finrank_le ν L hL_meas hL_bd (ha'.trans (by exact_mod_cast ha'b))).1
      haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
      haveI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      (∀ᵐ x ∂ν, spectralProjFun μ Y L ha' ha'b hb1 fu x =
        ((V.starProjection (ContinuousMap.toLp 2 ν ℂ fu) : Lp ℂ 2 ν) : D → ℂ) x) ∧
      (∀ m ≤ N, ∀ i : Fin d, ∀ᵐ x ∂ν, spectralProjFun μ Y L ha' ha'b hb1 (S (seq m i)) x =
        ((V.starProjection (ContinuousMap.toLp 2 ν ℂ (S (seq m i))) : Lp ℂ 2 ν) : D → ℂ) x) := by
  have hb_pos : 0 < (b : ℝ) := ha'.trans (by exact_mod_cast ha'b)
  have h_fu := spectralProjFun_ae_fiber μ Y L hL_meas hL_bd ha' ha'b hb1 hV_ae fu
  have h_S : ∀ m : Fin (N + 1), ∀ i : Fin d, ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V : Submodule ℂ (Lp ℂ 2 ν) :=
        ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
          (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      haveI : FiniteDimensional ℂ V := (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
      haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
      haveI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      ∀ᵐ x ∂ν, spectralProjFun μ Y L ha' ha'b hb1 (S (seq m.1 i)) x =
        ((V.starProjection (ContinuousMap.toLp 2 ν ℂ (S (seq m.1 i))) : Lp ℂ 2 ν) :
          D → ℂ) x :=
    fun m i ↦ spectralProjFun_ae_fiber μ Y L hL_meas hL_bd ha' ha'b hb1 hV_ae (S (seq m.1 i))
  have h_S_all := ae_all_iff.mpr fun m : Fin (N + 1) ↦ ae_all_iff.mpr fun i : Fin d ↦ h_S m i
  filter_upwards [h_fu, h_S_all] with z hfz hSz
  exact ⟨hfz, fun m hm i ↦ hSz ⟨m, Nat.lt_succ_of_le hm⟩ i⟩

private lemma spectralProjFun_fiber_sq_le
    (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor)
    (L : D × D → ℝ) (hL_meas : Measurable L) (hL_bd : ∀ p, |L p| ≤ 1)
    {b : ℚ} {d : ℕ} {S : ℕ → C(D, ℂ)} {m_fn : D → ℕ} {seq : ℕ → Fin d → ℕ}
    {a' : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1)
    (hd1 : 1 ≤ d)
    (hm_meas : Measurable m_fn)
    (hm_idem : ∀ x z, @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m x =
      @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z → m_fn x = m_fn z)
    (h_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      Module.finrank ℂ (V (b : ℝ)) = d ∧
      ∀ hb_pos : 0 < (b : ℝ),
        LinearIndependent ℂ (fun i : Fin d ↦
          letI : Module.Finite ℂ (V (b : ℝ)) :=
            (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
          letI : CompleteSpace (V (b : ℝ)) := FiniteDimensional.complete ℂ (V (b : ℝ))
          letI : (V (b : ℝ)).HasOrthogonalProjection :=
            Submodule.HasOrthogonalProjection.ofCompleteSpace (V (b : ℝ))
          (V (b : ℝ)).starProjection (ContinuousMap.toLp 2 ν ℂ (S (seq (m_fn z) i)))))
    (hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ))
    (fu : C(D, ℂ)) (N : ℕ) (Mk C_N B : ℝ) (hMk_pos : 0 < Mk) (hC_N_pos : 0 < C_N)
    (hB0 : 0 ≤ B) (hfu_norm : (b : ℝ)⁻¹ * ‖fu‖ ≤ Mk)
    (E : Set D) [DecidablePred (· ∈ E)] (hE_m : MeasurableSet E)
    (g_mat : ℕ → Fin d → Fin d → D → ℂ)
    (hg_mat_eq : ∀ m i j z, g_mat m i j z =
      ∫ x, star (spectralProjFun μ Y L ha' ha'b hb1 (S (seq m i)) x) *
        spectralProjFun μ Y L ha' ha'b hb1 (S (seq m j)) x
        ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z))
    (hg_mat_idem : ∀ m i j x z,
      @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m x =
        @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z →
      g_mat m i j x = g_mat m i j z)
    (det_fn : D → ℝ)
    (hdet_eq : ∀ z, det_fn z = ‖(Matrix.of fun i j ↦ g_mat (m_fn z) i j z).det‖)
    (hdet_pos_ae : ∀ᵐ z ∂μ, 0 < det_fn z)
    (hE_def : ∀ z, z ∈ E ↔ m_fn z ≤ N ∧ 1 / ((N : ℝ) + 1) ≤ det_fn z)
    (rhs : ℕ → Fin d → D → ℂ)
    (hrhs_eq : ∀ m i z, rhs m i z =
      ∫ x, star (spectralProjFun μ Y L ha' ha'b hb1 (S (seq m i)) x) *
        spectralProjFun μ Y L ha' ha'b hb1 fu x
        ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z))
    (G_mat : D → Matrix (Fin d) (Fin d) ℂ)
    (hG_mat_eq : ∀ z, G_mat z = Matrix.of fun i j ↦ g_mat (m_fn z) i j z)
    (c_vec : D → Fin d → ℂ)
    (hc_vec_eq : ∀ z, c_vec z = (G_mat z)⁻¹.mulVec (fun i ↦ rhs (m_fn z) i z))
    (e : Fin (N + 1) × Fin d ≃ Fin ((N + 1) * d))
    (b_raw : Fin ((N + 1) * d) → D → ℂ)
    (hb_raw_eq : ∀ p z, b_raw p z =
      if z ∈ E ∧ (e.symm p).1.1 = m_fn z then c_vec z (e.symm p).2 else 0)
    (hb_raw_m : ∀ p, Measurable (b_raw p))
    (hb_raw_bd : ∀ p z, ‖b_raw p z‖ ≤ B)
    (hb_raw_idem : ∀ p x z,
      @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m x =
        @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z →
      b_raw p x = b_raw p z)
    (Hr : Fin ((N + 1) * d) → D → ℂ)
    (hHr_eq : ∀ p x, Hr p x =
      spectralProjFun μ Y L ha' ha'b hb1 (S (seq (e.symm p).1.1 (e.symm p).2)) x)
    (hHr_m : ∀ p, Measurable (Hr p))
    (hC_N_bd : ∀ p x, ‖Hr p x‖ ≤ C_N) :
    ∀ᵐ z ∂μ,
      ∫ x, ‖spectralProjFun μ Y L ha' ha'b hb1 fu x - ∑ p, b_raw p x * Hr p x‖ ^ 2
        ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) ≤
        Eᶜ.indicator (fun _ ↦ Mk ^ 2) z := by
  let Q_f := spectralProjFun μ Y L ha' ha'b hb1
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have hb_pos : 0 < (b : ℝ) := ha'.trans (by exact_mod_cast ha'b)
  have h_all_ae := spectralProjFun_all_ae_fiber μ Y L hL_meas hL_bd S seq ha' ha'b hb1 hV_ae fu N
  filter_upwards [h_ae, h_all_ae, condExpKernel_idem_ae μ Y, hdet_pos_ae] with z hz h_fib hz_idem _
  by_cases hzE : z ∈ E
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hzE)]
    obtain ⟨hmN, hdet_ge⟩ := (hE_def z).mp hzE
    let ν := κ z
    let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
    let T := A.adjoint.comp A
    let V : Submodule ℂ (Lp ℂ 2 ν) :=
      ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
        (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
    have : FiniteDimensional ℂ V := (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
    have : CompleteSpace V := FiniteDimensional.complete ℂ V
    have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
    let w : Fin d → V := fun i ↦
      ⟨V.starProjection (ContinuousMap.toLp 2 ν ℂ (S (seq (m_fn z) i))),
        V.starProjection_apply_mem _⟩
    have hw_li : LinearIndependent ℂ (fun i ↦ (w i : Lp ℂ 2 ν)) := hz.2 hb_pos
    have hw_liV : LinearIndependent ℂ w := by
      rw [linearIndependent_iff'] at hw_li ⊢
      intro s g hg i hi
      have hg' : ∑ j ∈ s, g j • (w j : Lp ℂ 2 ν) = 0 := by
        simpa using congrArg Subtype.val hg
      exact hw_li s g hg' i hi
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
    let b_basis := basisOfLinearIndependentOfCardEqFinrank hw_liV
      (by rw [Fintype.card_fin]; convert hz.1.symm)
    let q_fu : V := ⟨V.starProjection (ContinuousMap.toLp 2 ν ℂ fu),
      V.starProjection_apply_mem _⟩
    obtain ⟨c', hc'⟩ : ∃ c' : Fin d → ℂ, q_fu = ∑ i, c' i • w i := by
      refine ⟨fun i ↦ b_basis.repr q_fu i, ?_⟩
      simpa [b_basis] using (b_basis.sum_repr q_fu).symm
    have hc'_eq : Matrix.mulVec (G_mat z) c' = fun i ↦ rhs (m_fn z) i z := by
      ext i
      rw [hG_mat_eq z]
      dsimp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      have h_inner : ⟪(w i : Lp ℂ 2 ν), (q_fu : Lp ℂ 2 ν)⟫_ℂ =
          ∑ j : Fin d, c' j * ⟪(w i : Lp ℂ 2 ν), (w j : Lp ℂ 2 ν)⟫_ℂ := by
        have hq_val : (q_fu : Lp ℂ 2 ν) = ∑ j : Fin d, c' j • (w j : Lp ℂ 2 ν) := by
          simpa using congrArg Subtype.val hc'
        rw [hq_val, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right]
      have h_lhs : ⟪(w i : Lp ℂ 2 ν), (q_fu : Lp ℂ 2 ν)⟫_ℂ = rhs (m_fn z) i z := by
        rw [hrhs_eq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h_fib.1, h_fib.2 (m_fn z) hmN i] with x h1 h2
        have h1' : spectralProjFun μ Y L ha' ha'b hb1 fu x = ((q_fu : Lp ℂ 2 ν) : D → ℂ) x := by
          convert h1
        have h2' : spectralProjFun μ Y L ha' ha'b hb1 (S (seq (m_fn z) i)) x =
            ((w i : Lp ℂ 2 ν) : D → ℂ) x := by convert h2
        rw [h1', h2']
        simp only [RCLike.inner_apply, starRingEnd_apply]
        exact mul_comm _ _
      have h_rhs : ∀ j, ⟪(w i : Lp ℂ 2 ν), (w j : Lp ℂ 2 ν)⟫_ℂ = g_mat (m_fn z) i j z := by
        intro j
        rw [hg_mat_eq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h_fib.2 (m_fn z) hmN i, h_fib.2 (m_fn z) hmN j] with x h1 h2
        have h1' : spectralProjFun μ Y L ha' ha'b hb1 (S (seq (m_fn z) i)) x =
            ((w i : Lp ℂ 2 ν) : D → ℂ) x := by convert h1
        have h2' : spectralProjFun μ Y L ha' ha'b hb1 (S (seq (m_fn z) j)) x =
            ((w j : Lp ℂ 2 ν) : D → ℂ) x := by convert h2
        rw [h1', h2']
        simp only [RCLike.inner_apply, starRingEnd_apply]
        exact mul_comm _ _
      simp_rw [← h_rhs, ← h_lhs, h_inner]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hdet_ne : (G_mat z).det ≠ 0 := by
      have : 0 < det_fn z := lt_of_lt_of_le (by positivity) hdet_ge
      rw [hdet_eq, ← hG_mat_eq z] at this
      exact norm_pos_iff.mp this
    have hc_eq_c' : c_vec z = c' := by
      rw [hc_vec_eq z, ← hc'_eq, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet_ne.isUnit, Matrix.one_mulVec]
    have h_ae_zero : ∀ᵐ x ∂ν, Q_f fu x - ∑ p, b_raw p x * Hr p x = 0 := by
      have h_eq_lp : (q_fu : Lp ℂ 2 ν) = ∑ i, c' i • (w i : Lp ℂ 2 ν) := by
        simpa using congrArg Subtype.val hc'
      have h_all_i : ∀ᵐ x ∂ν, ∀ i : Fin d,
          Q_f (S (seq (m_fn z) i)) x = ((w i : Lp ℂ 2 ν) : D → ℂ) x :=
        ae_all_iff.mpr fun i ↦ by
          filter_upwards [h_fib.2 (m_fn z) hmN i] with x hx; convert hx
      have h_coe_sum : ((∑ i : Fin d, c' i • (w i : Lp ℂ 2 ν) : Lp ℂ 2 ν) : D → ℂ) =ᵐ[ν]
          fun x ↦ ∑ i : Fin d, c' i * ((w i : Lp ℂ 2 ν) : D → ℂ) x := by
        clear * -
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => exact Lp.coeFn_zero ℂ 2 ν
        | @insert a s has ih =>
          simp_rw [Finset.sum_insert has]
          filter_upwards [Lp.coeFn_add (c' a • (w a : Lp ℂ 2 ν))
            (∑ i ∈ s, c' i • (w i : Lp ℂ 2 ν)),
            Lp.coeFn_smul (c' a) (w a : Lp ℂ 2 ν), ih] with x hadd hsmul hsum
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum]
      have h_fu' : ∀ᵐ x ∂ν, Q_f fu x = ((q_fu : Lp ℂ 2 ν) : D → ℂ) x := by
        filter_upwards [h_fib.1] with x hx; convert hx
      filter_upwards [h_fu', h_all_i, h_coe_sum, hz_idem] with x hx_fu hx_i hx_sum hx_idem
      have h_sum_p : ∑ p, b_raw p x * Hr p x =
          ∑ i : Fin d, c' i * Q_f (S (seq (m_fn z) i)) x := by
        have hm_x : m_fn x = m_fn z := hm_idem x z hx_idem
        have hE_x : x ∈ E := by
          have hG_eq : G_mat x = G_mat z := by
            ext i j; simp only [hG_mat_eq, Matrix.of_apply, hm_x, hg_mat_idem (m_fn z) i j x z
              hx_idem]
          have h_det_x : det_fn x = det_fn z := by
            simp only [hdet_eq, ← hG_mat_eq, hG_eq]
          exact (hE_def x).mpr ⟨hm_x ▸ hmN, h_det_x ▸ hdet_ge⟩
        rw [← Equiv.sum_comp e]
        simp only [Fintype.sum_prod_type, hb_raw_eq, hHr_eq, Equiv.symm_apply_apply]
        have h_inner_sum : ∀ m : Fin (N + 1),
            ∑ i : Fin d, (if x ∈ E ∧ m.1 = m_fn x then c_vec x i else 0) *
              spectralProjFun μ Y L ha' ha'b hb1 (S (seq m.1 i)) x =
            if m.1 = m_fn z then ∑ i : Fin d, c' i * Q_f (S (seq (m_fn z) i)) x else 0 := by
          intro m
          by_cases hm_eq : m.1 = m_fn z
          · rw [ite_eq_left hm_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h_cond : x ∈ E ∧ m.1 = m_fn x := ⟨hE_x, hm_eq.trans hm_x.symm⟩
            rw [ite_eq_left h_cond, hm_eq]
            have hc_x : c_vec x = c_vec z := by
              have h_idem_p : ∀ p, b_raw p x = b_raw p z := fun p ↦ hb_raw_idem p x z hx_idem
              ext j
              have := h_idem_p (e (⟨m_fn z, Nat.lt_succ_of_le hmN⟩, j))
              rw [hb_raw_eq, hb_raw_eq] at this
              simp only [Equiv.symm_apply_apply, hE_x, hzE, hm_x, true_and] at this
              exact this
            rw [hc_x, hc_eq_c']
          · rw [ite_eq_right hm_eq]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have h_not : ¬ (x ∈ E ∧ m.1 = m_fn x) := fun ⟨_, h⟩ ↦ hm_eq (h.trans hm_x)
            rw [ite_eq_right h_not, zero_mul]
        simp_rw [h_inner_sum]
        rw [Finset.sum_eq_single ⟨m_fn z, Nat.lt_succ_of_le hmN⟩]
        · simp
        · intro m _ hm_ne; rw [ite_eq_right (fun h ↦ hm_ne (Fin.ext h))]
        · intro hm_not; exact (hm_not (Finset.mem_univ _)).elim
      rw [h_sum_p, hx_fu]
      rw [← h_eq_lp] at hx_sum
      rw [hx_sum]
      have h2 : ∑ i : Fin d, c' i * Q_f (S (seq (m_fn z) i)) x =
          ∑ i : Fin d, c' i * ((w i : Lp ℂ 2 ν) : D → ℂ) x :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hx_i i]
      rw [h2, sub_self]
    have h_ae_sq : (fun x ↦ ‖Q_f fu x - ∑ p, b_raw p x * Hr p x‖ ^ 2) =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h_ae_zero] with x hx
      rw [hx, norm_zero, sq, zero_mul]
    rw [integral_congr_ae h_ae_sq]
    simp
  · rw [Set.indicator_of_mem (Set.mem_compl hzE)]
    have h_ae_zero : ∀ᵐ x ∂(κ z), ∑ p, b_raw p x * Hr p x = 0 := by
      filter_upwards [hz_idem] with x hx_idem
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [hb_raw_idem p x z hx_idem, hb_raw_eq, ite_eq_right (fun ⟨h, _⟩ ↦ hzE h), zero_mul]
    have h_le : (fun x ↦ ‖Q_f fu x - ∑ p, b_raw p x * Hr p x‖ ^ 2) ≤ᵐ[κ z]
        fun _ ↦ Mk ^ 2 := by
      filter_upwards [h_ae_zero] with x hx
      rw [hx, sub_zero]
      have h1 := (spectralProjFun_norm_le μ Y L ha' ha'b hb1 fu x).trans hfu_norm
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hint_l : Integrable (fun x ↦ ‖Q_f fu x - ∑ p, b_raw p x * Hr p x‖ ^ 2) (κ z) := by
      refine Integrable.of_bound
        (((spectralProjFun_measurable μ Y L ha' ha'b hb1 fu).sub
          (Finset.measurable_sum _ fun p _ ↦
            (hb_raw_m p).mul (hHr_m p))).norm.pow_const 2 |>.aestronglyMeasurable)
        ((Mk + ∑ _p : Fin ((N + 1) * d), B * C_N) ^ 2) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖Q_f fu x‖ ≤ Mk :=
        (spectralProjFun_norm_le μ Y L ha' ha'b hb1 fu x).trans hfu_norm
      have h2 : ‖∑ p, b_raw p x * Hr p x‖ ≤ ∑ _p : Fin ((N + 1) * d), B * C_N := by
        calc ‖∑ p, b_raw p x * Hr p x‖
            ≤ ∑ p, ‖b_raw p x * Hr p x‖ := norm_sum_le _ _
          _ ≤ ∑ _p : Fin ((N + 1) * d), B * C_N := Finset.sum_le_sum fun p _ ↦ by
              rw [norm_mul]
              exact mul_le_mul (hb_raw_bd p x) (hC_N_bd p x) (norm_nonneg _) hB0
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 h2)) 2
    calc ∫ x, ‖Q_f fu x - ∑ p, b_raw p x * Hr p x‖ ^ 2 ∂(κ z)
        ≤ ∫ _, Mk ^ 2 ∂(κ z) := integral_mono_ae hint_l (integrable_const _) h_le
      _ = Mk ^ 2 := by simp

private lemma spectralProjFun_hasCompactApprox
    (μ : Measure D) [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y Y' : KAlgFactor)
    (L : D × D → ℝ) (hL_meas : Measurable L) (hL_bd : ∀ p, |L p| ≤ 1)
    (hL_inv : ∀ u : KAlg, ∀ p : D × D, L (u • p.1, u • p.2) = L p)
    {a b : ℚ} {d : ℕ} {S : ℕ → C(D, ℂ)} {m_fn : D → ℕ} {seq : ℕ → Fin d → ℕ}
    {a' : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1)
    (hd1 : 1 ≤ d)
    (hm_meas : Measurable m_fn)
    (hm_idem : ∀ x z, @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m x =
      @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z → m_fn x = m_fn z)
    (h_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a : ℝ) = V (b : ℝ) ∧ Module.finrank ℂ (V (b : ℝ)) = d ∧
      ∀ hb_pos : 0 < (b : ℝ),
        LinearIndependent ℂ (fun i : Fin d ↦
          letI : Module.Finite ℂ (V (b : ℝ)) :=
            (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
          letI : CompleteSpace (V (b : ℝ)) := FiniteDimensional.complete ℂ (V (b : ℝ))
          letI : (V (b : ℝ)).HasOrthogonalProjection :=
            Submodule.HasOrthogonalProjection.ofCompleteSpace (V (b : ℝ))
          (V (b : ℝ)).starProjection (ContinuousMap.toLp 2 ν ℂ (S (seq (m_fn z) i)))))
    (hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ))
    (hG_m : ∀ p : ℕ × KAlg,
      Measurable (fun x ↦ spectralProjFun μ Y L ha' ha'b hb1 (S p.1) (p.2 • x)))
    (hG_m_Y' : ∀ p : ℕ × KAlg,
      StronglyMeasurable[Y'.m] (fun x ↦ spectralProjFun μ Y L ha' ha'b hb1 (S p.1) (p.2 • x)))
    (hG_bd : ∀ p : ℕ × KAlg, ∃ M, ∀ x,
      ‖spectralProjFun μ Y L ha' ha'b hb1 (S p.1) (p.2 • x)‖ ≤ M) :
    ∀ k : ℕ, HasCompactApproxFun μ Y Y' (spectralProjFun μ Y L ha' ha'b hb1 (S k)) := by
  let Q_f := spectralProjFun μ Y L ha' ha'b hb1
  let G : ℕ × KAlg → D → ℂ := fun p x ↦ Q_f (S p.1) (p.2 • x)
  have hb_pos : 0 < (b : ℝ) := ha'.trans (by exact_mod_cast ha'b)
  intro k ε hε
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let g_mat : ℕ → Fin d → Fin d → D → ℂ := fun m i j z ↦
    ∫ x, star (Q_f (S (seq m i)) x) * Q_f (S (seq m j)) x ∂(κ z)
  have hg_mat_m : ∀ m i j, Measurable (g_mat m i j) := fun m i j ↦
    integral_condExpKernel_prod_measurable Y
      ((continuous_star.measurable.comp
        (spectralProjFun_measurable μ Y L ha' ha'b hb1 (S (seq m i)))).mul
        (spectralProjFun_measurable μ Y L ha' ha'b hb1 (S (seq m j))))
  have hg_mat_idem : ∀ m i j x z, κ x = κ z → g_mat m i j x = g_mat m i j z := by
    intro m i j x z hxz; simp only [g_mat, hxz]
  let det_fn : D → ℝ := fun z ↦
    ‖(Matrix.of (fun i j : Fin d ↦ g_mat (m_fn z) i j z)).det‖
  have hg_m_z : ∀ i j : Fin d, Measurable (fun z ↦ g_mat (m_fn z) i j z) := fun i j s hs ↦ by
    have heq : (fun z ↦ g_mat (m_fn z) i j z) ⁻¹' s =
        ⋃ m : ℕ, (m_fn ⁻¹' {m} ∩ g_mat m i j ⁻¹' s) := by
      ext z; simp
    rw [heq]
    exact MeasurableSet.iUnion fun m ↦
      (hm_meas (measurableSet_singleton m)).inter (hg_mat_m m i j hs)
  have hdet_m : Measurable det_fn := by
    refine Continuous.measurable continuous_norm |>.comp ?_
    have heq : (fun z ↦ (Matrix.of (fun i j : Fin d ↦ g_mat (m_fn z) i j z)).det) =
        fun z ↦ ∑ σ : Equiv.Perm (Fin d),
          Equiv.Perm.sign σ • ∏ i : Fin d, g_mat (m_fn z) (σ i) i z := by
      ext z; simp [Matrix.det_apply]
    rw [heq]
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
    exact Finset.measurable_prod _ fun i _ ↦ hg_m_z (σ i) i
  have hdet_pos_ae : ∀ᵐ z ∂μ, 0 < det_fn z :=
    gram_det_pos_ae μ Y L hL_meas hL_bd ha' ha'b hb1 h_ae hV_ae
  let E : ℕ → Set D := fun N ↦ { z | m_fn z ≤ N ∧ 1 / ((N : ℝ) + 1) ≤ det_fn z }
  have hE_m : ∀ N, MeasurableSet (E N) := fun N ↦
    (hm_meas measurableSet_Iic).inter (hdet_m measurableSet_Ici)
  have hE_mono : Monotone E := fun m n hmn z ⟨h1, h2⟩ ↦ ⟨h1.trans hmn, le_trans (by
    gcongr) h2⟩
  have hE_union : μ (⋃ N, E N) = 1 := by
    have h_ae_mem : ∀ᵐ z ∂μ, z ∈ ⋃ N, E N := by
      filter_upwards [hdet_pos_ae] with z hz
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hz
      refine Set.mem_iUnion.mpr ⟨max N (m_fn z), le_max_right _ _, ?_⟩
      calc (1 : ℝ) / (((max N (m_fn z) : ℕ) : ℝ) + 1)
          ≤ 1 / ((N : ℝ) + 1) := by gcongr; exact_mod_cast le_max_left _ _
        _ ≤ det_fn z := hN.le
    have hcompl0 : μ (⋃ N, E N)ᶜ = 0 := ae_iff.mp h_ae_mem
    have h1 := measure_add_measure_compl (MeasurableSet.iUnion hE_m) (μ := μ)
    rwa [hcompl0, add_zero, measure_univ] at h1
  have h_tend_E : Tendsto (fun N ↦ μ (E N)ᶜ) atTop (𝓝 0) := by
    have h_eq : (⋃ N, E N)ᶜ = ⋂ N, (E N)ᶜ := Set.compl_iUnion E
    have h_ant : Antitone (fun N ↦ (E N)ᶜ) := fun m n hmn ↦ Set.compl_subset_compl.mpr (hE_mono hmn)
    have h_tend := tendsto_measure_iInter_atTop (fun N ↦ (hE_m N).compl.nullMeasurableSet)
      h_ant ⟨0, measure_ne_top μ _⟩
    rw [← h_eq, measure_compl (MeasurableSet.iUnion hE_m) (measure_ne_top μ _), hE_union,
      measure_univ, tsub_self] at h_tend
    exact h_tend
  let Mk : ℝ := (b : ℝ)⁻¹ * ‖S k‖ + 1
  have hMk_pos : 0 < Mk := by
    have : 0 ≤ (b : ℝ)⁻¹ * ‖S k‖ := mul_nonneg (inv_nonneg.mpr hb_pos.le) (norm_nonneg _)
    linarith
  have h_ev_N : ∀ᶠ N in atTop, μ.real (E N)ᶜ * Mk ^ 2 < ε ^ 2 := by
    have h_real : Tendsto (fun N ↦ μ.real (E N)ᶜ * Mk ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ μ.real (E N)ᶜ) atTop (𝓝 0) := by
        change Tendsto (fun N ↦ (μ (E N)ᶜ).toReal) atTop (𝓝 0)
        exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_tend_E
      simpa using h1.mul_const (Mk ^ 2)
    exact h_real.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  obtain ⟨N, hN_lt⟩ := h_ev_N.exists
  let e := finProdFinEquiv (m := N + 1) (n := d)
  let Hr : Fin ((N + 1) * d) → D → ℂ := fun p ↦ G (seq (e.symm p).1 (e.symm p).2, 1)
  have hHr_spec : ∀ p, StronglyMeasurable[Y'.m] (Hr p) ∧ ∃ M, ∀ x, ‖Hr p x‖ ≤ M := fun p ↦ by
    have h1 : Hr p = G (seq (e.symm p).1 (e.symm p).2, 1) := rfl
    rw [h1]
    exact ⟨hG_m_Y' _, hG_bd _⟩
  let C_N : ℝ := (∑ p : Fin (N + 1) × Fin d, (b : ℝ)⁻¹ * ‖S (seq p.1 p.2)‖) + 1
  have hC_N_pos : 0 < C_N := by
    have : 0 ≤ ∑ p : Fin (N + 1) × Fin d, (b : ℝ)⁻¹ * ‖S (seq p.1 p.2)‖ :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (inv_nonneg.mpr hb_pos.le) (norm_nonneg _)
    linarith
  let B : ℝ := ((N : ℝ) + 1) * (d : ℝ) * (Nat.factorial d : ℝ) *
    (max (C_N ^ 2) 1) ^ d * (C_N * Mk) + 1
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(N + 1) * d, Hr, B, hHr_spec, hB0, fun u ↦ ?_⟩
  let fu : C(D, ℂ) := (S k).comp ⟨(u • ·), continuous_const_smul u⟩
  have hfu_norm : ‖fu‖ = ‖S k‖ := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (norm_nonneg (S k))]; intro x
      exact ContinuousMap.norm_coe_le_norm (S k) (u • x)
    · rw [ContinuousMap.norm_le _ (norm_nonneg fu)]; intro x
      have h1 := ContinuousMap.norm_coe_le_norm fu (u⁻¹ • x)
      have h_pt : fu (u⁻¹ • x) = S k x := by
        change S k (u • (u⁻¹ • x)) = S k x
        rw [smul_inv_smul]
      rwa [h_pt] at h1
  let rhs : ℕ → Fin d → D → ℂ := fun m i z ↦
    ∫ x, star (Q_f (S (seq m i)) x) * Q_f fu x ∂(κ z)
  have hrhs_m : ∀ m i, Measurable (rhs m i) := fun m i ↦
    integral_condExpKernel_prod_measurable Y
      ((continuous_star.measurable.comp
        (spectralProjFun_measurable μ Y L ha' ha'b hb1 (S (seq m i)))).mul
        (spectralProjFun_measurable μ Y L ha' ha'b hb1 fu))
  let G_mat : D → Matrix (Fin d) (Fin d) ℂ := fun z ↦
    Matrix.of (fun i j ↦ g_mat (m_fn z) i j z)
  let c_vec : D → Fin d → ℂ := fun z ↦
    (G_mat z)⁻¹.mulVec (fun i ↦ rhs (m_fn z) i z)
  have hc_m : ∀ i : Fin d, Measurable (fun z ↦ c_vec z i) := fun i ↦ by
    have hr_m' : ∀ j : Fin d, Measurable (fun z ↦ rhs (m_fn z) j z) := fun j s hs ↦ by
      have heq : (fun z ↦ rhs (m_fn z) j z) ⁻¹' s =
          ⋃ m : ℕ, (m_fn ⁻¹' {m} ∩ rhs m j ⁻¹' s) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_singleton_iff, exists_eq_left']
      rw [heq]
      exact MeasurableSet.iUnion fun m ↦
        (hm_meas (measurableSet_singleton m)).inter (hrhs_m m j hs)
    exact measurable_matrix_inv_mulVec hg_m_z hr_m' i
  have hc_bd : ∀ z ∈ E N, ∀ i : Fin d, ‖c_vec z i‖ ≤ B := by
    intro z ⟨hmN, hdet_ge⟩ i
    have hG_entry : ∀ a b' : Fin d, ‖G_mat z a b'‖ ≤ C_N ^ 2 := fun a b' ↦ by
      dsimp only [G_mat, Matrix.of_apply, g_mat]
      calc ‖∫ x, star (Q_f (S (seq (m_fn z) a)) x) *
            Q_f (S (seq (m_fn z) b')) x ∂(κ z)‖
          ≤ ∫ x, ‖star (Q_f (S (seq (m_fn z) a)) x) *
              Q_f (S (seq (m_fn z) b')) x‖ ∂(κ z) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, C_N ^ 2 ∂(κ z) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [norm_mul, norm_star]
            have ha_le : ‖Q_f (S (seq (m_fn z) a)) x‖ ≤ C_N := by
              have h1 := spectralProjFun_norm_le μ Y L ha' ha'b hb1 (S (seq (m_fn z) a)) x
              have h2 : (b : ℝ)⁻¹ * ‖S (seq (m_fn z) a)‖ ≤ C_N := by
                have hmem : (⟨m_fn z, Nat.lt_succ_of_le hmN⟩, a) ∈
                    (Finset.univ : Finset (Fin (N + 1) × Fin d)) := Finset.mem_univ _
                have hsum := Finset.single_le_sum (fun p _ ↦ mul_nonneg
                  (inv_nonneg.mpr hb_pos.le) (norm_nonneg (S (seq p.1 p.2)))) hmem
                exact le_add_of_le_of_nonneg hsum zero_le_one
              exact h1.trans h2
            have hb_le : ‖Q_f (S (seq (m_fn z) b')) x‖ ≤ C_N := by
              have h1 := spectralProjFun_norm_le μ Y L ha' ha'b hb1 (S (seq (m_fn z) b')) x
              have h2 : (b : ℝ)⁻¹ * ‖S (seq (m_fn z) b')‖ ≤ C_N := by
                have hmem : (⟨m_fn z, Nat.lt_succ_of_le hmN⟩, b') ∈
                    (Finset.univ : Finset (Fin (N + 1) × Fin d)) := Finset.mem_univ _
                have hsum := Finset.single_le_sum (fun p _ ↦ mul_nonneg
                  (inv_nonneg.mpr hb_pos.le) (norm_nonneg (S (seq p.1 p.2)))) hmem
                exact le_add_of_le_of_nonneg hsum zero_le_one
              exact h1.trans h2
            rw [sq]
            exact mul_le_mul ha_le hb_le (norm_nonneg _) hC_N_pos.le
        _ = C_N ^ 2 := by
            simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
              one_smul]
    have hrhs_bd : ∀ j : Fin d, ‖rhs (m_fn z) j z‖ ≤ C_N * Mk := fun j ↦ by
      dsimp only [rhs]
      calc ‖∫ x, star (Q_f (S (seq (m_fn z) j)) x) * Q_f fu x ∂(κ z)‖
          ≤ ∫ x, ‖star (Q_f (S (seq (m_fn z) j)) x) * Q_f fu x‖ ∂(κ z) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, C_N * Mk ∂(κ z) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [norm_mul, norm_star]
            have h1 : ‖Q_f (S (seq (m_fn z) j)) x‖ ≤ C_N := by
              have h1' := spectralProjFun_norm_le μ Y L ha' ha'b hb1 (S (seq (m_fn z) j)) x
              have h2' : (b : ℝ)⁻¹ * ‖S (seq (m_fn z) j)‖ ≤ C_N := by
                have hmem : (⟨m_fn z, Nat.lt_succ_of_le hmN⟩, j) ∈
                    (Finset.univ : Finset (Fin (N + 1) × Fin d)) := Finset.mem_univ _
                have hsum := Finset.single_le_sum (fun p _ ↦ mul_nonneg
                  (inv_nonneg.mpr hb_pos.le) (norm_nonneg (S (seq p.1 p.2)))) hmem
                exact le_add_of_le_of_nonneg hsum zero_le_one
              simpa only [Hr, G, one_smul] using h1'.trans h2'
            have h2 : ‖Q_f fu x‖ ≤ Mk := by
              have h1' := spectralProjFun_norm_le μ Y L ha' ha'b hb1 fu x
              rw [hfu_norm] at h1'; exact le_add_of_le_of_nonneg h1' zero_le_one
            exact mul_le_mul h1 h2 (norm_nonneg _) hC_N_pos.le
        _ = C_N * Mk := by
            simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
              one_smul]
    exact matrix_inv_mulVec_norm_le (G_mat z) (fun j ↦ rhs (m_fn z) j z)
      hC_N_pos.le hMk_pos.le (Nat.cast_nonneg N) hG_entry hrhs_bd hdet_ge i
  let b_raw : Fin ((N + 1) * d) → D → ℂ := fun p z ↦
    if z ∈ E N ∧ (e.symm p).1.1 = m_fn z then c_vec z (e.symm p).2 else 0
  have hb_raw_m : ∀ p, Measurable (b_raw p) := fun p ↦ by
    have hm_eq_m : MeasurableSet { z | (e.symm p).1.1 = m_fn z } := by
      have h_eq : { z | (e.symm p).1.1 = m_fn z } = m_fn ⁻¹' {(e.symm p).1.1} := by
        ext z; simp [eq_comm]
      rw [h_eq]
      exact hm_meas (measurableSet_singleton _)
    exact Measurable.ite ((hE_m N).inter hm_eq_m) (hc_m _) measurable_const
  have hb_raw_bd : ∀ p z, ‖b_raw p z‖ ≤ B := fun p z ↦ by
    dsimp only [b_raw]
    split_ifs with h
    · exact hc_bd z h.1 (e.symm p).2
    · simpa using hB0
  have hb_raw_idem : ∀ p x z, κ x = κ z → b_raw p x = b_raw p z := by
    intro p x z hxz
    have hm_eq : m_fn x = m_fn z := hm_idem x z hxz
    have hg_eq : ∀ m i j, g_mat m i j x = g_mat m i j z := fun m i j ↦ hg_mat_idem m i j x z hxz
    have hr_eq : ∀ m i, rhs m i x = rhs m i z := fun m i ↦ by simp only [rhs, hxz]
    have hG_eq : G_mat x = G_mat z := by
      ext i j; simp only [G_mat, Matrix.of_apply, hm_eq, hg_eq]
    have hdet_eq : det_fn x = det_fn z := by
      simp only [det_fn]; exact congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ ‖M.det‖) hG_eq
    have hc_eq : c_vec x = c_vec z := by
      simp only [c_vec, hG_eq]; congr 1; ext i; rw [hm_eq, hr_eq]
    have hE_eq : x ∈ E N ↔ z ∈ E N := by simp only [E, Set.mem_ofPred_eq, hm_eq, hdet_eq]
    dsimp only [b_raw]
    simp only [hE_eq, hm_eq, hc_eq]
  let b_coeff : Fin ((N + 1) * d) → D → ℂ := fun p z ↦ radialClamp B (μ[b_raw p | Y.m] z)
  refine ⟨b_coeff, fun p ↦
    ⟨((measurable_radialClamp B).comp stronglyMeasurable_condExp.measurable).stronglyMeasurable,
    fun z ↦ norm_radialClamp_le hB0 _⟩, ?_⟩
  have hb_ae : ∀ p, b_coeff p =ᵐ[μ] b_raw p := fun p ↦ by
    have hce := condExp_ae_eq_of_kernel_idem Y (hb_raw_m p) ⟨B, hb_raw_bd p⟩ (hb_raw_idem p)
    filter_upwards [hce] with z hz
    dsimp only [b_coeff]; rw [hz]; unfold radialClamp; rw [ite_eq_left (hb_raw_bd p z)]
  have h_z_int : ∀ᵐ z ∂μ,
      ∫ x, ‖Q_f fu x - ∑ p, b_raw p x * Hr p x‖ ^ 2 ∂(κ z) ≤
        (E N)ᶜ.indicator (fun _ ↦ Mk ^ 2) z :=
    spectralProjFun_fiber_sq_le μ Y L hL_meas hL_bd ha' ha'b hb1 hd1 hm_meas hm_idem
      (h_ae.mono fun z hz ↦ ⟨hz.2.1, hz.2.2⟩) hV_ae fu N Mk C_N B hMk_pos hC_N_pos hB0
      (by rw [hfu_norm]; dsimp only [Mk]; linarith)
      (E N) (hE_m N) g_mat (fun _ _ _ _ ↦ rfl) hg_mat_idem det_fn (fun _ ↦ rfl) hdet_pos_ae
      (fun _ ↦ Iff.rfl) rhs (fun _ _ _ ↦ rfl) G_mat (fun _ ↦ rfl) c_vec (fun _ ↦ rfl) e
      b_raw (fun _ _ ↦ rfl) hb_raw_m hb_raw_bd hb_raw_idem Hr
      (fun p x ↦ by simp only [Hr, G, one_smul]; rfl) (fun p ↦ hG_m _)
      (fun p x ↦ by
        have h1' := spectralProjFun_norm_le μ Y L ha' ha'b hb1
          (S (seq (e.symm p).1 (e.symm p).2)) (1 • x)
        rw [one_smul] at h1'
        have h2' : (b : ℝ)⁻¹ * ‖S (seq (e.symm p).1 (e.symm p).2)‖ ≤ C_N := by
          have hmem : e.symm p ∈ (Finset.univ : Finset (Fin (N + 1) × Fin d)) :=
            Finset.mem_univ _
          have hsum := Finset.single_le_sum (fun q _ ↦ mul_nonneg
            (inv_nonneg.mpr hb_pos.le) (norm_nonneg (S (seq q.1 q.2)))) hmem
          dsimp only [C_N]; linarith
        simpa only [Hr, G, one_smul] using h1'.trans h2')
  have h_ae_eq_int : (fun z ↦ ‖Q_f (S k) (u • z) - ∑ p, b_coeff p z * Hr p z‖ ^ 2) =ᵐ[μ]
      fun z ↦ ‖Q_f fu z - ∑ p, b_raw p z * Hr p z‖ ^ 2 := by
    have h_b_all : ∀ᵐ z ∂μ, ∀ p, b_coeff p z = b_raw p z := ae_all_iff.mpr hb_ae
    filter_upwards [spectralProjFun_smul_ae μ hmp Y L hL_meas hL_bd hL_inv ha' ha'b hb1
      hV_ae (S k) u, h_b_all] with z hz_s hz_b
    rw [show Q_f (S k) (u • z) = Q_f fu z from hz_s]
    congr 2; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hz_b p]
  rw [integral_congr_ae h_ae_eq_int]
  have hint_raw : Integrable (fun z ↦ ‖Q_f fu z - ∑ p, b_raw p z * Hr p z‖ ^ 2) μ := by
    refine Integrable.of_bound
      (((spectralProjFun_measurable μ Y L ha' ha'b hb1 fu).sub
        (Finset.measurable_sum _ fun p _ ↦
          (hb_raw_m p).mul (hG_m _))).norm.pow_const 2 |>.aestronglyMeasurable)
      ((Mk + ∑ _p : Fin ((N + 1) * d), B * C_N) ^ 2) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖Q_f fu z‖ ≤ Mk := by
      have := spectralProjFun_norm_le μ Y L ha' ha'b hb1 fu z
      rw [hfu_norm] at this; dsimp only [Mk]; linarith
    have h2 : ‖∑ p, b_raw p z * Hr p z‖ ≤ ∑ _p : Fin ((N + 1) * d), B * C_N := by
      calc ‖∑ p, b_raw p z * Hr p z‖
          ≤ ∑ p, ‖b_raw p z * Hr p z‖ := norm_sum_le _ _
        _ ≤ ∑ _p : Fin ((N + 1) * d), B * C_N := Finset.sum_le_sum fun p _ ↦ by
            rw [norm_mul]
            have hHr_bd : ‖Hr p z‖ ≤ C_N := by
              have h1' := spectralProjFun_norm_le μ Y L ha' ha'b hb1
                (S (seq (e.symm p).1 (e.symm p).2)) (1 • z)
              have h2' : (b : ℝ)⁻¹ * ‖S (seq (e.symm p).1 (e.symm p).2)‖ ≤ C_N := by
                have hmem : e.symm p ∈ (Finset.univ : Finset (Fin (N + 1) × Fin d)) :=
                  Finset.mem_univ _
                have hsum := Finset.single_le_sum (fun q _ ↦ mul_nonneg
                  (inv_nonneg.mpr hb_pos.le) (norm_nonneg (S (seq q.1 q.2)))) hmem
                dsimp only [C_N]; linarith
              simpa only [Hr, G, one_smul] using h1'.trans h2'
            exact mul_le_mul (hb_raw_bd p z) hHr_bd (norm_nonneg _) hB0
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 h2)) 2
  rw [← integral_condExp Y.le (μ := μ)
      (f := fun z ↦ ‖Q_f fu z - ∑ p, b_raw p z * Hr p z‖ ^ 2),
    integral_congr_ae (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hint_raw)]
  have hint_ind : Integrable ((E N)ᶜ.indicator (fun _ ↦ Mk ^ 2)) μ :=
    Integrable.indicator (integrable_const _) (hE_m N).compl
  calc ∫ z, ∫ x, ‖Q_f fu x - ∑ p, b_raw p x * Hr p x‖ ^ 2 ∂(κ z) ∂μ
      ≤ ∫ z, (E N)ᶜ.indicator (fun _ ↦ Mk ^ 2) z ∂μ :=
        integral_mono_ae (integrable_condExp.congr
          (ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hint_raw))
          hint_ind h_z_int
    _ = μ.real (E N)ᶜ * Mk ^ 2 := by
        rw [integral_indicator (hE_m N).compl]; simp [Measure.real_def]
    _ < ε ^ 2 := hN_lt

private lemma eigenspace_starProjection_ne_zero_of_zero_mean (ν : Measure D) [IsProbabilityMeasure
  ν]
    (L : D × D → ℝ) (hL_meas : Measurable L) (hL_bd : ∀ p, |L p| ≤ 1)
    {b : ℝ} (hb_pos : 0 < b) (f₀ : C(D, ℂ)) (Q_f₀ : D → ℂ)
    (hz_mean : ∀ᵐ x ∂ν, (∫ y, L (x, y) ∂ν) = 0)
    (hv₀_ne :
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V : Submodule ℂ (Lp ℂ 2 ν) :=
        ⨆ (r : ℝ) (_ : b ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      letI : Module.Finite ℂ V := (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
      letI : CompleteSpace V := FiniteDimensional.complete ℂ V
      letI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      (V.starProjection (ContinuousMap.toLp 2 ν ℂ f₀) : Lp ℂ 2 ν) ≠ 0)
    (hf_eq :
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V : Submodule ℂ (Lp ℂ 2 ν) :=
        ⨆ (r : ℝ) (_ : b ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      letI : Module.Finite ℂ V := (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
      letI : CompleteSpace V := FiniteDimensional.complete ℂ V
      letI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      ∀ᵐ x ∂ν, Q_f₀ x =
        ((V.starProjection (ContinuousMap.toLp 2 ν ℂ f₀) : Lp ℂ 2 ν) : D → ℂ) x)
    (hc_ae : ∃ c : ℂ, ∀ᵐ x ∂ν, Q_f₀ x = c) : False := by
  let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
  let T := A.adjoint.comp A
  let V : Submodule ℂ (Lp ℂ 2 ν) :=
    ⨆ (r : ℝ) (_ : b ≤ r), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
  let : Module.Finite ℂ V := (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let v₀ : Lp ℂ 2 ν := V.starProjection (ContinuousMap.toLp 2 ν ℂ f₀)
  obtain ⟨c, hc_ae'⟩ := hc_ae
  let one_lp : Lp ℂ 2 ν := MemLp.toLp (fun _ : D ↦ (1 : ℂ)) (memLp_const 1)
  have hA1 : A one_lp = 0 := by
    ext1
    have h_ae0 := kernelOp_ae_eq ν L hL_meas ⟨1, hL_bd⟩ one_lp
    have h_one_ae : (one_lp : D → ℂ) =ᵐ[ν] fun _ ↦ (1 : ℂ) := MemLp.coeFn_toLp _
    filter_upwards [h_ae0, hz_mean, Lp.coeFn_zero ℂ 2 ν] with x hx1 hx2 hx3
    rw [hx1, hx3, Pi.zero_apply]
    have h_int_eq : ∫ y, (L (x, y) : ℂ) * (one_lp : D → ℂ) y ∂ν =
        ((∫ y, L (x, y) ∂ν : ℝ) : ℂ) := by
      calc ∫ y, (L (x, y) : ℂ) * (one_lp : D → ℂ) y ∂ν
          = ∫ y, (L (x, y) : ℂ) ∂ν :=
            integral_congr_ae (h_one_ae.mono fun y hy ↦ by dsimp only; rw [hy, mul_one])
        _ = ((∫ y, L (x, y) ∂ν : ℝ) : ℂ) := integral_ofReal
    rw [h_int_eq, hx2, Complex.ofReal_zero]
  have hT1 : T one_lp = 0 := by
    dsimp only [T, ContinuousLinearMap.comp_apply]
    rw [hA1, map_zero]
  have hv₀_orth : ⟪v₀, one_lp⟫_ℂ = 0 := by
    obtain ⟨w, hw_eq, _⟩ := eigenspace_preimage_bound ν L hL_meas hL_bd hb_pos
      ⟨v₀, V.starProjection_apply_mem _⟩
    have hw_eq' : T w = v₀ := hw_eq
    have h_symm : ⟪(T : Module.End ℂ (Lp ℂ 2 ν)) w, one_lp⟫_ℂ =
        ⟪w, (T : Module.End ℂ (Lp ℂ 2 ν)) one_lp⟫_ℂ :=
      (kernelOp_selfAdjoint_nonneg ν L hL_meas ⟨1, hL_bd⟩).2.1 w one_lp
    rw [← hw_eq']
    change ⟪(T : Module.End ℂ (Lp ℂ 2 ν)) w, one_lp⟫_ℂ = 0
    rw [h_symm]
    change ⟪w, T one_lp⟫_ℂ = 0
    rw [hT1, inner_zero_right]
  have hv₀_eq_c : v₀ = c • one_lp := by
    ext1
    filter_upwards [hf_eq, hc_ae', Lp.coeFn_smul c one_lp, MemLp.coeFn_toLp (memLp_const (1 : ℂ))]
      with x h1 h2 h3 h4
    rw [← h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, mul_one]
  have hc0 : c = 0 := by
    rw [hv₀_eq_c, inner_smul_left] at hv₀_orth
    have h11 : ⟪one_lp, one_lp⟫_ℂ = 1 := by
      have h_one_ae : (one_lp : D → ℂ) =ᵐ[ν] fun _ ↦ (1 : ℂ) := MemLp.coeFn_toLp _
      calc ⟪one_lp, one_lp⟫_ℂ
          = ∫ x, ⟪(one_lp : D → ℂ) x, (one_lp : D → ℂ) x⟫_ℂ ∂ν :=
            MeasureTheory.L2.inner_def one_lp one_lp
        _ = ∫ _, (1 : ℂ) ∂ν :=
            integral_congr_ae (h_one_ae.mono fun x hx ↦ by
              simp only [hx, RCLike.inner_apply, map_one, mul_one])
        _ = 1 := by
            simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
              one_smul]
    rw [h11, mul_one, starRingEnd_apply, star_eq_zero] at hv₀_orth
    exact hv₀_orth
  apply hv₀_ne
  change v₀ = 0
  rw [hv₀_eq_c, hc0, zero_smul]

private lemma lpSubspace_ne_of_spectralProjFun {μ : Measure D} [IsProbabilityMeasure μ]
    (Y Y' : KAlgFactor) (L : D × D → ℝ) (hL_meas : Measurable L) (hL_bd : ∀ p, |L p| ≤ 1)
    (hL_mean_y : ∀ᵐ z ∂μ, ∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z),
      (∫ y, L (x, y) ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)) = 0)
    {a b : ℚ} {d : ℕ} {S : ℕ → C(D, ℂ)} {m_fn : D → ℕ} {seq : ℕ → Fin d → ℕ}
    {a' : ℚ} (ha' : 0 < (a' : ℝ)) (ha'b : a' < b) (hb1 : (b : ℝ) ≤ 1) (hd1 : 0 < d)
    (h_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a : ℝ) = V (b : ℝ) ∧ Module.finrank ℂ (V (b : ℝ)) = d ∧
      ∀ hb_pos : 0 < (b : ℝ),
        LinearIndependent ℂ (fun i : Fin d ↦
          letI : Module.Finite ℂ (V (b : ℝ)) :=
            (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
          letI : CompleteSpace (V (b : ℝ)) := FiniteDimensional.complete ℂ (V (b : ℝ))
          letI : (V (b : ℝ)).HasOrthogonalProjection :=
            Submodule.HasOrthogonalProjection.ofCompleteSpace (V (b : ℝ))
          (V (b : ℝ)).starProjection (ContinuousMap.toLp 2 ν ℂ (S (seq (m_fn z) i)))))
    (hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ))
    (hG_m_Y' : ∀ p : ℕ × KAlg,
      StronglyMeasurable[Y'.m] (fun x ↦ spectralProjFun μ Y L ha' ha'b hb1 (S p.1) (p.2 • x)))
    (h_eq : lpSubspace μ Y = lpSubspace μ Y') : False := by
  let Q_f := spectralProjFun μ Y L ha' ha'b hb1
  let G : ℕ × KAlg → D → ℂ := fun p x ↦ Q_f (S p.1) (p.2 • x)
  have hb_pos : 0 < (b : ℝ) := ha'.trans (by exact_mod_cast ha'b)
  have h_const_all : ∀ k : ℕ, ∀ᵐ z ∂μ, ∃ c : ℂ,
      ∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z), Q_f (S k) x = c := by
    intro k
    have hmem_Y' : (MemLp.of_bound (spectralProjFun_measurable μ Y L ha' ha'b hb1 (S
      k)).aestronglyMeasurable
        ((b : ℝ)⁻¹ * ‖S k‖) (ae_of_all _ (spectralProjFun_norm_le μ Y L ha' ha'b hb1 (S k)))).toLp
        (Q_f (S k)) ∈ lpSubspace μ Y' := by
      refine ⟨Q_f (S k), ?_, MemLp.coeFn_toLp _⟩
      simpa [G] using hG_m_Y' (k, 1)
    rw [← h_eq] at hmem_Y'
    exact mem_lpSubspace_ae_const_on_fiber Y
      (spectralProjFun_measurable μ Y L ha' ha'b hb1 (S k))
      ⟨(b : ℝ)⁻¹ * ‖S k‖, spectralProjFun_norm_le μ Y L ha' ha'b hb1 (S k)⟩ hmem_Y'
  have h_fib_all : ∀ᵐ z ∂μ, ∀ k : ℕ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V : Submodule ℂ (Lp ℂ 2 ν) :=
        ⨆ (r : ℝ) (_ : (b : ℝ) ≤ r), Module.End.eigenspace
          (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      haveI : FiniteDimensional ℂ V := (bessel_eigenspace_finrank_le ν L hL_meas hL_bd hb_pos).1
      haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
      haveI : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      (∀ᵐ x ∂ν, Q_f (S k) x =
        ((V.starProjection (ContinuousMap.toLp 2 ν ℂ (S k)) : Lp ℂ 2 ν) : D → ℂ) x) ∧
      (∃ c : ℂ, ∀ᵐ x ∂ν, Q_f (S k) x = c) :=
    ae_all_iff.mpr fun k ↦ (spectralProjFun_ae_fiber μ Y L hL_meas hL_bd ha' ha'b hb1 hV_ae (S
      k)).and
      (h_const_all k)
  obtain ⟨z, hz_mean, hz_gap, hz_fib⟩ := (hL_mean_y.and (h_ae.and h_fib_all)).exists
  let k₀ := seq (m_fn z) ⟨0, hd1⟩
  obtain ⟨hf_eq, hc_ae⟩ := hz_fib k₀
  exact eigenspace_starProjection_ne_zero_of_zero_mean
    (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) L hL_meas hL_bd hb_pos
    (S k₀) (Q_f (S k₀)) hz_mean (by convert (hz_gap.2.2 hb_pos).ne_zero ⟨0, hd1⟩)
    (by convert hf_eq) hc_ae

private lemma exists_strict_compact_extension {μ : Measure D} [IsProbabilityMeasure μ]
    (hμ : IsKAlgErgodic μ)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (hnot : ¬ IsDiagKAlgErgodicTower (relProdMeasure μ Y.m)) :
    ∃ Y' : KAlgFactor, Y.m ≤ Y'.m ∧ HasCompactApprox μ Y Y' ∧
      lpSubspace μ Y ≠ lpSubspace μ Y' := by
  have hnot' : ¬ IsKAlgErgodic (relProdMeasure μ Y.m) := by
    intro h
    exact hnot ⟨h.1, fun s hs hinv ↦ h.2 s hs hinv⟩
  obtain ⟨L, hL_meas, hL_bd, hL_inv, hL_sq_pos, hL_mean_y, _⟩ :=
    exists_invariant_zero_mean_kernel hμ hmp Y hnot'
  obtain ⟨a, b, d, S, m_fn, seq, ha, hab, hb1, hd1, _, hm_meas, hm_idem, h_ae⟩ :=
    exists_fixed_spectral_gap_ae hμ hmp Y L hL_meas hL_bd hL_inv hL_sq_pos
  let a' : ℚ := (a + b) / 2
  have ha' : 0 < (a' : ℝ) := by
    dsimp only [a']; push_cast; linarith [show (a : ℝ) < b by exact_mod_cast hab]
  have ha'b : a' < b := by
    dsimp only [a']; exact_mod_cast (by linarith [show (a : ℝ) < b by exact_mod_cast hab] :
      ((a : ℝ) + b) / 2 < b)
  have hb_pos : 0 < (b : ℝ) := ha'.trans (by exact_mod_cast ha'b)
  have hV_ae : ∀ᵐ z ∂μ,
      let ν := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z
      let A := kernelOp ν L hL_meas ⟨1, hL_bd⟩
      let T := A.adjoint.comp A
      let V := fun t : ℝ ↦ ⨆ (r : ℝ) (_ : t ≤ r),
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 ν)) (r : ℂ)
      V (a' : ℝ) = V (b : ℝ) := by
    filter_upwards [h_ae] with z hz
    simpa [a'] using hz.1
  let Q_f := spectralProjFun μ Y L ha' ha'b hb1
  let G : ℕ × KAlg → D → ℂ := fun p x ↦ Q_f (S p.1) (p.2 • x)
  have hG_m : ∀ p, Measurable (G p) := fun p ↦
    (spectralProjFun_measurable μ Y L ha' ha'b hb1 (S p.1)).comp
      (continuous_const_smul p.2).measurable
  let Y' : KAlgFactor :=
    { m := Y.m ⊔ ⨆ p : ℕ × KAlg, MeasurableSpace.comap (G p) inferInstance
      le := sup_le Y.le (iSup_le fun p ↦ (hG_m p).comap_le)
      smul_measurable := fun v ↦ by
        rw [measurable_iff_comap_le, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
        refine sup_le ((measurable_iff_comap_le.mp (Y.smul_measurable v)).trans le_sup_left)
          (iSup_le fun p ↦ ?_)
        rw [MeasurableSpace.comap_comp]
        have hcomp : G p ∘ (fun d : D ↦ v • d) = G (p.1, p.2 * v) := by
          ext d; simp [G, mul_smul]
        rw [hcomp]
        exact le_trans (le_iSup (fun q : ℕ × KAlg ↦ MeasurableSpace.comap (G q) inferInstance)
          (p.1, p.2 * v)) le_sup_right }
  have hY_le_Y' : Y.m ≤ Y'.m := le_sup_left
  have hG_m_Y' : ∀ p, StronglyMeasurable[Y'.m] (G p) := fun p ↦ by
    refine (@measurable_iff_comap_le D ℂ Y'.m inferInstance (G p) |>.mpr ?_).stronglyMeasurable
    exact le_trans (le_iSup (fun q : ℕ × KAlg ↦ MeasurableSpace.comap (G q) inferInstance) p)
      le_sup_right
  have hG_bd : ∀ p, ∃ M, ∀ x, ‖G p x‖ ≤ M := fun p ↦
    ⟨(b : ℝ)⁻¹ * ‖S p.1‖, fun x ↦ spectralProjFun_norm_le μ Y L ha' ha'b hb1 (S p.1) (p.2 • x)⟩
  have hQ_ca : ∀ k : ℕ, HasCompactApproxFun μ Y Y' (Q_f (S k)) :=
    spectralProjFun_hasCompactApprox μ hmp Y Y' L hL_meas hL_bd hL_inv ha' ha'b hb1 hd1
      hm_meas hm_idem h_ae hV_ae hG_m hG_m_Y' hG_bd
  have hG_ca : ∀ p : ℕ × KAlg, HasCompactApproxFun μ Y Y' (G p) := fun ⟨k, u₀⟩ ε hε ↦ by
    obtain ⟨q, Hr, B, hHr, hB0, happrox⟩ := hQ_ca k ε hε
    refine ⟨q, Hr, B, hHr, hB0, fun u ↦ ?_⟩
    obtain ⟨b, hb, hint⟩ := happrox (u₀ * u)
    refine ⟨b, hb, ?_⟩
    simpa [G, mul_smul] using hint
  have h_ca : HasCompactApprox μ Y Y' :=
    hasCompactApprox_of_generators μ hmp Y Y' hY_le_Y' G hG_m_Y' hG_bd hG_ca le_rfl
  exact ⟨Y', hY_le_Y', h_ca, fun h_eq ↦ lpSubspace_ne_of_spectralProjFun Y Y' L hL_meas
    hL_bd hL_mean_y ha' ha'b hb1 hd1 h_ae hV_ae hG_m_Y' h_eq⟩

theorem exists_compact_tower_ergodic {μ : Measure D} [IsProbabilityMeasure μ]
    (hμ : IsKAlgErgodic μ)
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ) :
    ∃ Y : KAlgFactor, IsCompactTowerFactor μ Y ∧ IsDiagKAlgErgodicTower (relProdMeasure μ Y.m) := by
  obtain ⟨Y, hY_tower, hY_max⟩ := exists_maximal_compact_tower_factor μ
  refine ⟨Y, hY_tower, ?_⟩
  by_contra hnot
  obtain ⟨Y', hle, hca, hne⟩ := exists_strict_compact_extension hμ hmp Y hnot
  exact hne (hY_max Y' hle hca)

end MainTheorem

end Erdos706.Ws38
