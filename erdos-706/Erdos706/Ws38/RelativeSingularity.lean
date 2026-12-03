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
public import Erdos706.Ws38.MeasurableCenter

/-!
# Relative Singularity (Lemma 2.9)

Proves Lemma 2.9 of Howe et al. (2026) for Erdős Problem 706:
for any wild `KAlg`-ergodic probability measure `μ` on `D`, any factor `Y` in a countable
compact tower (`IsCompactTowerFactor μ Y`), and any `KAlg`-equivariant measurable map
`d : D → D` with wild pushforward law `μ.map d`, the conditional difference law
`condDiffLawOf μ Y.m d` assigns measure zero to `C_sub`. In particular,
`Wild (condDiffLaw μ Y.m)`.
-/


@[expose] public section

open Complex MeasureTheory Filter Topology ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise

namespace Erdos706.Ws38

/- ### 1. Algebraic, ergodic, and conditional-kernel helpers -/

private lemma sqrt_mem_FAlg_rs {x : ℝ} (hx : x ∈ FAlg) (hx0 : 0 ≤ x) : Real.sqrt x ∈ FAlg := by
  let p : Polynomial EAlg := Polynomial.X ^ 2 - Polynomial.C (FAlg.toEAlg ⟨x, hx⟩)
  have hp_deg : p.degree ≠ 0 := by
    have h1 : (Polynomial.X ^ 2 : Polynomial EAlg).degree = (2 : WithBot ℕ) :=
      Polynomial.degree_X_pow 2
    have h0 : (Polynomial.C (FAlg.toEAlg ⟨x, hx⟩)).degree ≤ 0 := Polynomial.degree_C_le
    have hlt : (Polynomial.C (FAlg.toEAlg ⟨x, hx⟩)).degree <
        (Polynomial.X ^ 2 : Polynomial EAlg).degree := by
      rw [h1]; exact lt_of_le_of_lt h0 (by decide)
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, h1]
    decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root p hp_deg
  have hw_sq : w ^ 2 = FAlg.toEAlg ⟨x, hx⟩ := by simpa [p, sub_eq_zero] using hw
  have hwC : (w : ℂ) ^ 2 = ((Real.sqrt x : ℝ) : ℂ) ^ 2 := by
    have h1 : ((w ^ 2 : EAlg) : ℂ) = (x : ℂ) := congrArg Subtype.val hw_sq
    push_cast at h1
    rw [h1]
    exact_mod_cast (Real.sq_sqrt hx0).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwC with hpos | hneg
  · change ((Real.sqrt x : ℝ) : ℂ) ∈ EAlg
    rw [← hpos]
    exact w.2
  · change ((Real.sqrt x : ℝ) : ℂ) ∈ EAlg
    have hneg' : ((Real.sqrt x : ℝ) : ℂ) = -(w : ℂ) := by linear_combination hneg
    rw [hneg']
    exact EAlg.neg_mem w.2

/-- Every `x : FAlg` with `|x| < 1` is a sum of two algebraic unit directions in `KAlg`. -/
private lemma exists_kAlg_sum_of_abs_lt_one {x : FAlg} (hx : |(x : ℝ)| < 1) :
    ∃ k k' : KAlg, KAlg.toEAlg k + KAlg.toEAlg k' = FAlg.toEAlg x := by
  let re : ℝ := (x : ℝ) / 2
  have hre_mem : re ∈ FAlg := FAlg.div_mem x.2 (by exact_mod_cast rat_mem_FAlg 2)
  have hre_sq : re ^ 2 < 1 := by
    have h1 : |re| < 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h2 : |re| ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg re]
    rw [sq_abs] at h2
    linarith
  have hrad_nn : 0 ≤ 1 - re ^ 2 := by linarith
  have hrad_mem : 1 - re ^ 2 ∈ FAlg := FAlg.sub_mem FAlg.one_mem (FAlg.pow_mem hre_mem 2)
  let im : ℝ := Real.sqrt (1 - re ^ 2)
  have him_mem : im ∈ FAlg := sqrt_mem_FAlg_rs hrad_mem hrad_nn
  have him_sq : im ^ 2 = 1 - re ^ 2 := Real.sq_sqrt hrad_nn
  let kC : ℂ := (re : ℂ) + (im : ℂ) * Complex.I
  let k'C : ℂ := (re : ℂ) - (im : ℂ) * Complex.I
  have hk_norm : ‖kC‖ = 1 := by
    have hsq : ‖kC‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [kC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      nlinarith [him_sq]
    nlinarith [norm_nonneg kC]
  have hk'_norm : ‖k'C‖ = 1 := by
    have hsq : ‖k'C‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [k'C, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
        Complex.sub_im, Complex.mul_im, zero_sub]
      nlinarith [him_sq]
    nlinarith [norm_nonneg k'C]
  have hk_mem : kC ∈ EAlg := EAlg.add_mem hre_mem (EAlg.mul_mem him_mem i_mem_EAlg)
  have hk'_mem : k'C ∈ EAlg := EAlg.sub_mem hre_mem (EAlg.mul_mem him_mem i_mem_EAlg)
  refine ⟨⟨⟨kC, mem_sphere_zero_iff_norm.mpr hk_norm⟩, hk_mem⟩,
    ⟨⟨k'C, mem_sphere_zero_iff_norm.mpr hk'_norm⟩, hk'_mem⟩, ?_⟩
  ext1
  change kC + k'C = ((x : ℝ) : ℂ)
  simp only [kC, k'C, re]
  push_cast
  ring

private lemma rotKAlg_inv_self (u : KAlg) (ξ : R2) : rotKAlg u⁻¹ (rotKAlg u ξ) = ξ := by
  have h1 : ∀ η : R2, ⟪rotKAlg u⁻¹ (rotKAlg u ξ), η⟫_ℝ = ⟪ξ, η⟫_ℝ := fun η ↦ by
    rw [← rotKAlg_adjoint u (rotKAlg u ξ) η, (rotKAlg u).inner_map_map]
  exact ext_inner_right ℝ h1

private lemma rotKAlg_self_inv (u : KAlg) (ξ : R2) : rotKAlg u (rotKAlg u⁻¹ ξ) = ξ := by
  simpa [inv_inv] using rotKAlg_inv_self u⁻¹ ξ

/-- `rotKAlg u` bundled as a `LinearIsometryEquiv` on `R2`. -/
private noncomputable def rotKAlgEquiv (u : KAlg) : R2 ≃ₗᵢ[ℝ] R2 where
  toLinearMap := (rotKAlg u).toLinearMap
  invFun := rotKAlg u⁻¹
  left_inv := rotKAlg_inv_self u
  right_inv := rotKAlg_self_inv u
  norm_map' ξ := (rotKAlg u).norm_map ξ

/-- Any `KAlg`-a.e.-invariant measurable set has measure `0` or `1` under a `KAlg`-ergodic `μ`. -/
private lemma measure_eq_zero_or_one_of_ae_inv {μ : Measure D}
    (herg : IsKAlgErgodic μ) {s : Set D} (hs : MeasurableSet s)
    (hinv : ∀ u : KAlg, ∀ᵐ x ∂μ, (u • x ∈ s) ↔ (x ∈ s)) :
    μ s = 0 ∨ μ s = 1 := by
  have := herg.1
  let s' : Set D := ⋂ u : KAlg, (fun x : D ↦ u • x) ⁻¹' s
  have hs'_meas : MeasurableSet s' :=
    MeasurableSet.iInter fun u ↦ (continuous_const_smul u).measurable hs
  have hs'_inv : ∀ v : KAlg, (fun x : D ↦ v • x) ⁻¹' s' = s' := by
    intro v
    ext x
    simp only [s', Set.mem_preimage, Set.mem_iInter, ← mul_smul]
    exact ⟨fun h u ↦ by simpa [mul_assoc] using h (u * v⁻¹), fun h u ↦ h (u * v)⟩
  have h_ae : (s' : Set D) =ᵐ[μ] s := by
    change (fun x : D ↦ x ∈ s') =ᵐ[μ] (fun x : D ↦ x ∈ s)
    rw [Filter.EventuallyEq, ae_iff]
    have hall : ∀ᵐ x ∂μ, ∀ u : KAlg, u • x ∈ s ↔ x ∈ s := ae_all_iff.mpr hinv
    have hsub : {x : D | ¬ ((x ∈ s') = (x ∈ s))} ⊆
        {x : D | ¬ ∀ u : KAlg, u • x ∈ s ↔ x ∈ s} := by
      intro x hx hallx
      apply hx
      apply propext
      simp only [s', Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h ↦ (hallx 1).mp (h 1), fun h u ↦ (hallx u).mpr h⟩
    exact measure_mono_null hsub (ae_iff.mp hall)
  have h_eq : μ s' = μ s := measure_congr h_ae
  rw [← h_eq]
  exact herg.2 s' hs'_meas hs'_inv

/-- Any a.e. `KAlg`-invariant measurable real function on a `KAlg`-ergodic system is a.e.
constant. -/
private lemma ae_const_of_isKAlgErgodic {μ : Measure D}
    (herg : IsKAlgErgodic μ) {f : D → ℝ} (hf : Measurable f)
    (hinv : ∀ u : KAlg, ∀ᵐ x ∂μ, f (u • x) = f x) :
    ∃ a : ℝ, ∀ᵐ x ∂μ, f x = a := by
  have := herg.1
  have h01 : ∀ t : ℝ, μ {x | f x ≤ t} = 0 ∨ μ {x | f x ≤ t} = 1 := by
    intro t
    refine measure_eq_zero_or_one_of_ae_inv herg (hf measurableSet_Iic) fun u ↦ ?_
    filter_upwards [hinv u] with x hx
    simp [hx]
  let S : Set ℝ := {t : ℝ | μ {x | f x ≤ t} = 1}
  have hS_ne : S.Nonempty := by
    have htend : Tendsto (fun n : ℕ ↦ μ {x | f x ≤ (n : ℝ)}) atTop (nhds (μ Set.univ)) := by
      have hunion : (⋃ n : ℕ, {x : D | f x ≤ (n : ℝ)}) = Set.univ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact exists_nat_ge (f x)
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop fun m n hmn x hx ↦
        Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hx).trans (Nat.cast_le.mpr hmn))
    rw [measure_univ] at htend
    obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists
    refine ⟨n, (h01 n).resolve_left fun h0 ↦ ?_⟩
    rw [h0] at hn
    exact absurd hn (by norm_num)
  have hS_bdd : BddBelow S := by
    have htend : Tendsto (fun n : ℕ ↦ μ {x | f x ≤ -(n : ℝ)}) atTop (nhds (μ ∅)) := by
      have hinter : (⋂ n : ℕ, {x : D | f x ≤ -(n : ℝ)}) = ∅ := by
        ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_forall, not_le]
        obtain ⟨n, hn⟩ := exists_nat_gt (-f x)
        exact ⟨n, by linarith⟩
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hf measurableSet_Iic).nullMeasurableSet)
        (fun m n hmn x hx ↦
          Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hx).trans (neg_le_neg (Nat.cast_le.mpr hmn))))
        ⟨0, measure_ne_top μ _⟩
    rw [measure_empty] at htend
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))).exists
    refine ⟨-(n : ℝ), fun t ht ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hle : μ {x | f x ≤ t} ≤ μ {x | f x ≤ -(n : ℝ)} :=
      measure_mono fun x hx ↦
        Set.mem_ofPred_eq.mpr (le_trans (Set.mem_ofPred_eq.mp hx) hlt.le)
    rw [ht] at hle
    exact absurd (lt_of_le_of_lt hle hn) (by norm_num)
  let a : ℝ := sInf S
  refine ⟨a, ?_⟩
  have h_le : ∀ n : ℕ, ∀ᵐ x ∂μ, f x ≤ a + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, htS, hta⟩ := Real.lt_sInf_add_pos hS_ne hpos
    have h1 : μ {x | f x ≤ a + 1 / ((n : ℝ) + 1)} = 1 := by
      have hle : (1 : ℝ≥0∞) ≤ μ {x | f x ≤ a + 1 / ((n : ℝ) + 1)} := by
        rw [← htS]
        exact measure_mono fun x hx ↦
          Set.mem_ofPred_eq.mpr (le_trans (Set.mem_ofPred_eq.mp hx) hta.le)
      exact le_antisymm prob_le_one hle
    rw [ae_iff]
    have hcompl : {x : D | ¬ f x ≤ a + 1 / ((n : ℝ) + 1)} =
        {x : D | f x ≤ a + 1 / ((n : ℝ) + 1)}ᶜ := rfl
    have hmeas_set : MeasurableSet {x : D | f x ≤ a + 1 / ((n : ℝ) + 1)} :=
      hf measurableSet_Iic
    rw [hcompl, prob_compl_eq_one_sub hmeas_set, h1, tsub_self]
  have h_gt : ∀ n : ℕ, ∀ᵐ x ∂μ, a - 1 / ((n : ℝ) + 1) < f x := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : a - 1 / ((n : ℝ) + 1) ∉ S := fun hmem ↦
      not_lt.mpr (csInf_le hS_bdd hmem) (by linarith)
    have h0 : μ {x | f x ≤ a - 1 / ((n : ℝ) + 1)} = 0 := (h01 _).resolve_right hnot
    rw [ae_iff]
    simpa [not_lt] using h0
  filter_upwards [ae_all_iff.mpr h_le, ae_all_iff.mpr h_gt] with x hle hgt
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [hle n]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [hgt n]

private lemma measurable_prodMk_const_left (Y : KAlgFactor) (y : D) :
    @Measurable D (D × D) borelD (Y.m.prod borelD) (fun x : D ↦ (y, x)) :=
  @Measurable.prodMk D borelD D D Y.m borelD _ _ measurable_const measurable_id

private lemma measurable_diag_factor (Y : KAlgFactor) :
    @Measurable D (D × D) borelD (Y.m.prod borelD) (fun x : D ↦ (x, x)) :=
  @Measurable.prodMk D borelD D D Y.m borelD _ _ (measurable_id'' Y.le) measurable_id

private lemma measurable_lintegral_condExpKernel_prod {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {F : D × D → ℝ≥0∞}
    (hF : @Measurable (D × D) ℝ≥0∞ (Y.m.prod borelD) _ F) :
    @Measurable D ℝ≥0∞ Y.m _
      (fun y ↦ ∫⁻ x, F (y, x) ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y)) := by
  let _ : MeasurableSpace D := Y.m
  exact Measurable.lintegral_kernel_prod_right'
    (κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m) hF

/-- Disintegration / diagonal pull-out identity for `condExpKernel μ Y.m`:
for any `(Y.m × borelD)`-measurable `F : D × D → ℝ≥0∞`,
`∫⁻ y, ∫⁻ x, F (y, x) ∂(condExpKernel μ Y.m y) ∂μ = ∫⁻ x, F (x, x) ∂μ`. -/
private lemma lintegral_condExpKernel_diag {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {F : D × D → ℝ≥0∞}
    (hF : @Measurable (D × D) ℝ≥0∞ (Y.m.prod borelD) _ F) :
    ∫⁻ y, ∫⁻ x, F (y, x) ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y) ∂μ =
      ∫⁻ x, F (x, x) ∂μ := by
  let κ : @ProbabilityTheory.Kernel D D Y.m borelD :=
    @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have hset : ∀ S : Set (D × D), @MeasurableSet (D × D) (Y.m.prod borelD) S →
      ∫⁻ y, ∫⁻ x, S.indicator 1 (y, x) ∂(κ y) ∂μ = ∫⁻ x, S.indicator 1 (x, x) ∂μ := by
    intro S hS
    let C : Set (Set (D × D)) :=
      Set.image2 (· ×ˢ ·) {A : Set D | MeasurableSet[Y.m] A}
        {B : Set D | MeasurableSet[borelD] B}
    have hprod_eq : Y.m.prod borelD = MeasurableSpace.generateFrom C := by
      have h1 : Y.m = MeasurableSpace.generateFrom {A : Set D | MeasurableSet[Y.m] A} :=
        (@MeasurableSpace.generateFrom_measurableSet D Y.m).symm
      have h2 : borelD = MeasurableSpace.generateFrom {B : Set D | MeasurableSet[borelD] B} :=
        (@MeasurableSpace.generateFrom_measurableSet D borelD).symm
      have h3 := @generateFrom_prod_eq D D
        {A : Set D | MeasurableSet[Y.m] A} {B : Set D | MeasurableSet[borelD] B}
        ⟨fun _ ↦ Set.univ, fun _ ↦ @MeasurableSet.univ D Y.m, Set.iUnion_const _⟩
        ⟨fun _ ↦ Set.univ, fun _ ↦ @MeasurableSet.univ D borelD, Set.iUnion_const _⟩
      rw [← h1, ← h2] at h3
      exact h3
    have hpi : IsPiSystem C := by
      rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
      exact ⟨A₁ ∩ A₂, @MeasurableSet.inter D Y.m A₁ A₂ hA₁ hA₂,
        B₁ ∩ B₂, @MeasurableSet.inter D borelD B₁ B₂ hB₁ hB₂, Set.prod_inter_prod.symm⟩
    refine @MeasurableSpace.induction_on_inter (D × D) (Y.m.prod borelD)
      (fun S _ ↦ ∫⁻ y, ∫⁻ x, S.indicator 1 (y, x) ∂(κ y) ∂μ = ∫⁻ x, S.indicator 1 (x, x) ∂μ)
      C hprod_eq hpi ?_ ?_ ?_ ?_ S hS
    · simp
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      have hAm : MeasurableSet[Y.m] A := hA
      have hBm : MeasurableSet[borelD] B := hB
      have hind_lhs : ∀ y x, (A ×ˢ B).indicator (1 : D × D → ℝ≥0∞) (y, x) =
          A.indicator 1 y * B.indicator 1 x := by
        intro y x
        by_cases hy : y ∈ A <;> by_cases hx : x ∈ B <;> simp [hy, hx]
      have hind_rhs : ∀ x, (A ×ˢ B).indicator (1 : D × D → ℝ≥0∞) (x, x) =
          (A ∩ B).indicator 1 x := by
        intro x
        by_cases hx : x ∈ A ∩ B
        · simp [hx.1, hx.2]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
          exact hx
      simp_rw [hind_rhs, hind_lhs]
      have h_in : ∀ y, ∫⁻ x, A.indicator 1 y * B.indicator 1 x ∂(κ y) =
          A.indicator (fun y ↦ κ y B) y := by
        intro y
        change ∫⁻ x, A.indicator 1 y * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(κ y) = _
        rw [lintegral_const_mul _ (measurable_const.indicator hBm),
          lintegral_indicator hBm, setLIntegral_one]
        by_cases hy : y ∈ A <;> simp [hy]
      simp_rw [h_in]
      rw [lintegral_indicator (Y.le _ hAm), lintegral_indicator ((Y.le _ hAm).inter hBm)]
      simp only [Pi.one_apply, setLIntegral_one]
      have hint : Integrable (B.indicator (fun _ : D ↦ (1 : ℝ))) μ :=
        (integrable_indicator_iff hBm).mpr integrableOn_const
      have hcond_ae := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel (m := Y.m) Y.le hint
      have hcond : ∫ y in A, ∫ x, B.indicator (fun _ : D ↦ (1 : ℝ)) x ∂(κ y) ∂μ =
          ∫ x in A, B.indicator (fun _ : D ↦ (1 : ℝ)) x ∂μ := by
        rw [← setIntegral_condExp Y.le hint hAm]
        exact (setIntegral_congr_ae (Y.le _ hAm) (hcond_ae.mono fun y hy _ ↦ hy)).symm
      have h_eq1 : ∀ y, ∫ x, B.indicator (fun _ : D ↦ (1 : ℝ)) x ∂(κ y) = (κ y B).toReal := by
        intro y
        rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      simp_rw [h_eq1] at hcond
      have h_lhs_r : ∫ y in A, (κ y B).toReal ∂μ = (∫⁻ y in A, κ y B ∂μ).toReal := by
        have hmeas : Measurable (fun y ↦ κ y B) := (κ.measurable_coe hBm).mono Y.le le_rfl
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
          hmeas.ennreal_toReal.aestronglyMeasurable]
        have h_ae : ∀ y, ENNReal.ofReal (κ y B).toReal = κ y B := fun y ↦
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
        simp_rw [h_ae]
      have h_rhs_r : ∫ x in A, B.indicator (fun _ : D ↦ (1 : ℝ)) x ∂μ = (μ (A ∩ B)).toReal := by
        rw [setIntegral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      rw [h_lhs_r, h_rhs_r] at hcond
      have hne_lhs : ∫⁻ y in A, κ y B ∂μ ≠ ⊤ := by
        refine ne_top_of_le_ne_top (measure_ne_top μ A) ?_
        calc ∫⁻ y in A, κ y B ∂μ ≤ ∫⁻ _ in A, 1 ∂μ := lintegral_mono fun y ↦ prob_le_one
          _ = μ A := by simp
      exact (ENNReal.toReal_eq_toReal_iff' hne_lhs (measure_ne_top μ _)).mp hcond
    · intro S hS ih
      have hSc : @MeasurableSet (D × D) (Y.m.prod borelD) Sᶜ := hS.compl
      have hF_S : @Measurable (D × D) ℝ≥0∞ (Y.m.prod borelD) _ (S.indicator 1) :=
        Measurable.indicator (m := Y.m.prod borelD) measurable_const hS
      have hF_Sc : @Measurable (D × D) ℝ≥0∞ (Y.m.prod borelD) _ (Sᶜ.indicator 1) :=
        Measurable.indicator (m := Y.m.prod borelD) measurable_const hSc
      have hcompl_ind : ∀ p : D × D, Sᶜ.indicator (1 : D × D → ℝ≥0∞) p +
          S.indicator (1 : D × D → ℝ≥0∞) p = 1 := by
        intro p; by_cases hp : p ∈ S <;> simp [hp]
      have h_add_lhs : (∫⁻ y, ∫⁻ x, Sᶜ.indicator 1 (y, x) ∂(κ y) ∂μ) +
          (∫⁻ y, ∫⁻ x, S.indicator 1 (y, x) ∂(κ y) ∂μ) = 1 := by
        have hmeas_c : Measurable (fun y ↦ ∫⁻ x, Sᶜ.indicator 1 (y, x) ∂(κ y)) :=
          (measurable_lintegral_condExpKernel_prod Y hF_Sc).mono Y.le le_rfl
        rw [← lintegral_add_left hmeas_c]
        have hinner : ∀ y, (∫⁻ x, Sᶜ.indicator 1 (y, x) ∂(κ y)) +
            (∫⁻ x, S.indicator 1 (y, x) ∂(κ y)) = 1 := by
          intro y
          have hm1 : Measurable (fun x ↦ Sᶜ.indicator (1 : D × D → ℝ≥0∞) (y, x)) :=
            hF_Sc.comp (measurable_prodMk_const_left Y y)
          rw [← lintegral_add_left hm1]
          simp_rw [hcompl_ind]
          simp
        simp_rw [hinner]
        simp
      have h_add_rhs : (∫⁻ x, Sᶜ.indicator 1 (x, x) ∂μ) + (∫⁻ x, S.indicator 1 (x, x) ∂μ) = 1 := by
        have hmeas_cd : Measurable (fun x : D ↦ Sᶜ.indicator (1 : D × D → ℝ≥0∞) (x, x)) :=
          hF_Sc.comp (measurable_diag_factor Y)
        rw [← lintegral_add_left hmeas_cd]
        simp_rw [hcompl_ind]
        simp
      have hfin : ∫⁻ x, S.indicator 1 (x, x) ∂μ ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        calc ∫⁻ x, S.indicator 1 (x, x) ∂μ ≤ ∫⁻ _ : D, 1 ∂μ :=
              lintegral_mono fun x ↦ Set.indicator_le_self S (1 : D × D → ℝ≥0∞) (x, x)
          _ = 1 := by simp
      rw [ih] at h_add_lhs
      exact (ENNReal.add_left_inj hfin).mp (h_add_lhs.trans h_add_rhs.symm)
    · intro f hdisj hf ih
      have h_ind : ∀ p : D × D, (⋃ n, f n).indicator (1 : D × D → ℝ≥0∞) p =
          ∑' n, (f n).indicator 1 p := by
        intro p
        by_cases hp : p ∈ ⋃ n, f n
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
          rw [Set.indicator_of_mem hp, Pi.one_apply, tsum_eq_single n]
          · simp [hn]
          · intro m hmn
            have hnot : p ∉ f m := fun hm ↦ Set.disjoint_left.mp (hdisj hmn) hm hn
            simp [hnot]
        · rw [Set.indicator_of_notMem hp]
          symm
          refine ENNReal.tsum_eq_zero.mpr fun n ↦ ?_
          have hnot : p ∉ f n := fun hn ↦ hp (Set.mem_iUnion.mpr ⟨n, hn⟩)
          simp [hnot]
      simp_rw [h_ind]
      have hFf : ∀ n, @Measurable (D × D) ℝ≥0∞ (Y.m.prod borelD) _ ((f n).indicator 1) := fun n ↦
        Measurable.indicator (m := Y.m.prod borelD) measurable_const (hf n)
      have hmeas_in : ∀ n, Measurable (fun y ↦ ∫⁻ x, (f n).indicator 1 (y, x) ∂(κ y)) := fun n ↦
        (measurable_lintegral_condExpKernel_prod Y (hFf n)).mono Y.le le_rfl
      have hmeas_in2 : ∀ y n, Measurable (fun x ↦ (f n).indicator (1 : D × D → ℝ≥0∞) (y, x)) :=
        fun y n ↦ (hFf n).comp (measurable_prodMk_const_left Y y)
      have hmeas_diag : ∀ n, Measurable (fun x : D ↦ (f n).indicator (1 : D × D → ℝ≥0∞) (x, x)) :=
        fun n ↦ (hFf n).comp (measurable_diag_factor Y)
      simp_rw [fun y ↦ lintegral_tsum (fun n ↦ (hmeas_in2 y n).aemeasurable)]
      rw [lintegral_tsum (fun n ↦ (hmeas_in n).aemeasurable),
        lintegral_tsum (fun n ↦ (hmeas_diag n).aemeasurable)]
      exact tsum_congr ih
  -- Extend from indicator functions to arbitrary `(Y.m.prod borelD)`-measurable `F` via `eapprox`
  let mProd : MeasurableSpace (D × D) := Y.m.prod borelD
  let s : ℕ → @SimpleFunc (D × D) mProd ℝ≥0∞ := @SimpleFunc.eapprox (D × D) mProd F
  have hs_meas : ∀ n, @Measurable (D × D) ℝ≥0∞ mProd _ (s n) := fun n ↦
    @SimpleFunc.measurable (D × D) ℝ≥0∞ mProd _ (s n)
  have hs_eq : ∀ n, ∫⁻ y, ∫⁻ x, s n (y, x) ∂(κ y) ∂μ = ∫⁻ x, s n (x, x) ∂μ := by
    intro n
    let g := s n
    have hg_eq : ∀ p : D × D, g p = ∑ c ∈ g.range, c * (g ⁻¹' {c}).indicator 1 p := by
      intro p
      rw [Finset.sum_eq_single (g p)]
      · simp
      · intro c _ hc
        have hnot : p ∉ g ⁻¹' {c} := fun h ↦ hc h.symm
        simp [hnot]
      · intro hnot
        exact absurd (@SimpleFunc.mem_range_self (D × D) ℝ≥0∞ mProd g p) hnot
    have hg_pre : ∀ c, @MeasurableSet (D × D) mProd (g ⁻¹' {c}) := fun c ↦
      @SimpleFunc.measurableSet_fiber (D × D) ℝ≥0∞ mProd g c
    have hg_ind : ∀ c, @Measurable (D × D) ℝ≥0∞ mProd _ ((g ⁻¹' {c}).indicator 1) := fun c ↦
      Measurable.indicator (m := mProd) measurable_const (hg_pre c)
    simp_rw [show ∀ p, s n p = ∑ c ∈ g.range, c * (g ⁻¹' {c}).indicator 1 p from hg_eq]
    have h_in : ∀ y, ∫⁻ x, ∑ c ∈ g.range, c * (g ⁻¹' {c}).indicator 1 (y, x) ∂(κ y) =
        ∑ c ∈ g.range, c * ∫⁻ x, (g ⁻¹' {c}).indicator 1 (y, x) ∂(κ y) := by
      intro y
      rw [lintegral_finsetSum g.range (f := fun c x ↦ c * (g ⁻¹' {c}).indicator 1 (y, x))
        fun c _ ↦ ((hg_ind c).comp (measurable_prodMk_const_left Y y)).const_mul c]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact lintegral_const_mul c ((hg_ind c).comp (measurable_prodMk_const_left Y y))
    simp_rw [h_in]
    rw [lintegral_finsetSum g.range (f := fun c y ↦ c * ∫⁻ x, (g ⁻¹' {c}).indicator 1 (y, x) ∂(κ y))
        fun c _ ↦ ((measurable_lintegral_condExpKernel_prod Y (hg_ind c)).mono Y.le le_rfl).const_mul c,
      lintegral_finsetSum g.range (f := fun c x ↦ c * (g ⁻¹' {c}).indicator 1 (x, x))
        fun c _ ↦ ((hg_ind c).comp (measurable_diag_factor Y)).const_mul c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lintegral_const_mul c ((measurable_lintegral_condExpKernel_prod Y (hg_ind c)).mono
      Y.le le_rfl),
      lintegral_const_mul c (f := fun x ↦ (g ⁻¹' {c}).indicator 1 (x, x))
        ((hg_ind c).comp (measurable_diag_factor Y)),
      hset _ (hg_pre c)]
  have hsup : ∀ p : D × D, ⨆ n, s n p = F p := fun p ↦
    @SimpleFunc.iSup_eapprox_apply (D × D) (Y.m.prod borelD) F hF p
  have hmono : Monotone s := @SimpleFunc.monotone_eapprox (D × D) (Y.m.prod borelD) F
  have hlhs : ∫⁻ y, ∫⁻ x, F (y, x) ∂(κ y) ∂μ = ⨆ n, ∫⁻ y, ∫⁻ x, s n (y, x) ∂(κ y) ∂μ := by
    simp_rw [← hsup]
    have h_in : ∀ y, ∫⁻ x, ⨆ n, s n (y, x) ∂(κ y) = ⨆ n, ∫⁻ x, s n (y, x) ∂(κ y) := by
      intro y
      refine lintegral_iSup (fun n ↦ (hs_meas n).comp (measurable_prodMk_const_left Y y))
        (fun m n hmn x ↦ hmono hmn (y, x))
    simp_rw [h_in]
    refine lintegral_iSup
      (fun n ↦ (measurable_lintegral_condExpKernel_prod Y (hs_meas n)).mono Y.le le_rfl)
      (fun m n hmn y ↦ lintegral_mono fun x ↦ hmono hmn (y, x))
  have hrhs : ∫⁻ x, F (x, x) ∂μ = ⨆ n, ∫⁻ x, s n (x, x) ∂μ := by
    simp_rw [← hsup]
    refine lintegral_iSup (fun n ↦ (hs_meas n).comp (measurable_diag_factor Y))
      (fun m n hmn x ↦ hmono hmn (x, x))
  rw [hlhs, hrhs]
  exact iSup_congr hs_eq

/-- Almost-everywhere diagonal pull-out for `(Y.m × borelD)`-measurable predicates. -/
private lemma ae_condExpKernel_diag_iff {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {S : Set (D × D)} (hS : @MeasurableSet (D × D) (Y.m.prod borelD) S) :
    (∀ᵐ y ∂μ, ∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y), (y, x) ∈ S) ↔
      (∀ᵐ x ∂μ, (x, x) ∈ S) := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have hF : @Measurable (D × D) ℝ≥0∞ (Y.m.prod borelD) _ (Sᶜ.indicator 1) :=
    Measurable.indicator (m := Y.m.prod borelD) measurable_const hS.compl
  have heq := lintegral_condExpKernel_diag (μ := μ) Y hF
  have hmeas_out : Measurable (fun y ↦ ∫⁻ x, Sᶜ.indicator 1 (y, x) ∂(κ y)) :=
    (measurable_lintegral_condExpKernel_prod Y hF).mono Y.le le_rfl
  have hmeas_diag : Measurable (fun x : D ↦ Sᶜ.indicator (1 : D × D → ℝ≥0∞) (x, x)) :=
    hF.comp (measurable_diag_factor Y)
  have hlhs_iff : (∀ᵐ y ∂μ, ∀ᵐ x ∂(κ y), (y, x) ∈ S) ↔
      ∫⁻ y, ∫⁻ x, Sᶜ.indicator 1 (y, x) ∂(κ y) ∂μ = 0 := by
    rw [lintegral_eq_zero_iff hmeas_out]
    refine Filter.eventually_congr (ae_of_all _ fun y ↦ ?_)
    have hmy : Measurable (fun x ↦ Sᶜ.indicator (1 : D × D → ℝ≥0∞) (y, x)) :=
      hF.comp (measurable_prodMk_const_left Y y)
    dsimp only
    change (∀ᵐ x ∂κ y, (y, x) ∈ S) ↔ (∫⁻ x, Sᶜ.indicator 1 (y, x) ∂κ y) = 0
    rw [lintegral_eq_zero_iff (μ := κ y) hmy]
    refine Filter.eventually_congr (ae_of_all _ fun x ↦ ?_)
    by_cases h : (y, x) ∈ S <;> simp [h]
  have hrhs_iff : (∀ᵐ x ∂μ, (x, x) ∈ S) ↔ ∫⁻ x, Sᶜ.indicator 1 (x, x) ∂μ = 0 := by
    rw [lintegral_eq_zero_iff hmeas_diag]
    refine Filter.eventually_congr (ae_of_all _ fun x ↦ ?_)
    by_cases h : (x, x) ∈ S <;> simp [h]
  rw [hlhs_iff, hrhs_iff, heq]

/-- Bochner integral diagonal pull-out for bounded nonnegative `(Y.m × borelD)`-measurable
functions. -/
private lemma integral_condExpKernel_diag_nonneg {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {F : D × D → ℝ}
    (hF : @Measurable (D × D) ℝ (Y.m.prod borelD) _ F)
    (hF_nn : ∀ p, 0 ≤ F p) {C : ℝ} (hF_bd : ∀ p, F p ≤ C) :
    ∫ y, (∫ x, F (y, x) ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y)) ∂μ =
      ∫ x, F (x, x) ∂μ := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have hFe : @Measurable (D × D) ℝ≥0∞ (Y.m.prod borelD) _ (fun p ↦ ENNReal.ofReal (F p)) :=
    ENNReal.measurable_ofReal.comp hF
  have h1 : ∀ y, ∫ x, F (y, x) ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y) =
      (∫⁻ x, ENNReal.ofReal (F (y, x)) ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y)).toReal := by
    intro y
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ hF_nn (y, x))
      (hF.comp (measurable_prodMk_const_left Y y)).aestronglyMeasurable
  have h2 : ∫ x, F (x, x) ∂μ = (∫⁻ x, ENNReal.ofReal (F (x, x)) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ hF_nn (x, x))
      (hF.comp (measurable_diag_factor Y)).aestronglyMeasurable
  have h3 : ∫ y, (∫⁻ x, ENNReal.ofReal (F (y, x)) ∂(κ y)).toReal ∂μ =
      (∫⁻ y, ∫⁻ x, ENNReal.ofReal (F (y, x)) ∂(κ y) ∂μ).toReal := by
    have hmeas_out : Measurable (fun y ↦ ∫⁻ x, ENNReal.ofReal (F (y, x)) ∂(κ y)) :=
      (measurable_lintegral_condExpKernel_prod Y hFe).mono Y.le le_rfl
    have hfin : ∀ y, ∫⁻ x, ENNReal.ofReal (F (y, x)) ∂(κ y) ≠ ⊤ := fun y ↦ by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max C 0)) ?_
      calc ∫⁻ x, ENNReal.ofReal (F (y, x)) ∂(κ y)
          ≤ ∫⁻ _ : D, ENNReal.ofReal (max C 0) ∂(κ y) :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ((hF_bd (y, x)).trans (le_max_left _ _))
        _ = ENNReal.ofReal (max C 0) := by simp
    have h_ae : ∀ y, ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (F (y, x)) ∂(κ y)).toReal) =
        ∫⁻ x, ENNReal.ofReal (F (y, x)) ∂(κ y) := fun y ↦ ENNReal.ofReal_toReal (hfin y)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      hmeas_out.ennreal_toReal.aestronglyMeasurable]
    simp_rw [h_ae]
  simp_rw [h1]
  rw [h3, lintegral_condExpKernel_diag Y hFe, ← h2]

/-- For `μ`-a.e. `y`, `condExpKernel μ Y.m x = condExpKernel μ Y.m y` for
`(condExpKernel μ Y.m y)`-a.e. `x`. -/
private lemma condExpKernel_self_ae {μ : Measure D} [IsProbabilityMeasure μ] (Y : KAlgFactor) :
    ∀ᵐ y ∂μ, ∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y),
      @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m x =
        @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have h_each : ∀ a : EAlg, ∀ᵐ y ∂μ, ∀ᵐ x ∂(κ y),
      ∫ z, ψ a z ∂(κ x) = ∫ z, ψ a z ∂(κ y) := by
    intro a
    let g : D → ℂ := fun y ↦ ∫ z, ψ a z ∂(κ y)
    have hg_meas : @Measurable D ℂ Y.m _ g :=
      (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
        ((ψ a).continuous.stronglyMeasurable.comp_measurable measurable_snd)).measurable
    let S : Set (D × D) := {p : D × D | g p.2 = g p.1}
    have hS : @MeasurableSet (D × D) (Y.m.prod borelD) S := by
      have hm1 : @Measurable (D × D) ℂ (Y.m.prod borelD) _ (fun p ↦ g p.1) :=
        hg_meas.comp (@measurable_fst D D Y.m borelD)
      have hm2 : @Measurable (D × D) ℂ (Y.m.prod borelD) _ (fun p ↦ g p.2) :=
        (hg_meas.mono Y.le le_rfl).comp (@measurable_snd D D Y.m borelD)
      exact measurableSet_eq_fun hm2 hm1
    exact (ae_condExpKernel_diag_iff Y hS).mpr (ae_of_all _ fun _ ↦ rfl)
  filter_upwards [ae_all_iff.mpr h_each] with y hy
  filter_upwards [ae_all_iff.mpr hy] with x hx
  exact measure_ext_psi _ _ hx

/-- Tower / composition rule for conditional expectation kernels when `W.m ≤ Y.m`:
for `μ`-a.e. `w`, `(condExpKernel μ Y.m).comap id _ ∘ₘ (condExpKernel μ W.m w) = condExpKernel μ W.m w`. -/
private lemma condExpKernel_comp_condExpKernel_ae {μ : Measure D} [IsProbabilityMeasure μ]
    {W Y : KAlgFactor} (hWY : W.m ≤ Y.m) :
    ∀ᵐ w ∂μ,
      ((@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m).comap id (measurable_id'' Y.le)) ∘ₘ
        (@ProbabilityTheory.condExpKernel D borelD _ μ _ W.m w) =
      @ProbabilityTheory.condExpKernel D borelD _ μ _ W.m w := by
  let κY := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let κW := @ProbabilityTheory.condExpKernel D borelD _ μ _ W.m
  let κY' : @ProbabilityTheory.Kernel D D borelD borelD := κY.comap id (measurable_id'' Y.le)
  have h_each : ∀ a : EAlg, ∀ᵐ w ∂μ,
      ∫ x, ψ a x ∂(κY' ∘ₘ κW w) = ∫ x, ψ a x ∂(κW w) := by
    intro a
    have hψ_int : Integrable (ψ a) μ :=
      (ψ a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hψ_int
    have h2 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel W.le hψ_int
    have h3 : μ[μ[ψ a | Y.m] | W.m] =ᵐ[μ] μ[ψ a | W.m] :=
      condExp_condExp_of_le hWY Y.le
    have h4 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel W.le
      (integrable_condExp (m := Y.m) (μ := μ) (f := ψ a))
    have h5 : ∀ᵐ w ∂μ, ∀ᵐ y ∂(κW w), (μ[ψ a | Y.m]) y = ∫ x, ψ a x ∂(κY y) := by
      have hmeas_lhs : Measurable (μ[ψ a | Y.m]) :=
        (stronglyMeasurable_condExp.mono Y.le).measurable
      have hmeas_rhs : Measurable (fun y ↦ ∫ x, ψ a x ∂(κY y)) :=
        ((StronglyMeasurable.integral_kernel_prod_right' (κ := κY)
          ((ψ a).continuous.stronglyMeasurable.comp_measurable measurable_snd)).mono Y.le).measurable
      let S : Set (D × D) := {p : D × D | (μ[ψ a | Y.m]) p.2 = ∫ x, ψ a x ∂(κY p.2)}
      have hS : @MeasurableSet (D × D) (W.m.prod borelD) S :=
        measurableSet_eq_fun (hmeas_lhs.comp (@measurable_snd D D W.m borelD))
          (hmeas_rhs.comp (@measurable_snd D D W.m borelD))
      exact (ae_condExpKernel_diag_iff W hS).mpr h1
    filter_upwards [h2, h3, h4, h5] with w hw2 hw3 hw4 hw5
    have h_int_comp : Integrable (ψ a) (κY' ∘ₘ κW w) :=
      (ψ a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Measure.comp_eq_comp_const_apply] at h_int_comp ⊢
    rw [ProbabilityTheory.Kernel.integral_comp h_int_comp]
    simp only [ProbabilityTheory.Kernel.const_apply]
    have h_eq_in : (fun y ↦ ∫ x, ψ a x ∂(κY' y)) = fun y ↦ ∫ x, ψ a x ∂(κY y) := by
      ext y; simp [κY']
    rw [h_eq_in, ← integral_congr_ae hw5, ← hw4, hw3, hw2]
  filter_upwards [ae_all_iff.mpr h_each] with w hw
  exact measure_ext_psi _ _ hw

/-! ### 2. Power-sum uniqueness and stability on `Circle` -/

private noncomputable def revPoly {n : ℕ} (u : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (1 - Polynomial.C (u i) * Polynomial.X)

private lemma revPoly_natDegree_le {n : ℕ} (u : Fin n → ℂ) :
    (revPoly u).natDegree ≤ n := by
  unfold revPoly
  calc (∏ i : Fin n, (1 - Polynomial.C (u i) * Polynomial.X)).natDegree
      ≤ ∑ i : Fin n, (1 - Polynomial.C (u i) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin n, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    _ = n := by simp

private lemma revPoly_coeff_zero {n : ℕ} (u : Fin n → ℂ) :
    (revPoly u).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [revPoly, Polynomial.eval_prod]

private lemma revPoly_derivative_add_coeff_eq_zero {n : ℕ} (u : Fin n → ℂ)
    {k : ℕ} (hk : k < n) :
    ((revPoly u) * (∑ j ∈ Finset.range n,
      Polynomial.C (∑ i : Fin n, u i ^ (j + 1)) * Polynomial.X ^ j) +
      Polynomial.derivative (revPoly u)).coeff k = 0 := by
  let f : Fin n → Polynomial ℂ := fun i ↦ 1 - Polynomial.C (u i) * Polynomial.X
  have hderiv : Polynomial.derivative (revPoly u) =
      ∑ i : Fin n, (-Polynomial.C (u i)) * (∏ j ∈ Finset.univ.erase i, f j) := by
    change Polynomial.derivative (∏ i : Fin n, f i) = _
    rw [Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdi : Polynomial.derivative (f i) = -Polynomial.C (u i) := by
      simp [f]
    rw [hdi, mul_comm]
  have hmul : (revPoly u) * (∑ j ∈ Finset.range n,
      Polynomial.C (∑ i : Fin n, u i ^ (j + 1)) * Polynomial.X ^ j) =
      ∑ i : Fin n, (f i * ∑ j ∈ Finset.range n, Polynomial.C (u i ^ (j + 1)) * Polynomial.X ^ j) *
        (∏ j ∈ Finset.univ.erase i, f j) := by
    have hsum : (∑ j ∈ Finset.range n,
        Polynomial.C (∑ i : Fin n, u i ^ (j + 1)) * Polynomial.X ^ j) =
        ∑ i : Fin n, ∑ j ∈ Finset.range n, Polynomial.C (u i ^ (j + 1)) * Polynomial.X ^ j := by
      simp_rw [map_sum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod : revPoly u = f i * ∏ j ∈ Finset.univ.erase i, f j := by
      simpa [revPoly, f] using (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
    rw [hprod, mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, f j) _, ← mul_assoc]
  rw [hmul, hderiv, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin n,
      (f i * ∑ j ∈ Finset.range n, Polynomial.C (u i ^ (j + 1)) * Polynomial.X ^ j) *
        (∏ j ∈ Finset.univ.erase i, f j) +
      (-Polynomial.C (u i)) * (∏ j ∈ Finset.univ.erase i, f j) =
      (-Polynomial.C (u i ^ (n + 1)) * (∏ j ∈ Finset.univ.erase i, f j)) * Polynomial.X ^ n := by
    intro i
    have htel : f i * (∑ j ∈ Finset.range n, Polynomial.C (u i ^ (j + 1)) * Polynomial.X ^ j) -
        Polynomial.C (u i) = -Polynomial.C (u i ^ (n + 1)) * Polynomial.X ^ n := by
      have htel_aux : ∀ (a : ℂ) (m : ℕ),
          (1 - Polynomial.C a * Polynomial.X) *
            (∑ j ∈ Finset.range m, Polynomial.C (a ^ (j + 1)) * Polynomial.X ^ j) -
            Polynomial.C a = -Polynomial.C (a ^ (m + 1)) * Polynomial.X ^ m := by
        intro a m
        have h1 : (1 - Polynomial.C a * Polynomial.X) *
            (∑ j ∈ Finset.range m, Polynomial.C (a ^ (j + 1)) * Polynomial.X ^ j) =
            (∑ j ∈ Finset.range m, Polynomial.C (a ^ (j + 1)) * Polynomial.X ^ j) -
            (∑ j ∈ Finset.range m, Polynomial.C (a ^ (j + 2)) * Polynomial.X ^ (j + 1)) := by
          rw [sub_mul, one_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, mul_left_comm Polynomial.X, ← mul_assoc, ← Polynomial.C_mul,
            ← pow_succ', ← pow_succ']
        rw [h1]
        clear h1
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hstep : (∑ j ∈ Finset.range m, Polynomial.C (a ^ (j + 1)) * Polynomial.X ^ j +
                Polynomial.C (a ^ (m + 1)) * Polynomial.X ^ m) -
              (∑ j ∈ Finset.range m, Polynomial.C (a ^ (j + 2)) * Polynomial.X ^ (j + 1) +
                Polynomial.C (a ^ (m + 2)) * Polynomial.X ^ (m + 1)) - Polynomial.C a =
              ((∑ j ∈ Finset.range m, Polynomial.C (a ^ (j + 1)) * Polynomial.X ^ j) -
                (∑ j ∈ Finset.range m, Polynomial.C (a ^ (j + 2)) * Polynomial.X ^ (j + 1)) -
                Polynomial.C a) +
              Polynomial.C (a ^ (m + 1)) * Polynomial.X ^ m -
              Polynomial.C (a ^ (m + 2)) * Polynomial.X ^ (m + 1) := by ring
          rw [hstep, ihm]
          ring
      exact htel_aux (u i) n
    calc (f i * ∑ j ∈ Finset.range n, Polynomial.C (u i ^ (j + 1)) * Polynomial.X ^ j) *
          (∏ j ∈ Finset.univ.erase i, f j) +
          (-Polynomial.C (u i)) * (∏ j ∈ Finset.univ.erase i, f j)
        = (f i * ∑ j ∈ Finset.range n, Polynomial.C (u i ^ (j + 1)) * Polynomial.X ^ j -
            Polynomial.C (u i)) * (∏ j ∈ Finset.univ.erase i, f j) := by ring
      _ = (-Polynomial.C (u i ^ (n + 1)) * Polynomial.X ^ n) *
            (∏ j ∈ Finset.univ.erase i, f j) := by rw [htel]
      _ = (-Polynomial.C (u i ^ (n + 1)) * (∏ j ∈ Finset.univ.erase i, f j)) *
            Polynomial.X ^ n := by ring
  simp_rw [hterm, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_X_pow']
  simp [hk.not_ge]

private lemma revPoly_eq_of_sum_pow_eq {n : ℕ} {z w : Fin n → ℂ}
    (hsum : ∀ k ∈ Finset.Icc 1 n, ∑ i : Fin n, z i ^ k = ∑ i : Fin n, w i ^ k) :
    revPoly z = revPoly w := by
  let S : Polynomial ℂ := ∑ j ∈ Finset.range n,
    Polynomial.C (∑ i : Fin n, z i ^ (j + 1)) * Polynomial.X ^ j
  have hS_w : S = ∑ j ∈ Finset.range n,
      Polynomial.C (∑ i : Fin n, w i ^ (j + 1)) * Polynomial.X ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [hsum (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  have hcoeff : ∀ k : ℕ, k ≤ n → (revPoly z).coeff k = (revPoly w).coeff k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero => rw [revPoly_coeff_zero, revPoly_coeff_zero]
      | succ m =>
        have hm : m < n := by omega
        have hz := revPoly_derivative_add_coeff_eq_zero z hm
        have hw := revPoly_derivative_add_coeff_eq_zero w hm
        rw [← hS_w] at hw
        simp only [Polynomial.coeff_add, Polynomial.coeff_derivative] at hz hw
        have hmul_eq : (revPoly z * S).coeff m = (revPoly w * S).coeff m := by
          rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp1 : p.1 ≤ m := by
            have hmem : p.1 + p.2 = m := by simpa using hp
            omega
          rw [ih p.1 (by omega) (by omega)]
        have hderiv_eq : (revPoly z).coeff (m + 1) * ((m : ℂ) + 1) =
            (revPoly w).coeff (m + 1) * ((m : ℂ) + 1) := by
          linear_combination hz - hw - hmul_eq
        have hm_ne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
        exact mul_right_cancel₀ hm_ne hderiv_eq
  refine Polynomial.ext fun k ↦ ?_
  by_cases hk : k ≤ n
  · exact hcoeff k hk
  · have hkz : (revPoly z).natDegree < k := lt_of_le_of_lt (revPoly_natDegree_le z) (by omega)
    have hkw : (revPoly w).natDegree < k := lt_of_le_of_lt (revPoly_natDegree_le w) (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkz,
      Polynomial.coeff_eq_zero_of_natDegree_lt hkw]

private lemma exists_perm_of_revPoly_eq : ∀ (n : ℕ) (z w : Fin n → ℂ),
    revPoly z = revPoly w → ∃ π : Equiv.Perm (Fin n), ∀ i, z i = w (π i) := by
  intro n
  induction n with
  | zero =>
    intro z w _
    exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro z w hrev
    have hsplit : ∀ (k : ℕ) (u : Fin (k + 1) → ℂ) (i₀ : Fin (k + 1)),
        revPoly u = (1 - Polynomial.C (u i₀) * Polynomial.X) *
          revPoly (fun j : Fin k ↦ u (i₀.succAbove j)) := by
      intro k u i₀
      unfold revPoly
      rw [← Fin.prod_univ_succAbove (fun i ↦ 1 - Polynomial.C (u i) * Polynomial.X) i₀]
    have hmem : ∃ j₀ : Fin (m + 1), w j₀ = z 0 := by
      by_cases hz0 : z 0 = 0
      · have hprod0 : (revPoly w).coeff (m + 1) = 0 := by
          rw [← hrev, hsplit m z 0, hz0]
          simp only [map_zero, zero_mul, sub_zero, one_mul]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (revPoly_natDegree_le _) (Nat.lt_succ_self m))
        have hcoeff_top : ∀ u : Fin (m + 1) → ℂ,
            (revPoly u).coeff (m + 1) = (-1) ^ (m + 1) * ∏ i, u i := by
          intro u
          have hsub : ∀ k : ℕ, ∀ v : Fin k → ℂ, (revPoly v).coeff k = (-1) ^ k * ∏ i, v i := by
            intro k
            induction k with
            | zero => intro v; simp [revPoly]
            | succ k ihk =>
              intro v
              rw [hsplit k v 0]
              have hdeg : (revPoly (fun j : Fin k ↦ v (Fin.succAbove 0 j))).natDegree ≤ k :=
                revPoly_natDegree_le _
              have h1 : ((1 - Polynomial.C (v 0) * Polynomial.X) *
                  revPoly (fun j : Fin k ↦ v (Fin.succAbove 0 j))).coeff (k + 1) =
                  (-v 0) * (revPoly (fun j : Fin k ↦ v (Fin.succAbove 0 j))).coeff k := by
                rw [sub_mul, one_mul, Polynomial.coeff_sub,
                  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_succ_self k)),
                  zero_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
                ring
              have hprod : ∏ i, v i = v 0 * ∏ i, v (Fin.succAbove 0 i) :=
                (Fin.prod_univ_succAbove v 0)
              rw [h1, ihk _, hprod]
              simp [pow_succ']
              ring
          exact hsub (m + 1) u
        rw [hcoeff_top w] at hprod0
        rcases mul_eq_zero.mp hprod0 with hpow | hprod
        · exact absurd hpow (pow_ne_zero _ (by norm_num))
        · obtain ⟨j₀, _, hj₀⟩ := Finset.prod_eq_zero_iff.mp hprod
          exact ⟨j₀, hz0.symm ▸ hj₀⟩
      · have heval : (revPoly w).eval (z 0)⁻¹ = 0 := by
          rw [← hrev, hsplit m z 0, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_inv_cancel₀ hz0,
            sub_self, zero_mul]
        simp only [revPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at heval
        obtain ⟨j₀, _, hj₀⟩ := Finset.prod_eq_zero_iff.mp heval
        have hwj : w j₀ * (z 0)⁻¹ = 1 := sub_eq_zero.mp hj₀ |>.symm
        exact ⟨j₀, by calc w j₀ = (w j₀ * (z 0)⁻¹) * z 0 := by rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]
          _ = z 0 := by rw [hwj, one_mul]⟩
    obtain ⟨j₀, hj₀⟩ := hmem
    have hfac_ne : (1 - Polynomial.C (z 0) * Polynomial.X) ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) h0
      simp at this
    have hsub_eq : revPoly (fun j : Fin m ↦ z (Fin.succAbove 0 j)) =
        revPoly (fun j : Fin m ↦ w (Fin.succAbove j₀ j)) := by
      apply mul_left_cancel₀ hfac_ne
      rw [← hsplit m z 0, ← hj₀, ← hsplit m w j₀, hrev]
    obtain ⟨π₀, hπ₀⟩ := ih _ _ hsub_eq
    let f : Fin (m + 1) → Fin (m + 1) :=
      fun i ↦ if hi : i = 0 then j₀ else j₀.succAbove (π₀ (i.pred hi))
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ h
      by_cases hi₁ : i₁ = 0 <;> by_cases hi₂ : i₂ = 0
      · rw [hi₁, hi₂]
      · simp only [f, hi₁, ↓reduceDIte, hi₂] at h
        exact absurd h.symm (Fin.succAbove_ne j₀ _)
      · simp only [f, hi₁, ↓reduceDIte, hi₂] at h
        exact absurd h (Fin.succAbove_ne j₀ _)
      · simp only [f, hi₁, ↓reduceDIte, hi₂] at h
        have h1 := π₀.injective (Fin.succAbove_right_injective h)
        exact Fin.pred_inj.mp h1
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
    refine ⟨Equiv.ofBijective f hf_bij, fun i ↦ ?_⟩
    change z i = w (f i)
    by_cases hi : i = 0
    · subst hi; simp [f, hj₀]
    · simp only [f, hi, ↓reduceDIte]
      have h1 := hπ₀ (i.pred hi)
      simpa [Fin.succAbove_zero, Fin.succ_pred] using h1

private lemma exists_perm_dist_lt_of_powerSum (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s > 0, ∀ z w : Fin m → Circle,
      (∀ k : Fin m, ‖∑ i : Fin m, (z i : ℂ) ^ (k.val + 1) -
        ∑ i : Fin m, (w i : ℂ) ^ (k.val + 1)‖ < s) →
      ∃ π : Equiv.Perm (Fin m), ∀ i : Fin m, ‖(z i : ℂ) - (w (π i) : ℂ)‖ < ρ := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ p : (Fin m → Circle) × (Fin m → Circle),
      (∀ k : Fin m, ‖∑ i : Fin m, (p.1 i : ℂ) ^ (k.val + 1) -
        ∑ i : Fin m, (p.2 i : ℂ) ^ (k.val + 1)‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ π : Equiv.Perm (Fin m), ∃ i : Fin m, ρ ≤ ‖(p.1 i : ℂ) - (p.2 (π i) : ℂ)‖) := by
    intro n
    obtain ⟨z, w, h1, h2⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(z, w), h1, h2⟩
  choose p hp1 hp2 using hseq
  obtain ⟨⟨z, w⟩, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (p n))
  have hz_tend : Tendsto (fun j ↦ (p (φ j)).1) atTop (nhds z) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hw_tend : Tendsto (fun j ↦ (p (φ j)).2) atTop (nhds w) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hsum_eq : ∀ k ∈ Finset.Icc 1 m,
      ∑ i : Fin m, (z i : ℂ) ^ k = ∑ i : Fin m, (w i : ℂ) ^ k := by
    intro k hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    let kf : Fin m := ⟨k - 1, by omega⟩
    have hkf : kf.val + 1 = k := by simp [kf]; omega
    have ht_diff : Tendsto (fun j : ℕ ↦ ‖∑ i : Fin m, ((p (φ j)).1 i : ℂ) ^ k -
        ∑ i : Fin m, ((p (φ j)).2 i : ℂ) ^ k‖) atTop
        (nhds ‖∑ i : Fin m, (z i : ℂ) ^ k - ∑ i : Fin m, (w i : ℂ) ^ k‖) := by
      have h1 : Tendsto (fun j : ℕ ↦ ∑ i : Fin m, ((p (φ j)).1 i : ℂ) ^ k) atTop
          (nhds (∑ i : Fin m, (z i : ℂ) ^ k)) :=
        tendsto_finsetSum _ fun i _ ↦
          ((continuous_subtype_val.comp
            (continuous_apply i : Continuous fun u : Fin m → Circle ↦ u i)).pow
            k).continuousAt.tendsto.comp hz_tend
      have h2 : Tendsto (fun j : ℕ ↦ ∑ i : Fin m, ((p (φ j)).2 i : ℂ) ^ k) atTop
          (nhds (∑ i : Fin m, (w i : ℂ) ^ k)) :=
        tendsto_finsetSum _ fun i _ ↦
          ((continuous_subtype_val.comp
            (continuous_apply i : Continuous fun u : Fin m → Circle ↦ u i)).pow
            k).continuousAt.tendsto.comp hw_tend
      exact (h1.sub h2).norm
    have ht_zero : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((Nat.cast (φ j) : ℝ) + 1)) atTop (nhds 0) := by
      have hnat : Tendsto (fun j : ℕ ↦ (Nat.cast (φ j) : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hnat
    have hle : ‖∑ i : Fin m, (z i : ℂ) ^ k - ∑ i : Fin m, (w i : ℂ) ^ k‖ ≤ 0 :=
      le_of_tendsto_of_tendsto ht_diff ht_zero (Eventually.of_forall fun j ↦ by
        simpa [hkf] using (hp1 (φ j) kf).le)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  obtain ⟨π, hπ⟩ := exists_perm_of_revPoly_eq m _ _ (revPoly_eq_of_sum_pow_eq hsum_eq)
  have ht_all : ∀ i : Fin m, Tendsto (fun j ↦ ‖((p (φ j)).1 i : ℂ) - ((p (φ j)).2 (π i) : ℂ)‖)
      atTop (nhds 0) := by
    intro i
    have h1 : Tendsto (fun j ↦ ((p (φ j)).1 i : ℂ)) atTop (nhds (z i : ℂ)) :=
      (continuous_subtype_val.comp
        (continuous_apply i : Continuous fun u : Fin m → Circle ↦ u i)).continuousAt.tendsto.comp
        hz_tend
    have h2 : Tendsto (fun j ↦ ((p (φ j)).2 (π i) : ℂ)) atTop (nhds (w (π i) : ℂ)) :=
      (continuous_subtype_val.comp
        (continuous_apply (π i) :
          Continuous fun u : Fin m → Circle ↦ u (π i))).continuousAt.tendsto.comp hw_tend
    simpa [hπ i] using (h1.sub h2).norm
  have hev : ∀ᶠ j in atTop, ∀ i : Fin m,
      ‖((p (φ j)).1 i : ℂ) - ((p (φ j)).2 (π i) : ℂ)‖ < ρ :=
    Filter.eventually_all.mpr fun i ↦ (ht_all i).eventually (gt_mem_nhds hρ)
  obtain ⟨j, hj⟩ := hev.exists
  obtain ⟨i, hi⟩ := hp2 (φ j) π
  exact absurd (hj i) (not_lt.mpr hi)

/-! ### 3. Trigonometric moment bound on `Circle` (8) -/

private lemma exists_trig_moment_bound_aux (m : ℕ) (hm : 0 < m)
    [MeasurableSpace Circle] [BorelSpace Circle] :
    ∃ ρ > 0, ∃ (N : ℕ) (c : ℝ), 1 ≤ N ∧ 0 < c ∧
      ∀ (ω : Measure Circle), IsProbabilityMeasure ω →
        (∀ n : ℕ, 1 ≤ n → n ≤ N → ‖∫ z : Circle, (z : ℂ) ^ n ∂ω‖ < c) →
        ω {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ} < 1 / (4 * (m : ℝ≥0∞) ^ 2) := by
  let hcoe : Continuous (fun z : Circle ↦ (z : ℂ)) := continuous_subtype_val
  let hOC : OpensMeasurableSpace Circle := ⟨by rw [BorelSpace.measurable_eq (α := Circle)]⟩
  let ρ : ℝ := 1 / (100 * (m : ℝ) ^ 2)
  have hρ_pos : 0 < ρ := by positivity
  let e : ℝ → Circle := fun t ↦ Circle.exp (2 * Real.pi * t)
  have he_cont : Continuous e := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  let μ₀ : Measure Circle := Measure.map e (volume.restrict (Set.Icc (0 : ℝ) 1))
  have : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    rw [Measure.map_apply he_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num
  have hμ₀_arc : (μ₀ {z : Circle | ‖(z : ℂ) - 1‖ ≤ 5 * ρ}).toReal < 1 / (16 * (m : ℝ) ^ 2) := by
    have hS_closed : IsClosed {z : Circle | ‖(z : ℂ) - 1‖ ≤ 5 * ρ} :=
      isClosed_le (hcoe.sub continuous_const).norm continuous_const
    have hS_meas : MeasurableSet {z : Circle | ‖(z : ℂ) - 1‖ ≤ 5 * ρ} :=
      (hOC.borel_le _ (MeasurableSpace.measurableSet_generateFrom hS_closed.isOpen_compl)).of_compl
    rw [Measure.map_apply he_cont.measurable hS_meas, Measure.restrict_apply (hS_meas.preimage he_cont.measurable)]
    have hsub : (e ⁻¹' {z : Circle | ‖(z : ℂ) - 1‖ ≤ 5 * ρ} ∩ Set.Icc (0 : ℝ) 1) ⊆
        Set.Icc (0 : ℝ) (3 * ρ) ∪ Set.Icc (1 - 3 * ρ) 1 := by
      intro t ⟨htS, ht0, ht1⟩
      have hnorm : ‖Complex.exp (2 * Real.pi * t * Complex.I) - 1‖ ≤ 5 * ρ := by
        simpa [e, Circle.coe_exp, mul_assoc] using htS
      have hsin : 2 * |Real.sin (Real.pi * t)| ≤ 5 * ρ := by
        have h1 : Complex.exp (2 * Real.pi * t * Complex.I) - 1 =
            2 * Complex.I * Complex.exp (Real.pi * t * Complex.I) * Real.sin (Real.pi * t) := by
          rw [show (2 * Real.pi * t : ℂ) * Complex.I = ((2 * (Real.pi * t) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          rw [show (Real.pi * t : ℂ) * Complex.I = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
            push_cast; rfl]
          rw [Complex.exp_mul_I, Complex.exp_mul_I]
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          rw [Real.cos_two_mul', Real.sin_two_mul]
          push_cast
          ring_nf
          rw [Complex.I_sq]
          have hcs := Complex.cos_sq_add_sin_sq (↑Real.pi * ↑t)
          rw [show Complex.cos (↑Real.pi * ↑t) ^ 2 = 1 - Complex.sin (↑Real.pi * ↑t) ^ 2 from
            eq_sub_of_add_eq hcs]
          ring
        rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          show (Real.pi : ℂ) * (t : ℂ) * Complex.I = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
            push_cast; rfl,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hnorm
        exact hnorm
      by_cases ht_half : t ≤ 1 / 2
      · left
        refine ⟨ht0, ?_⟩
        have hpi : 0 ≤ Real.pi * t := by positivity
        have hpi2 : Real.pi * t ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
        have hsin_lb : 2 / Real.pi * (Real.pi * t) ≤ Real.sin (Real.pi * t) :=
          Real.mul_le_sin hpi hpi2
        have h2t : 2 * t ≤ Real.sin (Real.pi * t) := by
          have : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [Real.pi_ne_zero]
          linarith
        have habs : Real.sin (Real.pi * t) = |Real.sin (Real.pi * t)| :=
          (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpi (by linarith [Real.pi_pos]))).symm
        linarith
      · right
        refine ⟨?_, ht1⟩
        have ht_gt : 1 / 2 < t := lt_of_not_ge ht_half
        have hpi : 0 ≤ Real.pi * (1 - t) := by nlinarith [Real.pi_pos]
        have hpi2 : Real.pi * (1 - t) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
        have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * (1 - t)) := by
          rw [abs_of_nonneg hsin_nn, show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring,
            Real.sin_pi_sub]
        have hsin_lb : 2 / Real.pi * (Real.pi * (1 - t)) ≤ Real.sin (Real.pi * (1 - t)) :=
          Real.mul_le_sin hpi hpi2
        have h2t : 2 * (1 - t) ≤ Real.sin (Real.pi * (1 - t)) := by
          have : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp [Real.pi_ne_zero]
          linarith
        linarith
    have hle_m : volume (e ⁻¹' {z : Circle | ‖(z : ℂ) - 1‖ ≤ 5 * ρ} ∩ Set.Icc (0 : ℝ) 1) ≤
        ENNReal.ofReal (6 * ρ) := by
      calc volume (e ⁻¹' {z : Circle | ‖(z : ℂ) - 1‖ ≤ 5 * ρ} ∩ Set.Icc (0 : ℝ) 1)
          ≤ volume (Set.Icc (0 : ℝ) (3 * ρ) ∪ Set.Icc (1 - 3 * ρ) 1) := measure_mono hsub
        _ ≤ volume (Set.Icc (0 : ℝ) (3 * ρ)) + volume (Set.Icc (1 - 3 * ρ) 1) :=
          measure_union_le _ _
        _ = ENNReal.ofReal (3 * ρ) + ENNReal.ofReal (3 * ρ) := by
          rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel]
        _ = ENNReal.ofReal (6 * ρ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
    have htoReal : (volume (e ⁻¹' {z : Circle | ‖(z : ℂ) - 1‖ ≤ 5 * ρ} ∩ Set.Icc (0 : ℝ) 1)).toReal ≤
        6 * ρ := by
      calc (volume _).toReal ≤ (ENNReal.ofReal (6 * ρ)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_m
        _ = 6 * ρ := ENNReal.toReal_ofReal (by positivity)
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    calc (volume (e ⁻¹' {z : Circle | ‖(z : ℂ) - 1‖ ≤ 5 * ρ} ∩ Set.Icc (0 : ℝ) 1)).toReal
        ≤ 6 * ρ := htoReal
      _ = 6 / (100 * (m : ℝ) ^ 2) := by dsimp only [ρ]; ring
      _ < 1 / (16 * (m : ℝ) ^ 2) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  -- Continuous majorant φ : Circle → ℝ
  let φ : C(Circle, ℝ) := ⟨fun z ↦ max 0 (1 - max 0 (‖(z : ℂ) - 1‖ - 4 * ρ) / ρ), by
    refine Continuous.max continuous_const (continuous_const.sub ?_)
    exact (Continuous.max continuous_const ((hcoe.sub continuous_const).norm.sub
      continuous_const)).div_const ρ⟩
  have hφ_nonneg : ∀ z : Circle, 0 ≤ φ z := fun z ↦ le_max_left _ _
  have hφ_le_one : ∀ z : Circle, φ z ≤ 1 := fun z ↦ by
    simp only [φ, ContinuousMap.coe_mk]
    exact max_le zero_le_one (sub_le_self 1 (div_nonneg (le_max_left _ _) hρ_pos.le))
  have hφ_one : ∀ z : Circle, ‖(z : ℂ) - 1‖ ≤ 4 * ρ → φ z = 1 := fun z hz ↦ by
    simp only [φ, ContinuousMap.coe_mk]
    have h0 : ‖(z : ℂ) - 1‖ - 4 * ρ ≤ 0 := sub_nonpos.mpr hz
    rw [max_eq_left h0, zero_div, sub_zero]
    exact max_eq_right zero_le_one
  have hφ_zero : ∀ z : Circle, 5 * ρ ≤ ‖(z : ℂ) - 1‖ → φ z = 0 := fun z hz ↦ by
    simp only [φ, ContinuousMap.coe_mk]
    have h1 : 1 ≤ max 0 (‖(z : ℂ) - 1‖ - 4 * ρ) / ρ := by
      rw [le_div_iff₀ hρ_pos, one_mul]
      exact le_trans (by linarith) (le_max_right _ _)
    exact max_eq_left (sub_nonpos.mpr h1)
  have hφ_int_lt : ∫ z, φ z ∂μ₀ < 1 / (16 * (m : ℝ) ^ 2) := by
    let S5 : Set Circle := {z : Circle | ‖(z : ℂ) - 1‖ ≤ 5 * ρ}
    have hS5_closed : IsClosed S5 :=
      isClosed_le (hcoe.sub continuous_const).norm continuous_const
    have hS5_meas : MeasurableSet S5 :=
      (hOC.borel_le _ (MeasurableSpace.measurableSet_generateFrom hS5_closed.isOpen_compl)).of_compl
    have hle_ind : ∀ z : Circle, φ z ≤ S5.indicator (fun _ ↦ (1 : ℝ)) z := by
      intro z
      by_cases hz : z ∈ S5
      · rw [Set.indicator_of_mem hz]
        exact hφ_le_one z
      · rw [Set.indicator_of_notMem hz]
        have hgt : 5 * ρ ≤ ‖(z : ℂ) - 1‖ := le_of_not_ge hz
        rw [hφ_zero z hgt]
    calc ∫ z, φ z ∂μ₀
        ≤ ∫ z, S5.indicator (fun _ ↦ (1 : ℝ)) z ∂μ₀ :=
          integral_mono (φ.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
            ((integrable_indicator_iff hS5_meas).mpr integrableOn_const) hle_ind
      _ = (μ₀ S5).toReal := by
          rw [integral_indicator hS5_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      _ < 1 / (16 * (m : ℝ) ^ 2) := hμ₀_arc
  -- Stone-Weierstrass on Circle for StarSubalgebra generated by z ↦ (z : ℂ)
  let zId : C(Circle, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let A : StarSubalgebra ℂ C(Circle, ℂ) := StarAlgebra.adjoin ℂ ({zId} : Set C(Circle, ℂ))
  have hA_sep : A.SeparatesPoints := by
    intro z₁ z₂ hne
    refine ⟨zId, ?_, ?_⟩
    · refine ⟨zId, StarAlgebra.subset_adjoin ℂ {zId} (Set.mem_singleton zId), rfl⟩
    · exact fun h ↦ hne (Subtype.ext h)
  have hA_top : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  let φC : C(Circle, ℂ) := ⟨fun z ↦ (φ z : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  have hφC_mem : φC ∈ closure (A : Set C(Circle, ℂ)) := by
    change φC ∈ (A.topologicalClosure : Set C(Circle, ℂ))
    rw [hA_top]; trivial
  let ε₁ : ℝ := 1 / (64 * (m : ℝ) ^ 2)
  have hε₁ : 0 < ε₁ := by positivity
  rw [Metric.mem_closure_iff] at hφC_mem
  obtain ⟨P, hP_mem, hP_dist⟩ := hφC_mem ε₁ hε₁
  -- Express P as a finite linear combination of (z : ℂ) ^ n for n : ℤ
  have hP_trig : ∀ p ∈ A, ∃ (N : ℕ) (a : ℤ → ℂ),
      ∀ z : Circle, p z = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n * (z : ℂ) ^ n := by
    intro p hp
    induction hp using StarAlgebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx
      refine ⟨1, fun n ↦ if n = 1 then 1 else 0, fun z ↦ ?_⟩
      have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
      change (z : ℂ) = _
      rw [hIcc]
      simp
    | algebraMap c =>
      refine ⟨0, fun n ↦ if n = 0 then c else 0, fun z ↦ by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨Nx, ax, hax⟩ := ihx
      obtain ⟨Ny, ay, hay⟩ := ihy
      let N := max Nx Ny
      refine ⟨N, fun n ↦ (if |n| ≤ Nx then ax n else 0) + (if |n| ≤ Ny then ay n else 0),
        fun z ↦ ?_⟩
      simp only [ContinuousMap.add_apply, hax z, hay z, add_mul, Finset.sum_add_distrib, ite_mul,
        zero_mul]
      congr 1
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun n _ ↦ rfl
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, abs_le, N]; omega
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun n _ ↦ rfl
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, abs_le, N]; omega
    | mul x y _ _ ihx ihy =>
      obtain ⟨Nx, ax, hax⟩ := ihx
      obtain ⟨Ny, ay, hay⟩ := ihy
      let N := Nx + Ny
      refine ⟨N, fun n ↦ ∑ k ∈ Finset.Icc (-(Nx : ℤ)) Nx,
          if |n - k| ≤ Ny then ax k * ay (n - k) else 0, fun z ↦ ?_⟩
      simp only [ContinuousMap.mul_apply, hax z, hay z, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [Finset.mul_sum]
      have hbi : ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          (if |n - k| ≤ Ny then ax k * ay (n - k) else 0) * (z : ℂ) ^ n =
          ∑ m ∈ Finset.Icc (-(Ny : ℤ)) Ny, (ax k * (z : ℂ) ^ k) * (ay m * (z : ℂ) ^ m) := by
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun n _ ↦ n - k) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc, abs_le] at hn ⊢
          omega
        · intro n₁ _ n₂ _ h; omega
        · intro m hm
          rw [Finset.mem_Icc] at hm
          refine ⟨m + k, ?_, by ring⟩
          simp only [Finset.mem_filter, Finset.mem_Icc, abs_le, N]
          omega
        · intro n _
          have hz_ne : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
          have hz_eq : (z : ℂ) ^ n = (z : ℂ) ^ k * (z : ℂ) ^ (n - k) := by
            rw [← zpow_add₀ hz_ne, add_sub_cancel]
          rw [hz_eq]
          ring
      rw [hbi, ← Finset.mul_sum]
    | star x _ ihx =>
      obtain ⟨Nx, ax, hax⟩ := ihx
      refine ⟨Nx, fun n ↦ star (ax (-n)), fun z ↦ ?_⟩
      simp only [ContinuousMap.star_apply, hax z, star_sum, star_mul']
      refine Finset.sum_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
      · intro n₁ _ n₂ _ h; omega
      · intro n hn; rw [Finset.mem_Icc] at hn; exact ⟨-n, Finset.mem_Icc.mpr (by omega), by simp⟩
      · intro n _
        have hz_star : star ((z : ℂ) ^ n) = (z : ℂ) ^ (-n) := by
          rw [star_zpow₀, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow,
            zpow_neg]
        rw [hz_star, neg_neg]
  obtain ⟨N₀, a, ha⟩ := hP_trig P hP_mem
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  let S : Finset ℤ := Finset.Icc (-(N₀ : ℤ)) N₀
  let sumAbs : ℝ := ∑ n ∈ S.erase 0, ‖a n‖
  let c : ℝ := (1 / (32 * (m : ℝ) ^ 2)) / (sumAbs + 1)
  have hc_pos : 0 < c := by positivity
  refine ⟨ρ, hρ_pos, N, c, hN1, hc_pos, fun ω _ hω ↦ ?_⟩
  -- Bound |a 0| using μ₀
  have hμ₀_zero : ∀ n : ℤ, n ≠ 0 → ∫ z : Circle, (z : ℂ) ^ n ∂μ₀ = 0 := by
    intro n hn
    have he_int : Integrable (fun t : ℝ ↦ (e t : ℂ) ^ n) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      refine (Continuous.integrableOn_Icc ?_)
      exact (hcoe.comp he_cont).zpow₀ n fun t ↦ Or.inl (Circle.coe_ne_zero (e t))
    rw [integral_map he_cont.measurable.aemeasurable
      ((hcoe.zpow₀ n fun z ↦ Or.inl (Circle.coe_ne_zero z)).aestronglyMeasurable)]
    have heq : (fun t : ℝ ↦ (e t : ℂ) ^ n) =
        fun t : ℝ ↦ Complex.exp ((2 * Real.pi * (n : ℂ) * Complex.I) * t) := by
      ext t
      simp only [e, Circle.coe_exp]
      rw [← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    rw [heq, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hc_ne : (2 * Real.pi * (n : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) Complex.I_ne_zero
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hn
    rw [integral_exp_mul_complex hc_ne]
    have h2pi : Complex.exp (2 * Real.pi * (n : ℂ) * Complex.I) = 1 := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I n
    push_cast
    rw [mul_one, h2pi, mul_zero, Complex.exp_zero, sub_self, zero_div]
  have ha0_eq : ∫ z : Circle, P z ∂μ₀ = a 0 := by
    simp_rw [ha]
    rw [integral_finsetSum]
    · have h0mem : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro n _ hn
        rw [integral_const_mul, hμ₀_zero n hn, mul_zero]
      · intro hnot; exact absurd h0mem hnot
    · intro n _
      exact ((hcoe.zpow₀ n fun z ↦ Or.inl (Circle.coe_ne_zero z)).const_mul _
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha0_norm : ‖a 0‖ < 1 / (16 * (m : ℝ) ^ 2) + ε₁ := by
    have hdiff : ‖∫ z : Circle, P z ∂μ₀ - ∫ z : Circle, φC z ∂μ₀‖ ≤ ε₁ := by
      rw [← integral_sub
        (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (φC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      calc ‖∫ z : Circle, (P z - φC z) ∂μ₀‖
          ≤ ∫ z : Circle, ‖P z - φC z‖ ∂μ₀ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Circle, ε₁ ∂μ₀ := by
            refine integral_mono
              ((P.continuous.sub φC.continuous).norm.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun z ↦ ?_
            calc ‖P z - φC z‖ = ‖(P - φC) z‖ := rfl
              _ ≤ ‖P - φC‖ := ContinuousMap.norm_coe_le_norm (P - φC) z
              _ = dist P φC := (dist_eq_norm P φC).symm
              _ = dist φC P := dist_comm _ _
              _ ≤ ε₁ := hP_dist.le
        _ = ε₁ := by simp
    have hφC_int : ‖∫ z : Circle, φC z ∂μ₀‖ < 1 / (16 * (m : ℝ) ^ 2) := by
      have h1 : ∫ z : Circle, φC z ∂μ₀ = ((∫ z : Circle, φ z ∂μ₀ : ℝ) : ℂ) := by
        change ∫ z : Circle, Complex.ofRealCLM (φ z) ∂μ₀ = Complex.ofRealCLM (∫ z : Circle, φ z ∂μ₀)
        exact Complex.ofRealCLM.integral_comp_comm
          (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hφ_nonneg)]
      exact hφ_int_lt
    rw [ha0_eq] at hdiff
    calc ‖a 0‖ ≤ ‖a 0 - ∫ z : Circle, φC z ∂μ₀‖ + ‖∫ z : Circle, φC z ∂μ₀‖ := by
          simpa using norm_add_le (a 0 - ∫ z : Circle, φC z ∂μ₀) (∫ z : Circle, φC z ∂μ₀)
      _ < ε₁ + 1 / (16 * (m : ℝ) ^ 2) := add_lt_add_of_le_of_lt hdiff hφC_int
      _ = 1 / (16 * (m : ℝ) ^ 2) + ε₁ := add_comm _ _
  -- Now bound ω {‖z - 1‖ ≤ 4ρ}
  have hω_zpow : ∀ n ∈ S.erase 0, ‖∫ z : Circle, (z : ℂ) ^ n ∂ω‖ < c := by
    intro n hn
    obtain ⟨hn0, hnS⟩ := Finset.mem_erase.mp hn
    rw [Finset.mem_Icc] at hnS
    rcases Int.lt_trichotomy n 0 with hneg | rfl | hpos
    · have hpos' : 1 ≤ (-n).toNat ∧ (-n).toNat ≤ N := by omega
      have hconj : ∫ z : Circle, (z : ℂ) ^ n ∂ω =
          star (∫ z : Circle, (z : ℂ) ^ (-n).toNat ∂ω) := by
        change ∫ z : Circle, (z : ℂ) ^ n ∂ω =
          (starRingEnd ℂ) (∫ z : Circle, (z : ℂ) ^ (-n).toNat ∂ω)
        rw [← integral_conj]
        congr 1
        ext z
        have h1 : ((-n).toNat : ℤ) = -n := by omega
        have h2 : (starRingEnd ℂ) ((z : ℂ) ^ (-n).toNat) = (z : ℂ) ^ (-( (-n).toNat : ℤ )) := by
          rw [← zpow_natCast, ← Complex.star_def, star_zpow₀, Complex.star_def,
            ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg]
        rw [h2, h1, neg_neg]
      rw [hconj, norm_star]
      exact hω (-n).toNat hpos'.1 hpos'.2
    · exact absurd rfl hn0
    · have hpos' : 1 ≤ n.toNat ∧ n.toNat ≤ N := by omega
      have hcast : (n : ℤ) = (n.toNat : ℤ) := by omega
      have hpow : ∀ z : Circle, (z : ℂ) ^ n = (z : ℂ) ^ n.toNat := fun z ↦ by
        conv_lhs => rw [hcast, zpow_natCast]
      simp_rw [hpow]
      exact hω n.toNat hpos'.1 hpos'.2
  have hP_ω : ‖∫ z : Circle, P z ∂ω‖ < 1 / (16 * (m : ℝ) ^ 2) + ε₁ + 1 / (32 * (m : ℝ) ^ 2) := by
    simp_rw [ha]
    rw [integral_finsetSum]
    · have h0mem : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.add_sum_erase S _ h0mem]
      have h0_term : ∫ z : Circle, a 0 * (z : ℂ) ^ (0 : ℤ) ∂ω = a 0 := by simp
      rw [h0_term]
      have hsum_bd : ‖∑ n ∈ S.erase 0, ∫ z : Circle, a n * (z : ℂ) ^ n ∂ω‖ ≤
          sumAbs * c := by
        calc ‖∑ n ∈ S.erase 0, ∫ z : Circle, a n * (z : ℂ) ^ n ∂ω‖
            ≤ ∑ n ∈ S.erase 0, ‖∫ z : Circle, a n * (z : ℂ) ^ n ∂ω‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ S.erase 0, ‖a n‖ * c := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              rw [integral_const_mul, norm_mul]
              exact mul_le_mul_of_nonneg_left (hω_zpow n hn).le (norm_nonneg _)
          _ = sumAbs * c := by rw [← Finset.sum_mul]
      have hsc : sumAbs * c < 1 / (32 * (m : ℝ) ^ 2) := by
        dsimp only [c]
        have hsum_nn : 0 ≤ sumAbs := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) < 1 / (32 * (m : ℝ) ^ 2) by positivity]
      calc ‖a 0 + ∑ n ∈ S.erase 0, ∫ z : Circle, a n * (z : ℂ) ^ n ∂ω‖
          ≤ ‖a 0‖ + ‖∑ n ∈ S.erase 0, ∫ z : Circle, a n * (z : ℂ) ^ n ∂ω‖ := norm_add_le _ _
        _ < (1 / (16 * (m : ℝ) ^ 2) + ε₁) + 1 / (32 * (m : ℝ) ^ 2) :=
            add_lt_add ha0_norm (lt_of_le_of_lt hsum_bd hsc)
    · intro n _
      exact ((hcoe.zpow₀ n fun z ↦ Or.inl (Circle.coe_ne_zero z)).const_mul _
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS4_closed : IsClosed {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ} :=
    isClosed_le (hcoe.sub continuous_const).norm continuous_const
  have hS4_meas : MeasurableSet {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ} :=
    (hOC.borel_le _ (MeasurableSpace.measurableSet_generateFrom hS4_closed.isOpen_compl)).of_compl
  have hω_real : (ω {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ}).toReal < 1 / (4 * (m : ℝ) ^ 2) := by
    have h1 : (ω {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ}).toReal ≤ ∫ z, φ z ∂ω := by
      have hle : ∀ z : Circle, {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ}.indicator (fun _ ↦ (1 : ℝ)) z ≤
          φ z := by
        intro z
        by_cases hz : z ∈ {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ}
        · rw [Set.indicator_of_mem hz, hφ_one z hz]
        · rw [Set.indicator_of_notMem hz]; exact hφ_nonneg z
      calc (ω {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ}).toReal
          = ∫ z, {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ}.indicator (fun _ ↦ (1 : ℝ)) z ∂ω := by
            rw [integral_indicator hS4_meas, setIntegral_const, smul_eq_mul, mul_one,
              Measure.real_def]
        _ ≤ ∫ z, φ z ∂ω := integral_mono ((integrable_indicator_iff hS4_meas).mpr integrableOn_const)
            (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hle
    have h2 : ∫ z, φ z ∂ω ≤ ‖∫ z : Circle, P z ∂ω‖ + ε₁ := by
      have hdiff : ‖∫ z : Circle, φC z ∂ω - ∫ z : Circle, P z ∂ω‖ ≤ ε₁ := by
        rw [← integral_sub
          (φC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        calc ‖∫ z : Circle, (φC z - P z) ∂ω‖
            ≤ ∫ z : Circle, ‖φC z - P z‖ ∂ω := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Circle, ε₁ ∂ω := by
              refine integral_mono
                ((φC.continuous.sub P.continuous).norm.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun z ↦ ?_
              calc ‖φC z - P z‖ = ‖(φC - P) z‖ := rfl
                _ ≤ ‖φC - P‖ := ContinuousMap.norm_coe_le_norm (φC - P) z
                _ = dist φC P := (dist_eq_norm φC P).symm
                _ ≤ ε₁ := hP_dist.le
          _ = ε₁ := by simp
      have hφ_eq : ‖∫ z : Circle, φC z ∂ω‖ = ∫ z, φ z ∂ω := by
        have h1' : ∫ z : Circle, φC z ∂ω = ((∫ z : Circle, φ z ∂ω : ℝ) : ℂ) := by
          change ∫ z : Circle, Complex.ofRealCLM (φ z) ∂ω = Complex.ofRealCLM (∫ z : Circle, φ z ∂ω)
          exact Complex.ofRealCLM.integral_comp_comm
            (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        rw [h1', Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hφ_nonneg)]
      rw [← hφ_eq]
      calc ‖∫ z : Circle, φC z ∂ω‖
          ≤ ‖∫ z : Circle, φC z ∂ω - ∫ z : Circle, P z ∂ω‖ + ‖∫ z : Circle, P z ∂ω‖ := by
            simpa using norm_add_le (∫ z : Circle, φC z ∂ω - ∫ z : Circle, P z ∂ω)
              (∫ z : Circle, P z ∂ω)
        _ ≤ ε₁ + ‖∫ z : Circle, P z ∂ω‖ := add_le_add hdiff (le_refl _)
        _ = ‖∫ z : Circle, P z ∂ω‖ + ε₁ := add_comm _ _
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have hsum_lt : 1 / (16 * (m : ℝ) ^ 2) + ε₁ + 1 / (32 * (m : ℝ) ^ 2) + ε₁ <
        1 / (4 * (m : ℝ) ^ 2) := by
      dsimp only [ε₁]
      rw [show (1 : ℝ) / (16 * (m : ℝ) ^ 2) + 1 / (64 * (m : ℝ) ^ 2) +
          1 / (32 * (m : ℝ) ^ 2) + 1 / (64 * (m : ℝ) ^ 2) = 1 / (8 * (m : ℝ) ^ 2) by ring]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [h1, h2, hP_ω, hsum_lt]
  rw [← ENNReal.ofReal_toReal (measure_ne_top ω _)]
  have hlt_enn : ENNReal.ofReal (ω {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ}).toReal <
      ENNReal.ofReal (1 / (4 * (m : ℝ) ^ 2)) :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hω_real
  refine lt_of_lt_of_le hlt_enn ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one]
  norm_num

private lemma exists_trig_moment_bound (m : ℕ) (hm : 0 < m)
    [MeasurableSpace Circle] [BorelSpace Circle] :
    ∃ ρ > 0, ∃ (N : ℕ) (c : ℝ), 1 ≤ N ∧ 0 < c ∧
      ∀ (ω : Measure Circle), IsProbabilityMeasure ω →
        (∀ n : ℕ, 1 ≤ n → n ≤ N → ‖∫ z : Circle, (z : ℂ) ^ n ∂ω‖ < c) →
        ω {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ} < 1 / (4 * (m : ℝ≥0∞) ^ 2) :=
  exists_trig_moment_bound_aux m hm

/-! ### 4. Vector compact approximation for successor and `iSup` stages -/

private def HasVectorApprox (μ : Measure D) (W Y : KAlgFactor) {m : ℕ}
    (H : Fin m → D → ℂ) (γ : ℝ) : Prop :=
  ∃ (q : ℕ) (Hr : Fin q → Fin m → D → ℂ) (B : ℝ),
    (∀ r i, StronglyMeasurable[Y.m] (Hr r i) ∧ ∃ M, ∀ d, ‖Hr r i d‖ ≤ M) ∧ 0 ≤ B ∧
    ∀ u : KAlg, ∃ b : Fin q → D → ℂ,
      (∀ r, StronglyMeasurable[W.m] (b r) ∧ ∀ d, ‖b r d‖ ≤ B) ∧
      (∫ d, ∑ i : Fin m, ‖H i (u • d) - ∑ r : Fin q, b r d * Hr r i d‖ ^ 2 ∂μ) < γ ^ 2

private lemma hasVectorApprox_of_hasCompactApprox {μ : Measure D} [IsProbabilityMeasure μ]
    {W Y : KAlgFactor} (hApprox : HasCompactApprox μ W Y) {m : ℕ} (H : Fin m → D → ℂ)
    (hH : ∀ i, StronglyMeasurable[Y.m] (H i) ∧ ∃ M, ∀ d, ‖H i d‖ ≤ M)
    {γ : ℝ} (hγ : 0 < γ) : HasVectorApprox μ W Y H γ := by
  let ε : ℝ := γ / Real.sqrt ((m : ℝ) + 1)
  have hε : 0 < ε := div_pos hγ (Real.sqrt_pos.mpr (by positivity))
  have h_each : ∀ i : Fin m,
      ∃ (qi : ℕ) (Hri : Fin qi → D → ℂ) (Bi : ℝ),
        (∀ r, StronglyMeasurable[Y.m] (Hri r) ∧ ∃ M, ∀ d, ‖Hri r d‖ ≤ M) ∧ 0 ≤ Bi ∧
        ∀ u : KAlg, ∃ bi : Fin qi → D → ℂ,
          (∀ r, StronglyMeasurable[W.m] (bi r) ∧ ∀ d, ‖bi r d‖ ≤ Bi) ∧
          (∫ d, ‖H i (u • d) - ∑ r, bi r d * Hri r d‖ ^ 2 ∂μ) < ε ^ 2 :=
    fun i ↦ hApprox (H i) (hH i).1 (hH i).2 ε hε
  choose qs Hrs Bs hHrs_meas hBs_nn hb_ex using h_each
  let q : ℕ := ∑ i : Fin m, qs i
  let e : (Σ i : Fin m, Fin (qs i)) ≃ Fin q := finSigmaFinEquiv
  let Hr : Fin q → Fin m → D → ℂ := fun r j d ↦
    if h : (e.symm r).1 = j then Hrs (e.symm r).1 (e.symm r).2 d else 0
  let B : ℝ := ∑ i : Fin m, Bs i
  refine ⟨q, Hr, B, ?_, Finset.sum_nonneg fun i _ ↦ hBs_nn i, fun u ↦ ?_⟩
  · intro r j
    by_cases h : (e.symm r).1 = j
    · simp only [Hr, h, ↓reduceDIte]
      exact hHrs_meas (e.symm r).1 (e.symm r).2
    · simp only [Hr, h, ↓reduceDIte]
      exact ⟨stronglyMeasurable_const, 0, fun _ ↦ by simp⟩
  · choose bu hbu_meas hbu_int using fun i ↦ hb_ex i u
    let b : Fin q → D → ℂ := fun r d ↦ bu (e.symm r).1 (e.symm r).2 d
    refine ⟨b, fun r ↦ ⟨(hbu_meas (e.symm r).1 (e.symm r).2).1, fun d ↦ ?_⟩, ?_⟩
    · calc ‖b r d‖ ≤ Bs (e.symm r).1 := (hbu_meas (e.symm r).1 (e.symm r).2).2 d
        _ ≤ B := Finset.single_le_sum (fun i _ ↦ hBs_nn i) (Finset.mem_univ _)
    · have hsum_eq : ∀ (i : Fin m) (d : D),
          ∑ r : Fin q, b r d * Hr r i d = ∑ r₀ : Fin (qs i), bu i r₀ d * Hrs i r₀ d := by
        intro i d
        rw [← Equiv.sum_comp e (fun r : Fin q ↦ b r d * Hr r i d)]
        simp only [b, Hr, Equiv.symm_apply_apply]
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Equiv.symm_apply_apply]
          simp
        · intro j _ hji
          simp [hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      simp_rw [hsum_eq]
      have hint_term : ∀ i : Fin m,
          Integrable (fun d ↦ ‖H i (u • d) - ∑ r₀ : Fin (qs i), bu i r₀ d * Hrs i r₀ d‖ ^ 2)
            μ := by
        intro i
        obtain ⟨Mi, hMi⟩ := (hH i).2
        have hM_sum : ∃ C, ∀ d,
            ‖H i (u • d) - ∑ r₀ : Fin (qs i), bu i r₀ d * Hrs i r₀ d‖ ≤ C := by
          choose Mri hMri using fun r₀ ↦ (hHrs_meas i r₀).2
          refine ⟨max Mi 0 + ∑ r₀ : Fin (qs i), Bs i * max (Mri r₀) 0, fun d ↦ ?_⟩
          calc ‖H i (u • d) - ∑ r₀, bu i r₀ d * Hrs i r₀ d‖
              ≤ ‖H i (u • d)‖ + ‖∑ r₀, bu i r₀ d * Hrs i r₀ d‖ := norm_sub_le _ _
            _ ≤ max Mi 0 + ∑ r₀, ‖bu i r₀ d * Hrs i r₀ d‖ :=
                add_le_add ((hMi (u • d)).trans (le_max_left _ _)) (norm_sum_le _ _)
            _ ≤ max Mi 0 + ∑ r₀, Bs i * max (Mri r₀) 0 := by
                refine add_le_add (le_refl _) (Finset.sum_le_sum fun r₀ _ ↦ ?_)
                rw [norm_mul]
                exact mul_le_mul ((hbu_meas i r₀).2 d)
                  ((hMri r₀ d).trans (le_max_left _ _)) (norm_nonneg _) (hBs_nn i)
        obtain ⟨C, hC⟩ := hM_sum
        have hsm : StronglyMeasurable
            (fun d ↦ ‖H i (u • d) - ∑ r₀, bu i r₀ d * Hrs i r₀ d‖ ^ 2) := by
          have h1 : StronglyMeasurable (fun d ↦ H i (u • d)) :=
            ((hH i).1.mono Y.le).comp_measurable (continuous_const_smul u).measurable
          have h2 : StronglyMeasurable (fun d ↦ ∑ r₀ : Fin (qs i), bu i r₀ d * Hrs i r₀ d) :=
            Finset.stronglyMeasurable_fun_sum _ fun r₀ _ ↦
              ((hbu_meas i r₀).1.mono W.le).mul ((hHrs_meas i r₀).1.mono Y.le)
          exact (h1.sub h2).norm.pow 2
        exact Integrable.of_bound hsm.aestronglyMeasurable (C ^ 2)
          (ae_of_all _ fun d ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hC d) 2)
      rw [integral_finsetSum _ fun i _ ↦ hint_term i]
      calc ∑ i : Fin m, ∫ d, ‖H i (u • d) - ∑ r₀, bu i r₀ d * Hrs i r₀ d‖ ^ 2 ∂μ
          ≤ ∑ _i : Fin m, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ (hbu_int i).le
        _ = (m : ℝ) * ε ^ 2 := by simp
        _ = (m : ℝ) * (γ ^ 2 / ((m : ℝ) + 1)) := by
            dsimp only [ε]
            rw [div_pow, Real.sq_sqrt (by positivity)]
        _ < γ ^ 2 := by
            by_cases hm0 : m = 0
            · subst hm0; simp [hγ]
            · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
              have hlt : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
                rw [div_lt_one (by positivity)]; linarith
              calc (m : ℝ) * (γ ^ 2 / ((m : ℝ) + 1))
                  = ((m : ℝ) / ((m : ℝ) + 1)) * γ ^ 2 := by ring
                _ < 1 * γ ^ 2 := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hγ)
                _ = γ ^ 2 := one_mul _

private lemma hasVectorApprox_of_iSup {μ : Measure D} (hμ : Wild μ)
    {Yn : ℕ → KAlgFactor} (hmono : ∀ n, (Yn n).m ≤ (Yn (n + 1)).m)
    {m : ℕ} (H : Fin m → D → ℂ)
    (hH : ∀ i, StronglyMeasurable[(KAlgFactor.iSup Yn).m] (H i) ∧ ∃ M, ∀ d, ‖H i d‖ ≤ M)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ n : ℕ, HasVectorApprox μ (Yn n) (KAlgFactor.iSup Yn) H γ := by
  have := hμ.isProb
  let ℱ : Filtration ℕ borelD := {
    seq := fun n ↦ (Yn n).m
    mono' := monotone_nat_of_le_succ hmono
    le' := fun n ↦ (Yn n).le }
  have hiSup_eq : (⨆ n, ℱ n) = (KAlgFactor.iSup Yn).m := rfl
  choose Ms hMs using fun i ↦ (hH i).2
  let M : ℝ := ∑ i : Fin m, max (Ms i) 0
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hM_bd : ∀ i d, ‖H i d‖ ≤ M := fun i d ↦
    (hMs i d).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)))
  let ε : ℝ := γ / Real.sqrt ((m : ℝ) + 1)
  have hε : 0 < ε := div_pos hγ (Real.sqrt_pos.mpr (by positivity))
  have htend_each : ∀ i : Fin m,
      Tendsto (fun n ↦ ∫ d, ‖(μ[H i | (Yn n).m]) d - H i d‖ ^ 2 ∂μ) atTop (nhds 0) := by
    intro i
    have hHi_int : Integrable (H i) μ :=
      Integrable.of_bound ((hH i).1.mono (KAlgFactor.iSup Yn).le).aestronglyMeasurable M
        (ae_of_all _ (hM_bd i))
    have hsm_iSup : StronglyMeasurable[⨆ n, ℱ n] (H i) := by
      rw [hiSup_eq]
      exact (hH i).1
    have hRe_int : Integrable (fun d ↦ (H i d).re) μ := hHi_int.re
    have hIm_int : Integrable (fun d ↦ (H i d).im) μ := hHi_int.im
    have hRe_sm : StronglyMeasurable[⨆ n, ℱ n] (fun d ↦ (H i d).re) :=
      Complex.continuous_re.comp_stronglyMeasurable hsm_iSup
    have hIm_sm : StronglyMeasurable[⨆ n, ℱ n] (fun d ↦ (H i d).im) :=
      Complex.continuous_im.comp_stronglyMeasurable hsm_iSup
    have hae_re : ∀ᵐ d ∂μ, Tendsto (fun n ↦ (μ[fun d ↦ (H i d).re | ℱ n]) d) atTop
        (nhds ((H i d).re)) :=
      MeasureTheory.Integrable.tendsto_ae_condExp hRe_int hRe_sm
    have hae_im : ∀ᵐ d ∂μ, Tendsto (fun n ↦ (μ[fun d ↦ (H i d).im | ℱ n]) d) atTop
        (nhds ((H i d).im)) :=
      MeasureTheory.Integrable.tendsto_ae_condExp hIm_int hIm_sm
    have hcond_split : ∀ n : ℕ, μ[H i | ℱ n] =ᵐ[μ] fun d ↦
        ((μ[fun d ↦ (H i d).re | ℱ n] d : ℝ) : ℂ) +
          Complex.I * ((μ[fun d ↦ (H i d).im | ℱ n] d : ℝ) : ℂ) := by
      intro n
      have h1 : μ[H i | ℱ n] =ᵐ[μ]
          μ[fun d ↦ Complex.ofRealCLM ((H i d).re) | ℱ n] +
          μ[fun d ↦ (Complex.I • Complex.ofRealCLM) ((H i d).im) | ℱ n] := by
        calc μ[H i | ℱ n]
            =ᵐ[μ] μ[(fun d ↦ Complex.ofRealCLM ((H i d).re)) +
                (fun d ↦ (Complex.I • Complex.ofRealCLM) ((H i d).im)) | ℱ n] :=
              condExp_congr_ae (ae_of_all _ fun d ↦ by
                simp only [Pi.add_apply, Complex.ofRealCLM_apply, smul_apply, smul_eq_mul]
                rw [mul_comm]
                exact (Complex.re_add_im (H i d)).symm)
          _ =ᵐ[μ] _ :=
              condExp_add (Complex.ofRealCLM.integrable_comp hRe_int)
                ((Complex.I • Complex.ofRealCLM).integrable_comp hIm_int) (ℱ n)
      have h2 : μ[fun d ↦ Complex.ofRealCLM ((H i d).re) | ℱ n] =ᵐ[μ]
          fun d ↦ Complex.ofRealCLM ((μ[fun d ↦ (H i d).re | ℱ n]) d) :=
        (Complex.ofRealCLM.comp_condExp_comm hRe_int).symm
      have h3 : μ[fun d ↦ (Complex.I • Complex.ofRealCLM) ((H i d).im) | ℱ n] =ᵐ[μ]
          fun d ↦ (Complex.I • Complex.ofRealCLM) ((μ[fun d ↦ (H i d).im | ℱ n]) d) :=
        ((Complex.I • Complex.ofRealCLM).comp_condExp_comm hIm_int).symm
      filter_upwards [h1, h2, h3] with d hd1 hd2 hd3
      simp only [Pi.add_apply, smul_apply, Complex.ofRealCLM_apply,
        smul_eq_mul] at hd1 hd2 hd3
      rw [hd1, hd2, hd3]
    have hae : ∀ᵐ d ∂μ, Tendsto (fun n ↦ (μ[H i | ℱ n]) d) atTop (nhds (H i d)) := by
      filter_upwards [hae_re, hae_im, ae_all_iff.mpr hcond_split] with d hre him hsp
      have ht : Tendsto (fun n ↦ ((μ[fun d ↦ (H i d).re | ℱ n] d : ℝ) : ℂ) +
          Complex.I * ((μ[fun d ↦ (H i d).im | ℱ n] d : ℝ) : ℂ)) atTop
          (nhds (((H i d).re : ℂ) + Complex.I * ((H i d).im : ℂ))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
          (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp him))
      rw [show ((H i d).re : ℂ) + Complex.I * ((H i d).im : ℂ) = H i d from by
        rw [mul_comm]; exact Complex.re_add_im (H i d)] at ht
      exact ht.congr fun n ↦ (hsp n).symm
    have hbd_each : ∀ n : ℕ, ∀ᵐ d ∂μ, ‖(μ[H i | (Yn n).m]) d‖ ≤ M := by
      intro n
      have h1 : (fun d ↦ ‖(μ[H i | (Yn n).m]) d‖) ≤ᵐ[μ] μ[fun d ↦ ‖H i d‖ | (Yn n).m] :=
        norm_condExp_le (H i)
      have h2 : μ[fun d ↦ ‖H i d‖ | (Yn n).m] ≤ᵐ[μ] μ[fun _ ↦ M | (Yn n).m] :=
        condExp_mono hHi_int.norm (integrable_const M) (ae_of_all _ (hM_bd i))
      have h3 : μ[fun _ : D ↦ M | (Yn n).m] = fun _ ↦ M :=
        condExp_const (Yn n).le M
      filter_upwards [h1, h2] with d hd1 hd2
      exact hd1.trans (hd2.trans (by rw [h3]))
    have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n d ↦ ‖(μ[H i | (Yn n).m]) d - H i d‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun _ ↦ (2 * M) ^ 2) ?_ (integrable_const _) ?_ ?_
    · simpa using hlim
    · intro n
      exact (((stronglyMeasurable_condExp.mono (Yn n).le).sub
        ((hH i).1.mono (KAlgFactor.iSup Yn).le)).norm.pow 2).aestronglyMeasurable
    · intro n
      filter_upwards [hbd_each n] with d hd
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hdiff : ‖(μ[H i | (Yn n).m]) d - H i d‖ ≤ 2 * M := by
        calc ‖(μ[H i | (Yn n).m]) d - H i d‖
            ≤ ‖(μ[H i | (Yn n).m]) d‖ + ‖H i d‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add hd (hM_bd i d)
          _ = 2 * M := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    · filter_upwards [hae] with d hd
      have hsub : Tendsto (fun n ↦ ‖(μ[H i | (Yn n).m]) d - H i d‖ ^ 2) atTop
          (nhds (‖H i d - H i d‖ ^ 2)) :=
        ((hd.sub tendsto_const_nhds).norm).pow 2
      simpa using hsub
  have hev : ∀ᶠ n in atTop, ∀ i : Fin m,
      ∫ d, ‖(μ[H i | (Yn n).m]) d - H i d‖ ^ 2 ∂μ < ε ^ 2 :=
    Filter.eventually_all.mpr fun i ↦ (htend_each i).eventually (gt_mem_nhds (sq_pos_of_pos hε))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨n, m, fun r j _ ↦ if r = j then 1 else 0, M, ?_, hM_nn, fun u ↦ ?_⟩
  · intro r j
    by_cases h : r = j
    · simp only [h, ↓reduceIte]
      exact ⟨stronglyMeasurable_const, 1, fun _ ↦ by simp⟩
    · simp only [h, ↓reduceIte]
      exact ⟨stronglyMeasurable_const, 0, fun _ ↦ by simp⟩
  · let Hn : Fin m → D → ℂ := fun i d ↦
      if ‖(μ[H i | (Yn n).m]) d‖ ≤ M then (μ[H i | (Yn n).m]) d else 0
    have hHn_meas : ∀ i, StronglyMeasurable[(Yn n).m] (Hn i) := fun i ↦
      StronglyMeasurable.ite
        ((stronglyMeasurable_condExp (m := (Yn n).m) (μ := μ) (f := H i)).norm.measurableSet_le
          stronglyMeasurable_const)
        stronglyMeasurable_condExp stronglyMeasurable_const
    have hHn_bd : ∀ i d, ‖Hn i d‖ ≤ M := fun i d ↦ by
      dsimp only [Hn]
      split_ifs with h
      · exact h
      · simpa using hM_nn
    have hHn_ae : ∀ i, Hn i =ᵐ[μ] μ[H i | (Yn n).m] := fun i ↦ by
      have h1 : (fun d ↦ ‖(μ[H i | (Yn n).m]) d‖) ≤ᵐ[μ] μ[fun d ↦ ‖H i d‖ | (Yn n).m] :=
        norm_condExp_le (H i)
      have hHi_int : Integrable (H i) μ :=
        Integrable.of_bound ((hH i).1.mono (KAlgFactor.iSup Yn).le).aestronglyMeasurable M
          (ae_of_all _ (hM_bd i))
      have h2 : μ[fun d ↦ ‖H i d‖ | (Yn n).m] ≤ᵐ[μ] μ[fun _ ↦ M | (Yn n).m] :=
        condExp_mono hHi_int.norm (integrable_const M) (ae_of_all _ (hM_bd i))
      have h3 : μ[fun _ : D ↦ M | (Yn n).m] = fun _ ↦ M :=
        condExp_const (Yn n).le M
      filter_upwards [h1, h2] with d hd1 hd2
      have hd : ‖(μ[H i | (Yn n).m]) d‖ ≤ M := hd1.trans (hd2.trans (by rw [h3]))
      simp [Hn, hd]
    let b : Fin m → D → ℂ := fun r d ↦ Hn r (u • d)
    refine ⟨b, fun r ↦ ⟨(hHn_meas r).comp_measurable ((Yn n).smul_measurable u),
      fun d ↦ hHn_bd r (u • d)⟩, ?_⟩
    have hsum_eq : ∀ (i : Fin m) (d : D),
        (∑ r : Fin m, b r d * (if r = i then (1 : ℂ) else 0)) = b i d := fun i d ↦ by
      simp
    simp_rw [hsum_eq]
    have hmp : MeasurePreserving (fun d : D ↦ u • d) μ μ :=
      ⟨(continuous_const_smul u).measurable, hμ.kAlg_invariant u⟩
    have hint_term : ∀ i : Fin m, Integrable (fun d ↦ ‖H i (u • d) - Hn i (u • d)‖ ^ 2) μ := by
      intro i
      have hsm : StronglyMeasurable (fun d ↦ ‖H i (u • d) - Hn i (u • d)‖ ^ 2) :=
        (((hH i).1.mono (KAlgFactor.iSup Yn).le).comp_measurable
          (continuous_const_smul u).measurable |>.sub
          ((hHn_meas i).mono (Yn n).le |>.comp_measurable
            (continuous_const_smul u).measurable)).norm.pow 2
      refine Integrable.of_bound hsm.aestronglyMeasurable ((2 * M) ^ 2) (ae_of_all _ fun d ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hd : ‖H i (u • d) - Hn i (u • d)‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM_bd i (u • d), hHn_bd i (u • d)])
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [integral_finsetSum _ fun i _ ↦ hint_term i]
    have heq_int : ∀ i : Fin m,
        ∫ d, ‖H i (u • d) - Hn i (u • d)‖ ^ 2 ∂μ =
          ∫ d, ‖(μ[H i | (Yn n).m]) d - H i d‖ ^ 2 ∂μ := by
      intro i
      have h1 : ∫ d, ‖H i (u • d) - Hn i (u • d)‖ ^ 2 ∂μ =
          ∫ d, ‖H i d - Hn i d‖ ^ 2 ∂μ :=
        hmp.integral_comp (Homeomorph.measurableEmbedding (Homeomorph.smul u))
          (fun d ↦ ‖H i d - Hn i d‖ ^ 2)
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [hHn_ae i] with d hd
      rw [hd, norm_sub_rev]
    simp_rw [heq_int]
    calc ∑ i : Fin m, ∫ d, ‖(μ[H i | (Yn n).m]) d - H i d‖ ^ 2 ∂μ
        ≤ ∑ _i : Fin m, ε ^ 2 := Finset.sum_le_sum fun i _ ↦ (hn i).le
      _ = (m : ℝ) * ε ^ 2 := by simp
      _ = (m : ℝ) * (γ ^ 2 / ((m : ℝ) + 1)) := by
          dsimp only [ε]
          rw [div_pow, Real.sq_sqrt (by positivity)]
      _ < γ ^ 2 := by
          by_cases hm0 : m = 0
          · subst hm0; simp [hγ]
          · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
            have hlt : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
              rw [div_lt_one (by positivity)]; linarith
            calc (m : ℝ) * (γ ^ 2 / ((m : ℝ) + 1))
                = ((m : ℝ) / ((m : ℝ) + 1)) * γ ^ 2 := by ring
              _ < 1 * γ ^ 2 := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hγ)
              _ = γ ^ 2 := one_mul _

/-! ### 5. Relative singularity proof (Lemma 2.9) -/

private noncomputable def cosetMass (μ : Measure D) [IsFiniteMeasure μ] (Y : KAlgFactor)
    (d : D → D) (y z : D) : ℝ :=
  ∫ x, C_sub.indicator (fun _ ↦ (1 : ℝ)) (d x * z⁻¹)
    ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y)

private lemma stronglyMeasurable_cosetMass {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {d : D → D} (hd_meas : Measurable d) :
    StronglyMeasurable[Y.m.prod borelD] (fun p : D × D ↦ cosetMass μ Y d p.1 (d p.2)) := by
  let _ : MeasurableSpace (D × D) := Y.m.prod borelD
  let κ : @ProbabilityTheory.Kernel D D Y.m borelD :=
    @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let κ' : @ProbabilityTheory.Kernel (D × D) D (Y.m.prod borelD) borelD :=
    κ.comap Prod.fst (@measurable_fst D D Y.m borelD)
  let G : (D × D) × D → ℝ := fun p ↦ C_sub.indicator (fun _ ↦ (1 : ℝ)) (d p.2 * (d p.1.2)⁻¹)
  have hG_meas : Measurable G := by
    have hm1 : Measurable (fun p : (D × D) × D ↦ d p.2) := hd_meas.comp measurable_snd
    have hm2 : Measurable (fun p : (D × D) × D ↦ (d p.1.2)⁻¹) :=
      continuous_inv.measurable.comp (hd_meas.comp
        ((@measurable_snd D D Y.m borelD).comp measurable_fst))
    exact (measurable_const.indicator measurableSet_C_sub).comp (hm1.mul hm2)
  have hG_sm : StronglyMeasurable G := hG_meas.stronglyMeasurable
  have hsm := StronglyMeasurable.integral_kernel_prod_right' (κ := κ') hG_sm
  simpa [cosetMass, κ', κ, G] using hsm

private lemma exists_coset_count_of_pos {μ : Measure D} [IsProbabilityMeasure μ]
    (hμ : Wild μ) (hErg : IsKAlgErgodic μ)
    (Y : KAlgFactor) {d : D → D} (hd_meas : Measurable d)
    (hd_eq : ∀ u : KAlg, ∀ x : D, d (u • x) = u • d x)
    (hpos : 0 < condDiffLawOf μ Y.m d C_sub) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ᵐ y ∂μ, ∃ c : Fin m → D,
      (∀ i j, i ≠ j → c i * (c j)⁻¹ ∉ C_sub) ∧
      (∀ i, @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y {x | d x * (c i)⁻¹ ∈ C_sub} =
        ENNReal.ofReal (1 / (m : ℝ))) ∧
      (∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y),
        ∃ i, d x * (c i)⁻¹ ∈ C_sub) := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have hmp : ∀ u : KAlg, MeasurePreserving (fun x : D ↦ u • x) μ μ :=
    fun u ↦ ⟨(continuous_const_smul u).measurable, hμ.kAlg_invariant u⟩
  have hr_sm := stronglyMeasurable_cosetMass (μ := μ) Y hd_meas
  have hr_diag_meas : Measurable (fun x : D ↦ cosetMass μ Y d x (d x)) :=
    hr_sm.measurable.comp (measurable_diag_factor Y)
  have hr_inv : ∀ u : KAlg, ∀ᵐ x ∂μ, cosetMass μ Y d (u • x) (d (u • x)) =
      cosetMass μ Y d x (d x) := by
    intro u
    filter_upwards [condExpKernel_smul_ae hmp Y u] with x hx
    dsimp only [cosetMass]
    rw [← hx, integral_map (continuous_const_smul u).measurable.aemeasurable]
    · congr 1
      ext y
      have h_eq : d (u • y) * (d (u • x))⁻¹ = u • (d y * (d x)⁻¹) := by
        rw [hd_eq, hd_eq, smul_mul_D, smul_inv_D]
      rw [h_eq]
      by_cases hy : d y * (d x)⁻¹ ∈ C_sub
      · have hyu : u • (d y * (d x)⁻¹) ∈ C_sub := smul_mem_C_sub hy
        simp [hy, hyu]
      · have hyu : u • (d y * (d x)⁻¹) ∉ C_sub := fun h ↦
          hy (by simpa [← mul_smul] using smul_mem_C_sub (u := u⁻¹) h)
        simp [hy, hyu]
    · have hm : Measurable (fun y : D ↦ C_sub.indicator (fun _ ↦ (1 : ℝ)) (d y * (d (u • x))⁻¹)) :=
        (measurable_const.indicator measurableSet_C_sub).comp (hd_meas.mul_const _)
      exact hm.aestronglyMeasurable
  obtain ⟨a, ha_ae⟩ := ae_const_of_isKAlgErgodic hErg hr_diag_meas hr_inv
  have ha_eq : (condDiffLawOf μ Y.m d C_sub).toReal = a := by
    have hmeas_prod : MeasurableSet {p : D × D | d p.2 * (d p.1)⁻¹ ∈ C_sub} :=
      measurableSet_C_sub.preimage ((hd_meas.comp measurable_snd).mul
        (continuous_inv.measurable.comp (hd_meas.comp measurable_fst)))
    have hdiff_meas : Measurable (fun p : D × D ↦ d p.2 * (d p.1)⁻¹) :=
      (hd_meas.comp measurable_snd).mul
        (continuous_inv.measurable.comp (hd_meas.comp measurable_fst))
    have h1 : (condDiffLawOf μ Y.m d C_sub).toReal =
        ∫ p : D × D, {p : D × D | d p.2 * (d p.1)⁻¹ ∈ C_sub}.indicator (fun _ ↦ (1 : ℝ)) p
          ∂(relProdMeasure μ Y.m) := by
      unfold condDiffLawOf
      rw [Measure.map_apply hdiff_meas measurableSet_C_sub, integral_indicator hmeas_prod,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      rfl
    have h_int_rel : Integrable
        (fun p : D × D ↦ {p : D × D | d p.2 * (d p.1)⁻¹ ∈ C_sub}.indicator (fun _ ↦ (1 : ℝ)) p)
        (relProdMeasure μ Y.m) :=
      (integrable_indicator_iff hmeas_prod).mpr integrableOn_const
    rw [h1, integral_relProdMeasure μ Y h_int_rel]
    have h_in_eq : ∀ y, (∫ x₁, ∫ x₂,
        {p : D × D | d p.2 * (d p.1)⁻¹ ∈ C_sub}.indicator (fun _ ↦ (1 : ℝ)) (x₁, x₂) ∂(κ y) ∂(κ y)) =
        ∫ x₁, cosetMass μ Y d y (d x₁) ∂(κ y) := by
      intro y
      refine integral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
      dsimp only [cosetMass]
      refine integral_congr_ae (ae_of_all _ fun x₂ ↦ ?_)
      by_cases hx : d x₂ * (d x₁)⁻¹ ∈ C_sub <;> simp [hx]
    have h_out_eq : (∫ y, ∫ x₁, ∫ x₂,
        {p : D × D | d p.2 * (d p.1)⁻¹ ∈ C_sub}.indicator (fun _ ↦ (1 : ℝ)) (x₁, x₂) ∂(κ y) ∂(κ y) ∂μ) =
        ∫ y, ∫ x₁, cosetMass μ Y d y (d x₁) ∂(κ y) ∂μ :=
      integral_congr_ae (ae_of_all _ fun y ↦ h_in_eq y)
    rw [h_out_eq]
    rw [integral_condExpKernel_diag_nonneg Y hr_sm.measurable
      (fun p ↦ integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (C := 1) (fun p ↦ by
        calc cosetMass μ Y d p.1 (d p.2)
            ≤ ∫ _ : D, (1 : ℝ) ∂(κ p.1) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦
                Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (integrable_const 1)
                (ae_of_all _ fun x ↦ ?_)
              by_cases hx : d x * (d p.2)⁻¹ ∈ C_sub <;> simp [hx]
          _ = 1 := by simp)]
    rw [integral_congr_ae ha_ae, integral_const, Measure.real_def, measure_univ]
    simp
  have ha_pos : 0 < a := by
    rw [← ha_eq]
    let _ : IsProbabilityMeasure (condDiffLawOf μ Y.m d) :=
      isProbabilityMeasure_condDiffLawOf μ ⟨Y.m⟩ hd_meas
    have hne_top : condDiffLawOf μ Y.m d C_sub ≠ ⊤ := measure_ne_top _ _
    exact ENNReal.toReal_pos hpos.ne' hne_top
  have hS_diag : ∀ᵐ y ∂μ, ∀ᵐ x ∂(κ y), cosetMass μ Y d x (d x) = a := by
    let S : Set (D × D) := {p : D × D | cosetMass μ Y d p.2 (d p.2) = a}
    have hS_meas : @MeasurableSet (D × D) (Y.m.prod borelD) S :=
      measurableSet_eq_fun (hr_diag_meas.comp (@measurable_snd D D Y.m borelD)) measurable_const
    exact (ae_condExpKernel_diag_iff Y hS_meas).mpr ha_ae
  have hy_all : ∀ᵐ y ∂μ, (∀ᵐ x ∂(κ y), cosetMass μ Y d y (d x) = a) := by
    filter_upwards [condExpKernel_self_ae Y, hS_diag] with y hy1 hy2
    filter_upwards [hy1, hy2] with x hx1 hx2
    dsimp only [cosetMass] at hx2 ⊢
    rw [← hx1]
    exact hx2
  have hm_ex : ∀ᵐ y ∂μ, ∃ (m : ℕ), 1 ≤ m ∧ (m : ℝ) * a = 1 ∧
      ∃ c : Fin m → D, (∀ i j, i ≠ j → c i * (c j)⁻¹ ∉ C_sub) ∧
      (∀ i, κ y {x | d x * (c i)⁻¹ ∈ C_sub} = ENNReal.ofReal (1 / (m : ℝ))) ∧
      (∀ᵐ x ∂(κ y), ∃ i, d x * (c i)⁻¹ ∈ C_sub) := by
    filter_upwards [hy_all] with y hy
    let Sy : Set D := {x : D | cosetMass μ Y d y (d x) = a}
    have hSy_ae : ∀ᵐ x ∂(κ y), x ∈ Sy := hy
    have hSy_meas : MeasurableSet Sy :=
      measurableSet_eq_fun ((hr_sm.measurable.comp (measurable_prodMk_const_left Y y)).comp
        measurable_id) measurable_const
    have hSy_prob : κ y Sy = 1 := by
      have hc : κ y Syᶜ = 0 := ae_iff.mp hSy_ae
      have := prob_compl_eq_one_sub (μ := κ y) hSy_meas
      rw [hc] at this
      have h1 : (1 : ℝ≥0∞) - κ y Sy = 0 := this.symm
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1)
    have hcoset_meas : ∀ z : D, MeasurableSet {x : D | d x * z⁻¹ ∈ C_sub} := fun z ↦
      measurableSet_C_sub.preimage (hd_meas.mul_const z⁻¹)
    have hcoset_val : ∀ x ∈ Sy, κ y {w : D | d w * (d x)⁻¹ ∈ C_sub} = ENNReal.ofReal a := by
      intro x hx
      have h_eq : cosetMass μ Y d y (d x) = (κ y {w : D | d w * (d x)⁻¹ ∈ C_sub}).toReal := by
        dsimp only [cosetMass]
        have hind : (fun w ↦ C_sub.indicator (fun _ ↦ (1 : ℝ)) (d w * (d x)⁻¹)) =
            {w : D | d w * (d x)⁻¹ ∈ C_sub}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext w
          by_cases hw : d w * (d x)⁻¹ ∈ C_sub <;> simp [hw]
        rw [hind, integral_indicator (hcoset_meas (d x)), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def]
      rw [← hx, h_eq, ENNReal.ofReal_toReal (measure_ne_top (κ y) _)]
    let P (L : Finset D) : Prop :=
      (∀ x ∈ L, x ∈ Sy) ∧ (∀ x₁ ∈ L, ∀ x₂ ∈ L, x₁ ≠ x₂ → d x₁ * (d x₂)⁻¹ ∉ C_sub)
    have hP_bd : ∀ L : Finset D, P L → L.card ≤ Nat.ceil (1 / a) := by
      intro L hL
      have hdisj : (L : Set D).PairwiseDisjoint (fun x ↦ {w : D | d w * (d x)⁻¹ ∈ C_sub}) := by
        intro x₁ hx₁ x₂ hx₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro w hw1 hw2
        apply hL.2 x₁ hx₁ x₂ hx₂ hne
        have h1 : d x₁ * (d w)⁻¹ ∈ C_sub := by simpa using inv_mem_C_sub hw1
        have h2 : d x₁ * (d x₂)⁻¹ = (d x₁ * (d w)⁻¹) * (d w * (d x₂)⁻¹) := by group
        rw [h2]
        exact mul_mem_C_sub h1 hw2
      have hsum : ∑ x ∈ L, κ y {w : D | d w * (d x)⁻¹ ∈ C_sub} =
          κ y (⋃ x ∈ L, {w : D | d w * (d x)⁻¹ ∈ C_sub}) :=
        (measure_biUnion_finset hdisj fun x _ ↦ hcoset_meas (d x)).symm
      have hle : (L.card : ℝ≥0∞) * ENNReal.ofReal a ≤ 1 := by
        calc (L.card : ℝ≥0∞) * ENNReal.ofReal a
            = ∑ x ∈ L, ENNReal.ofReal a := by simp
          _ = ∑ x ∈ L, κ y {w : D | d w * (d x)⁻¹ ∈ C_sub} :=
              Finset.sum_congr rfl fun x hx ↦ (hcoset_val x (hL.1 x hx)).symm
          _ = κ y (⋃ x ∈ L, {w : D | d w * (d x)⁻¹ ∈ C_sub}) := hsum
          _ ≤ κ y Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have hleR : (L.card : ℝ) * a ≤ 1 := by
        have h1 := ENNReal.toReal_mono (by simp) hle
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal ha_pos.le] at h1
        simpa using h1
      have hdiv : (L.card : ℝ) ≤ 1 / a := (le_div_iff₀ ha_pos).mpr hleR
      exact (Nat.cast_le (α := ℝ)).mp (hdiv.trans (Nat.le_ceil _))
    let S_cards : Set ℕ := {k : ℕ | ∃ L : Finset D, P L ∧ L.card = k}
    have hS_ne : S_cards.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    have hS_bdd : BddAbove S_cards := ⟨Nat.ceil (1 / a), by rintro k ⟨L, hL, rfl⟩; exact hP_bd L hL⟩
    let m : ℕ := sSup S_cards
    have hm_mem : m ∈ S_cards := Nat.sSup_mem hS_ne hS_bdd
    obtain ⟨L, hL, hL_card⟩ := hm_mem
    have hSy_sub : Sy ⊆ ⋃ x ∈ L, {w : D | d w * (d x)⁻¹ ∈ C_sub} := by
      intro w hw
      by_contra hnot
      have hw_not_L : w ∉ L := fun hwL ↦
        hnot (Set.mem_biUnion hwL (by simpa using one_mem_C_sub))
      have hP_ins : P (insert w L) := by
        refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxL
          · exact hw
          · exact hL.1 x hxL
        · rcases Finset.mem_insert.mp hx₁ with rfl | hx₁L <;>
            rcases Finset.mem_insert.mp hx₂ with rfl | hx₂L
          · exact absurd rfl hne
          · intro hmem
            exact hnot (Set.mem_biUnion hx₂L hmem)
          · intro hmem
            apply hnot
            refine Set.mem_biUnion hx₁L ?_
            simpa using inv_mem_C_sub hmem
          · exact hL.2 x₁ hx₁L x₂ hx₂L hne
      have hle_m : (insert w L).card ≤ m := le_csSup hS_bdd ⟨insert w L, hP_ins, rfl⟩
      rw [Finset.card_insert_of_notMem hw_not_L, hL_card] at hle_m
      omega
    have hdisj : (L : Set D).PairwiseDisjoint (fun x ↦ {w : D | d w * (d x)⁻¹ ∈ C_sub}) := by
      intro x₁ hx₁ x₂ hx₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro w hw1 hw2
      apply hL.2 x₁ hx₁ x₂ hx₂ hne
      have h1 : d x₁ * (d w)⁻¹ ∈ C_sub := by simpa using inv_mem_C_sub hw1
      have h2 : d x₁ * (d x₂)⁻¹ = (d x₁ * (d w)⁻¹) * (d w * (d x₂)⁻¹) := by group
      rw [h2]
      exact mul_mem_C_sub h1 hw2
    have hsum_eq : (m : ℝ≥0∞) * ENNReal.ofReal a = 1 := by
      have hle1 : (m : ℝ≥0∞) * ENNReal.ofReal a ≤ 1 := by
        calc (m : ℝ≥0∞) * ENNReal.ofReal a
            = ∑ x ∈ L, ENNReal.ofReal a := by simp [← hL_card]
          _ = ∑ x ∈ L, κ y {w : D | d w * (d x)⁻¹ ∈ C_sub} :=
              Finset.sum_congr rfl fun x hx ↦ (hcoset_val x (hL.1 x hx)).symm
          _ = κ y (⋃ x ∈ L, {w : D | d w * (d x)⁻¹ ∈ C_sub}) :=
              (measure_biUnion_finset hdisj fun x _ ↦ hcoset_meas (d x)).symm
          _ ≤ 1 := prob_le_one
      have hge1 : 1 ≤ (m : ℝ≥0∞) * ENNReal.ofReal a := by
        calc (1 : ℝ≥0∞) = κ y Sy := hSy_prob.symm
          _ ≤ κ y (⋃ x ∈ L, {w : D | d w * (d x)⁻¹ ∈ C_sub}) := measure_mono hSy_sub
          _ = ∑ x ∈ L, κ y {w : D | d w * (d x)⁻¹ ∈ C_sub} :=
              measure_biUnion_finset hdisj fun x _ ↦ hcoset_meas (d x)
          _ = ∑ x ∈ L, ENNReal.ofReal a :=
              Finset.sum_congr rfl fun x hx ↦ hcoset_val x (hL.1 x hx)
          _ = (m : ℝ≥0∞) * ENNReal.ofReal a := by simp [← hL_card]
      exact le_antisymm hle1 hge1
    have hma : (m : ℝ) * a = 1 := by
      have h1 := congrArg ENNReal.toReal hsum_eq
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal ha_pos.le] at h1
      simpa using h1
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq] at hma
      simp at hma
    let eL : L ≃ Fin m := L.equivFinOfCardEq hL_card
    let c : Fin m → D := fun i ↦ d (eL.symm i).1
    refine ⟨m, hm_pos, hma, c, ?_, ?_, ?_⟩
    · intro i j hij
      have hne : (eL.symm i).1 ≠ (eL.symm j).1 := fun h ↦
        hij (eL.symm.injective (Subtype.ext h))
      exact hL.2 _ (eL.symm i).2 _ (eL.symm j).2 hne
    · intro i
      rw [hcoset_val _ (hL.1 _ (eL.symm i).2)]
      congr 1
      have ha_eq' : a = 1 / (m : ℝ) := by
        have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hmR]
        linarith
      exact ha_eq'
    · filter_upwards [hSy_ae] with w hw
      obtain ⟨x, hxL, hwx⟩ := Set.mem_iUnion₂.mp (hSy_sub hw)
      exact ⟨eL ⟨x, hxL⟩, by simpa [c] using hwx⟩
  obtain ⟨y₀, hy₀⟩ := hm_ex.exists
  obtain ⟨m, hm_pos, hma, _⟩ := hy₀
  refine ⟨m, hm_pos, ?_⟩
  filter_upwards [hm_ex] with y ⟨m', hm'_pos, hm'a, c, hc1, hc2, hc3⟩
  have hm_eq : m' = m := by
    have h1 : (m' : ℝ) = (m : ℝ) := by
      apply mul_right_cancel₀ ha_pos.ne'
      linarith
    exact Nat.cast_injective h1
  subst hm_eq
  exact ⟨c, hc1, hc2, hc3⟩

private noncomputable def cosetProbRaw (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (d : D → D) (y z : D) : Measure R2 :=
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let A : Set D := {x : D | d x * z⁻¹ ∈ C_sub}
  let p : ℝ≥0∞ := κ y A
  if p = 0 then Measure.dirac 0
  else p⁻¹ • Measure.map (fun x ↦ j_inv (d x * z⁻¹)) ((κ y).restrict A)

private lemma isProbabilityMeasure_cosetProbRaw (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {d : D → D} (hd_meas : Measurable d) (y z : D) :
    IsProbabilityMeasure (cosetProbRaw μ Y d y z) := by
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let A : Set D := {x : D | d x * z⁻¹ ∈ C_sub}
  let p : ℝ≥0∞ := κ y A
  dsimp only [cosetProbRaw]
  split_ifs with hp
  · infer_instance
  · refine ⟨?_⟩
    have hA_meas : MeasurableSet A := measurableSet_C_sub.preimage (hd_meas.mul_const z⁻¹)
    have hf_meas : Measurable (fun x : D ↦ j_inv (d x * z⁻¹)) :=
      measurable_j_inv.comp (hd_meas.mul_const z⁻¹)
    have hp_top : p ≠ ⊤ := measure_ne_top (κ y) A
    simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply hf_meas MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hp hp_top

private noncomputable def cosetProb (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {d : D → D} (hd_meas : Measurable d) (y z : D) :
    ProbabilityMeasure R2 :=
  ⟨cosetProbRaw μ Y d y z, isProbabilityMeasure_cosetProbRaw μ Y hd_meas y z⟩

private lemma measurable_cosetProb_diag {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {d : D → D} (hd_meas : Measurable d) :
    Measurable (fun x : D ↦ cosetProb μ Y hd_meas x (d x)) := by
  classical
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_)
  let κ : @ProbabilityTheory.Kernel D D Y.m borelD :=
    @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let κ' : @ProbabilityTheory.Kernel D D borelD borelD := κ.comap id (measurable_id'' Y.le)
  let S_cond : Set (D × D) :=
    {p : D × D | d p.2 * (d p.1)⁻¹ ∈ C_sub ∧ j_inv (d p.2 * (d p.1)⁻¹) ∈ S}
  let F : D × D → ℝ≥0∞ := S_cond.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hdiff_meas : Measurable (fun p : D × D ↦ d p.2 * (d p.1)⁻¹) :=
    (hd_meas.comp measurable_snd).mul (continuous_inv.measurable.comp (hd_meas.comp measurable_fst))
  have hS_cond : MeasurableSet S_cond :=
    (measurableSet_C_sub.preimage hdiff_meas).inter ((measurable_j_inv.comp hdiff_meas) hS)
  have hF_meas : Measurable F := measurable_const.indicator hS_cond
  have h_int_meas : Measurable (fun x : D ↦ ∫⁻ w, F (x, w) ∂(κ x)) := by
    change Measurable (fun x : D ↦ ∫⁻ w, F (x, w) ∂(κ' x))
    exact Measurable.lintegral_kernel_prod_right' (κ := κ') hF_meas
  let S_A : Set (D × D) := {p : D × D | d p.2 * (d p.1)⁻¹ ∈ C_sub}
  let F_A : D × D → ℝ≥0∞ := S_A.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hFA_meas : Measurable F_A :=
    measurable_const.indicator (measurableSet_C_sub.preimage hdiff_meas)
  have hp_meas : Measurable (fun x : D ↦ κ x {w : D | d w * (d x)⁻¹ ∈ C_sub}) := by
    have h_eq : (fun x : D ↦ κ x {w : D | d w * (d x)⁻¹ ∈ C_sub}) =
        fun x : D ↦ ∫⁻ w, F_A (x, w) ∂(κ' x) := by
      ext x
      have h_ind : (fun w ↦ F_A (x, w)) =
          {w : D | d w * (d x)⁻¹ ∈ C_sub}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext w
        by_cases hw : d w * (d x)⁻¹ ∈ C_sub <;> simp [F_A, S_A, hw]
      change (κ' x) {w : D | d w * (d x)⁻¹ ∈ C_sub} = ∫⁻ w, F_A (x, w) ∂(κ' x)
      rw [h_ind]
      exact (lintegral_indicator_one (measurableSet_C_sub.preimage (hd_meas.mul_const (d x)⁻¹))).symm
    rw [h_eq]
    exact Measurable.lintegral_kernel_prod_right' (κ := κ') hFA_meas
  have h_eq : (fun x : D ↦ (cosetProb μ Y hd_meas x (d x) : Measure R2) S) =
      fun x : D ↦
        if κ x {w : D | d w * (d x)⁻¹ ∈ C_sub} = 0 then Measure.dirac 0 S
        else (κ x {w : D | d w * (d x)⁻¹ ∈ C_sub})⁻¹ * ∫⁻ w, F (x, w) ∂(κ x) := by
    ext x
    change cosetProbRaw μ Y d x (d x) S = _
    dsimp only [cosetProbRaw]
    split_ifs with hp
    · rfl
    · have hA_meas : MeasurableSet {w : D | d w * (d x)⁻¹ ∈ C_sub} :=
        measurableSet_C_sub.preimage (hd_meas.mul_const (d x)⁻¹)
      have hf_meas : Measurable (fun w : D ↦ j_inv (d w * (d x)⁻¹)) :=
        measurable_j_inv.comp (hd_meas.mul_const (d x)⁻¹)
      rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hf_meas hS,
        Measure.restrict_apply (hf_meas hS)]
      congr 1
      have h_ind : (fun w ↦ F (x, w)) =
          ((fun w : D ↦ j_inv (d w * (d x)⁻¹)) ⁻¹' S ∩
            {w : D | d w * (d x)⁻¹ ∈ C_sub}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext w
        by_cases h1 : d w * (d x)⁻¹ ∈ C_sub <;> by_cases h2 : j_inv (d w * (d x)⁻¹) ∈ S <;>
          simp [F, S_cond, h1, h2]
      rw [h_ind, lintegral_indicator ((hf_meas hS).inter hA_meas), setLIntegral_one]
  change Measurable (fun x : D ↦ (cosetProb μ Y hd_meas x (d x) : Measure R2) S)
  rw [h_eq]
  exact Measurable.ite (hp_meas (measurableSet_singleton 0)) measurable_const
    (hp_meas.inv.mul h_int_meas)

private lemma exists_equivariant_center_of_pos {μ : Measure D} [IsProbabilityMeasure μ]
    (hμ : Wild μ) (hErg : IsKAlgErgodic μ)
    (Y : KAlgFactor) {d : D → D} (hd_meas : Measurable d)
    (hd_eq : ∀ u : KAlg, ∀ x : D, d (u • x) = u • d x)
    (hWild : Wild (μ.map d))
    (hpos : 0 < condDiffLawOf μ Y.m d C_sub) :
    ∃ (m : ℕ) (b : D → D), 1 ≤ m ∧ Measurable b ∧
      (∀ u : KAlg, ∀ x : D, b (u • x) = u • b x) ∧ Wild (μ.map b) ∧
      ∀ᵐ y ∂μ, ∃ c_y : Fin m → D, Function.Injective c_y ∧
        (∀ i, @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y {x | b x = c_y i} =
          ENNReal.ofReal (1 / (m : ℝ))) ∧
        (∀ᵐ x ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y), ∃ i, b x = c_y i) := by
  classical
  obtain ⟨m, hm_pos, hm_ae⟩ := exists_coset_count_of_pos hμ hErg Y hd_meas hd_eq hpos
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have hmp : ∀ u : KAlg, MeasurePreserving (fun x : D ↦ u • x) μ μ :=
    fun u ↦ ⟨(continuous_const_smul u).measurable, hμ.kAlg_invariant u⟩
  let b₀ : D → D := fun x ↦ d x * j (center (cosetProb μ Y hd_meas x (d x)))
  have hb₀_meas : Measurable b₀ :=
    hd_meas.mul (continuous_j.measurable.comp
      (measurable_center_comp (measurable_cosetProb_diag Y hd_meas)))
  have hb₀_ae_eq : ∀ u : KAlg, ∀ᵐ x ∂μ, b₀ (u • x) = u • b₀ x := by
    intro u
    filter_upwards [condExpKernel_smul_ae hmp Y u] with x hx
    have hprob_eq : cosetProb μ Y hd_meas (u • x) (d (u • x)) =
        (cosetProb μ Y hd_meas x (d x)).map (rotKAlgEquiv u⁻¹) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change cosetProbRaw μ Y d (u • x) (d (u • x)) =
        Measure.map (rotKAlgEquiv u⁻¹) (cosetProbRaw μ Y d x (d x))
      have hA_eq : (fun w : D ↦ u • w) ⁻¹' {w : D | d w * (d (u • x))⁻¹ ∈ C_sub} =
          {w : D | d w * (d x)⁻¹ ∈ C_sub} := by
        ext w
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [hd_eq, hd_eq, ← smul_inv_D, ← smul_mul_D]
        exact ⟨fun h ↦ by simpa [← mul_smul] using smul_mem_C_sub (u := u⁻¹) h,
          fun h ↦ smul_mem_C_sub h⟩
      have hp_eq : κ (u • x) {w : D | d w * (d (u • x))⁻¹ ∈ C_sub} =
          κ x {w : D | d w * (d x)⁻¹ ∈ C_sub} := by
        rw [← hx]
        refine (Measure.map_apply (continuous_const_smul u).measurable
          (measurableSet_C_sub.preimage (hd_meas.mul_const (d (u • x))⁻¹))).trans ?_
        congr 1
      dsimp only [cosetProbRaw]
      rw [hp_eq]
      split_ifs with hp
      · simp [Measure.map_dirac]
      · rw [Measure.map_smul _ (rotKAlgEquiv u⁻¹).continuous.measurable.aemeasurable]
        congr 1
        have hA_meas : MeasurableSet {w : D | d w * (d x)⁻¹ ∈ C_sub} :=
          measurableSet_C_sub.preimage (hd_meas.mul_const _)
        have hAu_meas : MeasurableSet {w : D | d w * (d (u • x))⁻¹ ∈ C_sub} :=
          measurableSet_C_sub.preimage (hd_meas.mul_const _)
        have hres : (κ (u • x)).restrict {w : D | d w * (d (u • x))⁻¹ ∈ C_sub} =
            Measure.map (fun w : D ↦ u • w) ((κ x).restrict {w : D | d w * (d x)⁻¹ ∈ C_sub}) := by
          rw [← hx]
          refine Measure.ext fun S hS ↦ ?_
          rw [Measure.restrict_apply hS, Measure.map_apply (continuous_const_smul u).measurable hS,
            Measure.map_apply (continuous_const_smul u).measurable (hS.inter hAu_meas),
            Measure.restrict_apply ((continuous_const_smul u).measurable hS)]
          rw [Set.preimage_inter, hA_eq]
        have hm_ju : Measurable (fun w : D ↦ j_inv (d w * (d (u • x))⁻¹)) :=
          measurable_j_inv.comp (hd_meas.mul_const (d (u • x))⁻¹)
        have hm_jx : Measurable (fun w : D ↦ j_inv (d w * (d x)⁻¹)) :=
          measurable_j_inv.comp (hd_meas.mul_const (d x)⁻¹)
        rw [hres, Measure.map_map hm_ju (continuous_const_smul u).measurable,
          Measure.map_map (rotKAlgEquiv u⁻¹).continuous.measurable hm_jx]
        refine Measure.map_congr ?_
        filter_upwards [ae_restrict_mem hA_meas] with w hw
        dsimp only [Function.comp_apply]
        rw [hd_eq, hd_eq, ← smul_inv_D, ← smul_mul_D]
        have hdw : d w * (d x)⁻¹ = j (j_inv (d w * (d x)⁻¹)) := (j_j_inv hw).symm
        conv_lhs => rw [hdw, smul_j, j_inv_j]
        rfl
    have hctr : center (cosetProb μ Y hd_meas (u • x) (d (u • x))) =
        rotKAlg u⁻¹ (center (cosetProb μ Y hd_meas x (d x))) := by
      rw [hprob_eq, center_map_linearIsometryEquiv]
      rfl
    dsimp only [b₀]
    rw [hctr, hd_eq, ← smul_j, ← smul_mul_D]
  let G₀ : Set D := {x : D | ∀ u : KAlg, b₀ (u • x) = u • b₀ x}
  have hG₀_meas : MeasurableSet G₀ := by
    have h_eq : G₀ = ⋂ u : KAlg, {x : D | b₀ (u • x) = u • b₀ x} := by
      ext x; simp [G₀]
    rw [h_eq]
    refine MeasurableSet.iInter fun u ↦ ?_
    exact measurableSet_eq_fun (hb₀_meas.comp (continuous_const_smul u).measurable)
      ((continuous_const_smul u).measurable.comp hb₀_meas)
  have hG₀_inv : ∀ v : KAlg, ∀ x : D, v • x ∈ G₀ ↔ x ∈ G₀ := by
    intro v x
    constructor
    · intro hvx u
      have h1 := hvx (u * v⁻¹)
      have h2 := hvx v⁻¹
      have hx_eq : v⁻¹ • (v • x) = x := by rw [← mul_smul, inv_mul_cancel, one_smul]
      rw [hx_eq] at h2
      have h3 : (u * v⁻¹) • (v • x) = u • x := by
        rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
      rw [h3] at h1
      rw [h1, h2, ← mul_smul]
    · intro hx u
      rw [← mul_smul, hx (u * v), mul_smul, hx v]
  have hG₀_ae : ∀ᵐ x ∂μ, x ∈ G₀ := ae_all_iff.mpr hb₀_ae_eq
  let b : D → D := fun x ↦ if x ∈ G₀ then b₀ x else x
  have hb_meas : Measurable b := Measurable.ite hG₀_meas hb₀_meas measurable_id
  have hb_eq : ∀ u : KAlg, ∀ x : D, b (u • x) = u • b x := by
    intro u x
    by_cases hx : x ∈ G₀
    · have hux : u • x ∈ G₀ := (hG₀_inv u x).mpr hx
      simp only [b, hux, ↓reduceIte, hx]
      exact hx u
    · have hux : u • x ∉ G₀ := fun h ↦ hx ((hG₀_inv u x).mp h)
      simp [b, hux, hx]
  have hb_ae : b =ᵐ[μ] b₀ := by
    filter_upwards [hG₀_ae] with x hx
    simp [b, hx]
  have hWild_b : Wild (μ.map b) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hb_meas.aemeasurable).mpr hμ.isProb, fun u ↦ ?_, ?_⟩
    · rw [Measure.map_map (continuous_const_smul u).measurable hb_meas]
      have hcomp : (fun x : D ↦ u • x) ∘ b = b ∘ (fun x : D ↦ u • x) :=
        funext fun x ↦ (hb_eq u x).symm
      rw [hcomp, ← Measure.map_map hb_meas (continuous_const_smul u).measurable,
        hμ.kAlg_invariant u]
    · rw [Measure.map_apply hb_meas measurableSet_C_sub]
      have h_sub_ae : (b ⁻¹' C_sub : Set D) =ᵐ[μ] (d ⁻¹' C_sub : Set D) := by
        filter_upwards [hb_ae] with x hx
        change (b x ∈ C_sub) = (d x ∈ C_sub)
        rw [hx]
        dsimp only [b₀]
        have hj : j (center (cosetProb μ Y hd_meas x (d x))) ∈ C_sub := ⟨_, rfl⟩
        exact propext ⟨fun h ↦ by simpa [mul_assoc] using mul_mem_C_sub h (inv_mem_C_sub hj),
          fun h ↦ mul_mem_C_sub h hj⟩
      rw [measure_congr h_sub_ae, ← Measure.map_apply hd_meas measurableSet_C_sub]
      exact hWild.c_sub_zero
  have hG₀_diag : ∀ᵐ y ∂μ, ∀ᵐ x ∂(κ y), x ∈ G₀ := by
    let S : Set (D × D) := {p : D × D | p.2 ∈ G₀}
    have hS_meas : @MeasurableSet (D × D) (Y.m.prod borelD) S :=
      hG₀_meas.preimage (@measurable_snd D D Y.m borelD)
    exact (ae_condExpKernel_diag_iff Y hS_meas).mpr hG₀_ae
  refine ⟨m, b, hm_pos, hb_meas, hb_eq, hWild_b, ?_⟩
  filter_upwards [hm_ae, condExpKernel_self_ae Y, hG₀_diag] with y ⟨c, hc_disj, hc_mass, hc_cov⟩
    hy_self hy_G₀
  let c_y : Fin m → D := fun i ↦ c i * j (center (cosetProb μ Y hd_meas y (c i)))
  have hc_y_coset : ∀ i : Fin m, c_y i * (c i)⁻¹ ∈ C_sub := fun i ↦ by
    dsimp only [c_y]
    rw [mul_comm (c i), mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨_, rfl⟩
  have hc_y_inj : Function.Injective c_y := by
    intro i₁ i₂ h
    by_contra hne
    apply hc_disj i₁ i₂ hne
    have h1 : c i₁ * (c_y i₁)⁻¹ ∈ C_sub := by simpa using inv_mem_C_sub (hc_y_coset i₁)
    have h2 : c i₁ * (c i₂)⁻¹ = (c i₁ * (c_y i₁)⁻¹) * (c_y i₂ * (c i₂)⁻¹) := by
      rw [h]; group
    rw [h2]
    exact mul_mem_C_sub h1 (hc_y_coset i₂)
  have hb_on_coset : ∀ i : Fin m,
      ∀ᵐ x ∂(κ y), d x * (c i)⁻¹ ∈ C_sub → b x = c_y i := by
    intro i
    filter_upwards [hy_self, hy_G₀] with x hx_self hx_G₀ hmem
    have hbx : b x = b₀ x := by simp [b, hx_G₀]
    rw [hbx]
    dsimp only [b₀]
    let ξ₀ : R2 := j_inv (d x * (c i)⁻¹)
    have hdx_eq : d x = c i * j ξ₀ := by
      have h1 := j_j_inv hmem
      calc d x = (d x * (c i)⁻¹) * c i := by group
        _ = j ξ₀ * c i := by rw [h1]
        _ = c i * j ξ₀ := mul_comm _ _
    have hprob_shift : cosetProb μ Y hd_meas x (d x) =
        (cosetProb μ Y hd_meas y (c i)).map (fun t : R2 ↦ t + (-ξ₀)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change cosetProbRaw μ Y d x (d x) =
        Measure.map (fun t : R2 ↦ t + (-ξ₀)) (cosetProbRaw μ Y d y (c i))
      have hA_eq : {w : D | d w * (d x)⁻¹ ∈ C_sub} = {w : D | d w * (c i)⁻¹ ∈ C_sub} := by
        ext w
        simp only [Set.mem_ofPred_eq]
        rw [hdx_eq, mul_inv_rev, ← mul_assoc, mul_right_comm (d w) (j ξ₀)⁻¹ (c i)⁻¹]
        have hjξ : (j ξ₀)⁻¹ ∈ C_sub := inv_mem_C_sub ⟨ξ₀, rfl⟩
        exact ⟨fun h ↦ by simpa [mul_assoc] using mul_mem_C_sub h (inv_mem_C_sub hjξ),
          fun h ↦ mul_mem_C_sub h hjξ⟩
      have hp_eq : κ x {w : D | d w * (d x)⁻¹ ∈ C_sub} = κ y {w : D | d w * (c i)⁻¹ ∈ C_sub} := by
        rw [hx_self, hA_eq]
      have hp_ne : κ y {w : D | d w * (c i)⁻¹ ∈ C_sub} ≠ 0 := by
        rw [hc_mass i]
        simp [Nat.cast_pos.mpr hm_pos]
      have hm_shift : Measurable (fun t : R2 ↦ t + -ξ₀) :=
        (continuous_id.add continuous_const).measurable
      dsimp only [cosetProbRaw]
      rw [hp_eq, ite_eq_right hp_ne, ite_eq_right hp_ne, Measure.map_smul _ hm_shift.aemeasurable]
      congr 1
      have hm_j : Measurable (fun x : D ↦ j_inv (d x * (c i)⁻¹)) :=
        measurable_j_inv.comp (hd_meas.mul_const (c i)⁻¹)
      rw [hx_self, hA_eq, Measure.map_map hm_shift hm_j]
      have hA_meas : MeasurableSet {w : D | d w * (c i)⁻¹ ∈ C_sub} :=
        measurableSet_C_sub.preimage (hd_meas.mul_const _)
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem hA_meas] with w hw
      dsimp only [Function.comp_apply]
      have hdw : d w * (c i)⁻¹ = j (j_inv (d w * (c i)⁻¹)) := (j_j_inv hw).symm
      have hj_add : ∀ a b : R2, j a * j b = j (a + b) := fun a b ↦ by
        ext z; simp
      have hj_neg : ∀ a : R2, (j a)⁻¹ = j (-a) := fun a ↦ by
        ext z; simp [Circle.exp_neg]
      rw [hdx_eq, mul_inv_rev, ← mul_assoc, mul_right_comm (d w) (j ξ₀)⁻¹ (c i)⁻¹, hdw,
        hj_neg, hj_add, j_inv_j, ← hdw]
    have hctr : center (cosetProb μ Y hd_meas x (d x)) =
        center (cosetProb μ Y hd_meas y (c i)) + (-ξ₀) := by
      rw [hprob_shift, center_map_add]
    have hj_add : ∀ a b : R2, j (a + b) = j a * j b := fun a b ↦ by
      ext z; simp
    have hj_neg : ∀ a : R2, j (-a) = (j a)⁻¹ := fun a ↦ by
      ext z; simp [Circle.exp_neg]
    rw [hctr, hdx_eq, hj_add, hj_neg, mul_assoc, mul_left_comm (j ξ₀),
      mul_inv_cancel, mul_one]
  have hcov_b : ∀ᵐ x ∂(κ y), ∃ i : Fin m, b x = c_y i := by
    have hall_coset : ∀ᵐ x ∂(κ y), ∀ i : Fin m, d x * (c i)⁻¹ ∈ C_sub → b x = c_y i :=
      ae_all_iff.mpr hb_on_coset
    filter_upwards [hc_cov, hall_coset] with x ⟨i, hi⟩ hall
    exact ⟨i, hall i hi⟩
  refine ⟨c_y, hc_y_inj, fun i ↦ ?_, hcov_b⟩
  have h_ae_set : ({x : D | b x = c_y i} : Set D) =ᵐ[κ y] {x : D | d x * (c i)⁻¹ ∈ C_sub} := by
    have hall_coset : ∀ᵐ x ∂(κ y), ∀ j : Fin m, d x * (c j)⁻¹ ∈ C_sub → b x = c_y j :=
      ae_all_iff.mpr hb_on_coset
    filter_upwards [hc_cov, hall_coset] with x ⟨j, hj⟩ hall
    refine propext ⟨fun hbx ↦ ?_, fun hxi ↦ hall i hxi⟩
    by_cases hji : j = i
    · rwa [← hji]
    · have hbxj : b x = c_y j := hall j hj
      exact absurd (hc_y_inj (hbx.symm.trans hbxj)) (Ne.symm hji)
  change κ y {x | b x = c_y i} = ENNReal.ofReal (1 / (m : ℝ))
  rw [measure_congr h_ae_set, hc_mass i]

private lemma exists_t_fAlg_bound {μ : Measure D} [IsProbabilityMeasure μ]
    (W : KAlgFactor) {b : D → D} (hb_meas : Measurable b)
    (hWild_W : Wild (condDiffLawOf μ W.m b))
    {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ t : FAlg, 0 < |(t : ℝ)| ∧ |(t : ℝ)| < 1 / (M : ℝ) ∧
      (∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M,
        ∫ w, ‖∫ z, ψ (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) * FAlg.toEAlg t) (b z)
          ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ W.m w)‖ ^ 2 ∂μ) < ε₀ := by
  let κW := @ProbabilityTheory.condExpKernel D borelD _ μ _ W.m
  let ε₁ : ℝ := min ε₀ (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ (by norm_num)
  have hε₁_le : ε₁ ≤ ε₀ := min_le_left _ _
  have hε₁_lt1 : ε₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let ν : Measure D := condDiffLawOf μ W.m b
  have hν_int : ∀ a : EAlg,
      ∫ z, ψ a z ∂ν = ((∫ w, ‖∫ z, ψ a (b z) ∂(κW w)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro a
    have hdiff_meas : Measurable (fun p : D × D ↦ b p.2 * (b p.1)⁻¹) :=
      (hb_meas.comp measurable_snd).mul
        (continuous_inv.measurable.comp (hb_meas.comp measurable_fst))
    have h_rel_int : Integrable (fun p : D × D ↦ ψ a (b p.2 * (b p.1)⁻¹))
        (relProdMeasure μ W.m) := by
      have hm : Measurable (fun p : D × D ↦ ψ a (b p.2 * (b p.1)⁻¹)) :=
        (ψ a).continuous.measurable.comp hdiff_meas
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
      simp [ψ_apply, Circle.norm_coe]
    have h1 : ∫ z, ψ a z ∂ν =
        ∫ p : D × D, ψ a (b p.2 * (b p.1)⁻¹) ∂(relProdMeasure μ W.m) := by
      unfold ν condDiffLawOf
      exact integral_map hdiff_meas.aemeasurable (ψ a).continuous.aestronglyMeasurable
    rw [h1, integral_relProdMeasure μ W h_rel_int]
    have h_prod_eq : ∀ w : D,
        (∫ x₁, ∫ x₂, ψ a (b x₂ * (b x₁)⁻¹) ∂(κW w) ∂(κW w)) =
          ((‖∫ x, ψ a (b x) ∂(κW w)‖ ^ 2 : ℝ) : ℂ) := by
      intro w
      let I : ℂ := ∫ x, ψ a (b x) ∂(κW w)
      have h_in : ∀ x₁ : D,
          (∫ x₂, ψ a (b x₂ * (b x₁)⁻¹) ∂(κW w)) = I * star (ψ a (b x₁)) := by
        intro x₁
        have h_eq : (fun x₂ : D ↦ ψ a (b x₂ * (b x₁)⁻¹)) =
            fun x₂ : D ↦ ψ a (b x₂) * star (ψ a (b x₁)) := by
          ext x₂
          have h_inv : (b x₁) (-a) = ((b x₁) a)⁻¹ :=
            map_inv (b x₁).toMonoidHom (Multiplicative.ofAdd a)
          simp only [ψ_apply, AddChar.mul_apply, AddChar.inv_apply, h_inv,
            Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]
        rw [h_eq, integral_mul_const]
      simp_rw [h_in]
      rw [integral_const_mul]
      simp_rw [Complex.star_def]
      rw [integral_conj]
      change I * star I = ((‖I‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_congr_ae (ae_of_all _ h_prod_eq)]
    exact integral_complex_ofReal
  let φ : ℝ → ℝ := fun x ↦ max 0 (1 - 2 * (M : ℝ) * |x|)
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs))
  have hφ_nn : ∀ x : ℝ, 0 ≤ φ x := fun x ↦ le_max_left _ _
  have hφ_zero : ∀ x : ℝ, 1 / (2 * (M : ℝ)) ≤ |x| → φ x = 0 := fun x hx ↦ by
    dsimp only [φ]
    rw [max_eq_left_iff, sub_nonpos]
    have hM_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    exact (div_le_iff₀' hM_pos).mp hx
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(1 / (2 * (M : ℝ)))) (b := 1 / (2 * (M : ℝ)))) fun x hx ↦ ?_
    by_contra hnot
    apply hx
    apply hφ_zero
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · exact (lt_of_lt_of_le (by linarith) (neg_le_abs x)).le
    · exact (lt_of_lt_of_le h (le_abs_self x)).le
  have hφ_int_pos : 0 < ∫ x : ℝ, φ x := by
    have hint : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
    rw [integral_pos_iff_support_of_nonneg hφ_nn hint]
    have h0_mem : (0 : ℝ) ∈ Function.support φ := by simp [φ]
    exact (hφ_cont.isOpen_support).measure_pos volume ⟨0, h0_mem⟩
  let φC : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  have hφC_cont : Continuous φC := Complex.continuous_ofReal.comp hφ_cont
  have hφC_supp : HasCompactSupport φC := hφ_supp.comp_left Complex.ofReal_zero
  let term (n : ℕ) (j l : ℕ) (t : FAlg) : ℂ :=
    φC (t : ℝ) * ∫ z, ψ (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) * FAlg.toEAlg t) z ∂ν
  have hterm_bcs : ∀ n j l, BoundedCompactSupp (term n j l) := by
    intro n j l
    refine ⟨⟨1, fun t ↦ ?_⟩, ⟨1 / (2 * (M : ℝ)), fun t ht ↦ ?_⟩⟩
    · have hφ1 : φ (t : ℝ) ≤ 1 := by
        dsimp only [φ]
        have hM_nn : (0 : ℝ) ≤ 2 * (M : ℝ) := by positivity
        exact max_le (by norm_num) (sub_le_self _ (mul_nonneg hM_nn (abs_nonneg (t : ℝ))))
      have hψ1 : ‖∫ z, ψ (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) * FAlg.toEAlg t) z ∂ν‖ ≤ 1 := by
        have := isProbabilityMeasure_condDiffLawOf μ ⟨W.m⟩ hb_meas
        calc ‖∫ z, ψ _ z ∂ν‖
            ≤ ∫ z, ‖ψ _ z‖ ∂ν := norm_integral_le_integral_norm _
          _ = ∫ _ : D, (1 : ℝ) ∂ν := by simp [ψ_apply, Circle.norm_coe]
          _ = 1 := by simp
      calc ‖term n j l t‖
          = ‖φC (t : ℝ)‖ * ‖∫ z, ψ _ z ∂ν‖ := norm_mul _ _
        _ ≤ 1 * 1 := by
            refine mul_le_mul ?_ hψ1 (norm_nonneg _) (by norm_num)
            simp only [φC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]
            exact hφ1
        _ = 1 := one_mul 1
    · have h0 : φ (t : ℝ) = 0 := hφ_zero (t : ℝ) ht.le
      simp [term, φC, h0]
  have hterm_zero : ∀ n ∈ Finset.Icc 1 N, ∀ j ∈ Finset.range M, ∀ l ∈ Finset.Ioo j M,
      lineInt (term n j l) = 0 := by
    intro n hn j _ l hl
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_Ioo] at hl
    have ha_ne : (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) : EAlg) ≠ 0 := by
      intro h0
      have h0C : (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) : ℂ) = 0 := congrArg Subtype.val h0
      have h0Z : (n : ℤ) * ((l : ℤ) - (j : ℤ)) = 0 := by exact_mod_cast h0C
      rcases mul_eq_zero.mp h0Z with h1 | h2 <;> omega
    exact lineInt_mul_integral_psi_eq_zero hWild_W ha_ne hφC_cont hφC_supp
  let P (t : FAlg) : ℝ :=
    ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M,
      ∫ w, ‖∫ z, ψ (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) * FAlg.toEAlg t) (b z) ∂(κW w)‖ ^ 2 ∂μ
  have hsum_bcs : ∀ {α : Type} (s : Finset α) (f : α → FAlg → ℂ),
      (∀ a ∈ s, BoundedCompactSupp (f a)) →
      BoundedCompactSupp (fun t ↦ ∑ a ∈ s, f a t) := by
    intro α s f hf
    classical
    induction s using Finset.induction with
    | empty => exact ⟨⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ _ ↦ by simp⟩⟩
    | @insert a s ha ih =>
      have h1 : (fun t ↦ ∑ x ∈ insert a s, f x t) =
          fun t ↦ f a t + ∑ x ∈ s, f x t := by
        ext t; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
  have hP_bcs : BoundedCompactSupp (fun t : FAlg ↦ φC (t : ℝ) * (P t : ℂ)) := by
    have heq : (fun t : FAlg ↦ φC (t : ℝ) * (P t : ℂ)) =
        fun t ↦ ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M, term n j l t := by
      ext t
      simp only [P, term]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hν_int]
    rw [heq]
    refine hsum_bcs (Finset.Icc 1 N)
      (fun n t ↦ ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M, term n j l t) fun n _ ↦ ?_
    refine hsum_bcs (Finset.range M) (fun j t ↦ ∑ l ∈ Finset.Ioo j M, term n j l t) fun j _ ↦ ?_
    exact hsum_bcs (Finset.Ioo j M) (term n j) fun l _ ↦ hterm_bcs n j l
  have hP_line_zero : lineInt (fun t : FAlg ↦ φC (t : ℝ) * (P t : ℂ)) = 0 := by
    have hsum_line : ∀ {α : Type} (s : Finset α) (f : α → FAlg → ℂ),
        (∀ a ∈ s, BoundedCompactSupp (f a)) →
        lineInt (fun t ↦ ∑ a ∈ s, f a t) = ∑ a ∈ s, lineInt (f a) := by
      intro α s f hf
      classical
      induction s using Finset.induction with
      | empty =>
        have h0 : (fun t : FAlg ↦ ∑ _a ∈ (∅ : Finset α), f _a t) = fun _ ↦ (0 : ℂ) := by
          ext t; simp
        simp only [Finset.sum_empty]
        change lineInt (fun _ ↦ (0 : ℂ)) = 0
        have h_add := lineInt_add (h₁ := fun _ ↦ (0 : ℂ)) (h₂ := fun _ ↦ (0 : ℂ))
          ⟨⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ _ ↦ by simp⟩⟩
          ⟨⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ _ ↦ by simp⟩⟩
        have h0' : (fun t : FAlg ↦ (0 : ℂ) + (0 : ℂ)) = fun _ ↦ (0 : ℂ) := by ext; simp
        rw [h0'] at h_add
        exact eq_of_sub_eq_zero (by linear_combination -h_add)
      | @insert a s ha ih =>
        have h1 : (fun t ↦ ∑ x ∈ insert a s, f x t) =
            fun t ↦ f a t + ∑ x ∈ s, f x t := by
          ext t; exact Finset.sum_insert ha
        have hs_bcs : BoundedCompactSupp (fun t ↦ ∑ x ∈ s, f x t) :=
          hsum_bcs s f fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
        rw [h1, lineInt_add (hf a (Finset.mem_insert_self a s)) hs_bcs,
          ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx), Finset.sum_insert ha]
    have heq : (fun t : FAlg ↦ φC (t : ℝ) * (P t : ℂ)) =
        fun t ↦ ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M, term n j l t := by
      ext t
      simp only [P, term]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hν_int]
    rw [heq, hsum_line (Finset.Icc 1 N)
      (fun n t ↦ ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M, term n j l t) (fun n _ ↦
        hsum_bcs (Finset.range M) (fun j t ↦ ∑ l ∈ Finset.Ioo j M, term n j l t) fun j _ ↦
          hsum_bcs (Finset.Ioo j M) (term n j) fun l _ ↦ hterm_bcs n j l)]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [hsum_line (Finset.range M) (fun j t ↦ ∑ l ∈ Finset.Ioo j M, term n j l t) (fun j _ ↦
      hsum_bcs (Finset.Ioo j M) (term n j) fun l _ ↦ hterm_bcs n j l)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hsum_line (Finset.Ioo j M) (term n j) fun l _ ↦ hterm_bcs n j l]
    exact Finset.sum_eq_zero fun l hl ↦ hterm_zero n hn j hj l hl
  by_contra hnot
  push Not at hnot
  have hle_all : ∀ t : FAlg, ε₁ * φ (t : ℝ) ≤ φ (t : ℝ) * P t := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      have h1_le_P0 : 1 ≤ P 0 := by
        have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
        have h0_mem : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
        have hl_mem : (1 : ℕ) ∈ Finset.Ioo 0 M := Finset.mem_Ioo.mpr ⟨by omega, hM⟩
        have hnn : ∀ n j l : ℕ, 0 ≤ ∫ w,
            ‖∫ z, ψ (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) * FAlg.toEAlg (0 : FAlg)) (b z)
              ∂(κW w)‖ ^ 2 ∂μ := fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have hterm1 : ∫ w,
            ‖∫ z, ψ ((((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) : ℤ) *
              FAlg.toEAlg (0 : FAlg)) (b z) ∂(κW w)‖ ^ 2 ∂μ = 1 := by
          simp [ψ_zero]
        have h0_le :
            (∑ l ∈ Finset.Ioo 0 M, ∫ w,
              ‖∫ z, ψ ((((1 : ℕ) : ℤ) * ((l : ℤ) - ((0 : ℕ) : ℤ)) : ℤ) *
                FAlg.toEAlg (0 : FAlg)) (b z) ∂(κW w)‖ ^ 2 ∂μ) ≤
            ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M, ∫ w,
              ‖∫ z, ψ ((((1 : ℕ) : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) *
                FAlg.toEAlg (0 : FAlg)) (b z) ∂(κW w)‖ ^ 2 ∂μ :=
          Finset.single_le_sum
            (f := fun j ↦ ∑ l ∈ Finset.Ioo j M, ∫ w,
              ‖∫ z, ψ ((((1 : ℕ) : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) *
                FAlg.toEAlg (0 : FAlg)) (b z) ∂(κW w)‖ ^ 2 ∂μ)
            (fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hnn 1 j l) h0_mem
        have h1_le :
            (∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M, ∫ w,
              ‖∫ z, ψ ((((1 : ℕ) : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) *
                FAlg.toEAlg (0 : FAlg)) (b z) ∂(κW w)‖ ^ 2 ∂μ) ≤ P 0 := by
          dsimp only [P]
          exact Finset.single_le_sum
            (f := fun n : ℕ ↦ ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M, ∫ w,
              ‖∫ z, ψ (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) * FAlg.toEAlg (0 : FAlg))
                (b z) ∂(κW w)‖ ^ 2 ∂μ)
            (fun n _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hnn n j l)
            h1_mem
        have hl_le :
            ∫ w, ‖∫ z, ψ ((((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) : ℤ) *
              FAlg.toEAlg (0 : FAlg)) (b z) ∂(κW w)‖ ^ 2 ∂μ ≤
            ∑ l ∈ Finset.Ioo 0 M, ∫ w,
              ‖∫ z, ψ ((((1 : ℕ) : ℤ) * ((l : ℤ) - ((0 : ℕ) : ℤ)) : ℤ) *
                FAlg.toEAlg (0 : FAlg)) (b z) ∂(κW w)‖ ^ 2 ∂μ :=
          Finset.single_le_sum
            (f := fun l : ℕ ↦ ∫ w,
              ‖∫ z, ψ ((((1 : ℕ) : ℤ) * ((l : ℤ) - ((0 : ℕ) : ℤ)) : ℤ) *
                FAlg.toEAlg (0 : FAlg)) (b z) ∂(κW w)‖ ^ 2 ∂μ)
            (fun l _ ↦ hnn 1 0 l) hl_mem
        calc (1 : ℝ) = ∫ w,
              ‖∫ z, ψ ((((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) : ℤ) *
                FAlg.toEAlg (0 : FAlg)) (b z) ∂(κW w)‖ ^ 2 ∂μ := hterm1.symm
          _ ≤ ∑ l ∈ Finset.Ioo 0 M, ∫ w,
                ‖∫ z, ψ ((((1 : ℕ) : ℤ) * ((l : ℤ) - ((0 : ℕ) : ℤ)) : ℤ) *
                  FAlg.toEAlg (0 : FAlg)) (b z) ∂(κW w)‖ ^ 2 ∂μ := hl_le
          _ ≤ P 0 := h0_le.trans h1_le
      have hφ0 : φ ((0 : FAlg) : ℝ) = 1 := by simp [φ]
      rw [hφ0, mul_one, one_mul]
      exact hε₁_lt1.le.trans h1_le_P0
    · have ht_pos : 0 < |(t : ℝ)| := abs_pos.mpr (fun h ↦ ht0 (Subtype.ext h))
      by_cases ht_lt : |(t : ℝ)| < 1 / (M : ℝ)
      · rw [mul_comm ε₁]
        exact mul_le_mul_of_nonneg_left (hε₁_le.trans (hnot t ht_pos ht_lt)) (hφ_nn _)
      · have hM_pos : (0 : ℝ) < M := by positivity
        have hge : 1 / (2 * (M : ℝ)) ≤ |(t : ℝ)| := by
          have h1 : 1 / (2 * (M : ℝ)) ≤ 1 / (M : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hM_pos]; linarith
          exact h1.trans (not_lt.mp ht_lt)
        rw [hφ_zero _ hge, mul_zero, zero_mul]
  let diff : FAlg → ℂ := fun t ↦ φC (t : ℝ) * (P t : ℂ) - (ε₁ : ℂ) * φC (t : ℝ)
  have hφC_bcs : BoundedCompactSupp (fun t : FAlg ↦ φC (t : ℝ)) := by
    refine ⟨⟨1, fun t ↦ ?_⟩, ⟨1 / (2 * (M : ℝ)), fun t ht ↦ ?_⟩⟩
    · simp only [φC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nn _), φ]
      have hM_nn : (0 : ℝ) ≤ 2 * (M : ℝ) := by positivity
      exact max_le (by norm_num) (sub_le_self _ (mul_nonneg hM_nn (abs_nonneg (t : ℝ))))
    · simp [φC, hφ_zero _ ht.le]
  have hdiff_bcs : BoundedCompactSupp diff := by
    have heq : diff = fun t : FAlg ↦ (φC (t : ℝ) * (P t : ℂ)) + (-(ε₁ : ℂ)) * φC (t : ℝ) := by
      ext t; simp [diff, sub_eq_add_neg]
    rw [heq]
    exact hP_bcs.add (hφC_bcs.smul (-(ε₁ : ℂ)))
  have hdiff_nn : ∀ t : FAlg, 0 ≤ (diff t).re ∧ (diff t).im = 0 := fun t ↦ by
    simp only [diff, φC, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.sub_im, Complex.mul_im]
    exact ⟨sub_nonneg.mpr (hle_all t), by ring⟩
  have h_re_nn := (lineInt_re_nonneg hdiff_bcs hdiff_nn).1
  have h_diff_val : lineInt diff =
      lineInt (fun t : FAlg ↦ φC (t : ℝ) * (P t : ℂ)) - (ε₁ : ℂ) * lineInt (fun t : FAlg ↦ φC (t : ℝ)) := by
    have heq : diff = fun t : FAlg ↦ (φC (t : ℝ) * (P t : ℂ)) + (-(ε₁ : ℂ)) * φC (t : ℝ) := by
      ext t; simp [diff, sub_eq_add_neg]
    rw [heq, lineInt_add hP_bcs (hφC_bcs.smul (-(ε₁ : ℂ))), lineInt_smul (-(ε₁ : ℂ)) hφC_bcs]
    ring
  rw [h_diff_val, hP_line_zero, lineInt_ofReal_continuous_compactSupport hφC_cont hφC_supp,
    integral_complex_ofReal] at h_re_nn
  simp only [zero_sub, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at h_re_nn
  linarith [mul_pos hε₁_pos hφ_int_pos]

private lemma exists_complex_box_cover (q : ℕ) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ (L : ℕ) (U : Fin L → Set (Fin (2 * q) → ℂ)), 1 ≤ L ∧
      (∀ v : Fin (2 * q) → ℂ, (∀ r, ‖v r‖ ≤ B) → ∃ idx : Fin L, v ∈ U idx) ∧
      (∀ idx : Fin L, ∀ v₁ ∈ U idx, ∀ v₂ ∈ U idx, ∀ r, ‖v₁ r - v₂ r‖ < δ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * B / δ)
  let K' : ℕ := max K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK'_lt : 2 * B / (K' : ℝ) < δ / 2 := by
    have hK'_ge : (4 * B / δ) < (K' : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_left _ _))
    have h1 : 4 * B < (K' : ℝ) * δ := (div_lt_iff₀ hδ).mp hK'_ge
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hK'_pos) zero_lt_two]
    linarith
  let I : Fin K' → Set ℝ := fun k ↦
    Set.Icc (-B + (k : ℝ) * (2 * B / K')) (-B + ((k : ℝ) + 1) * (2 * B / K'))
  have hI_cov : ∀ x : ℝ, |x| ≤ B → ∃ k : Fin K', x ∈ I k := by
    intro x hx
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · refine ⟨⟨0, hK'_pos⟩, ?_⟩
      have hx0 : x = 0 := abs_nonpos_iff.mp hx
      simp [I, hx0]
    · have hx_ge : -B ≤ x := (abs_le.mp hx).1
      have hx_le : x ≤ B := (abs_le.mp hx).2
      have hstep_pos : 0 < 2 * B / (K' : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hK'_pos)
      let k₀ : ℕ := min (Nat.floor ((x + B) / (2 * B / K'))) (K' - 1)
      have hk₀_lt : k₀ < K' := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK'_pos zero_lt_one)
      refine ⟨⟨k₀, hk₀_lt⟩, ?_⟩
      dsimp only [I]
      by_cases htop : Nat.floor ((x + B) / (2 * B / K')) ≤ K' - 1
      · have hk₀_eq : k₀ = Nat.floor ((x + B) / (2 * B / K')) := min_eq_left htop
        rw [hk₀_eq]
        have hnn : 0 ≤ (x + B) / (2 * B / K') := div_nonneg (by linarith) hstep_pos.le
        have hfl := Nat.floor_le hnn
        have hlt := Nat.lt_floor_add_one ((x + B) / (2 * B / K'))
        constructor
        · have := (le_div_iff₀ hstep_pos).mp hfl
          linarith
        · have := (div_lt_iff₀ hstep_pos).mp hlt
          linarith
      · have hk₀_eq : k₀ = K' - 1 := min_eq_right (le_of_not_ge htop)
        rw [hk₀_eq]
        have hK1 : ((K' - 1 : ℕ) : ℝ) + 1 = (K' : ℝ) := by
          rw [Nat.cast_sub hK'_pos]; simp
        have hfl_ge : K' ≤ Nat.floor ((x + B) / (2 * B / K')) := by omega
        have h_ge : (K' - 1 : ℝ) ≤ (x + B) / (2 * B / K') := by
          have h1 : (K' : ℝ) ≤ (x + B) / (2 * B / K') :=
            (Nat.cast_le.mpr hfl_ge).trans (Nat.floor_le (div_nonneg (by linarith) hstep_pos.le))
          linarith
        have h1 : ((K' - 1 : ℕ) : ℝ) * (2 * B / K') ≤ x + B := by
          rw [Nat.cast_sub hK'_pos, Nat.cast_one]
          exact (le_div_iff₀ hstep_pos).mp h_ge
        have h2 : ((K' - 1 : ℕ) : ℝ) + 1 = (K' : ℝ) := hK1
        have h3 : (K' : ℝ) * (2 * B / K') = 2 * B := by
          field_simp [Nat.cast_ne_zero.mpr hK'_pos.ne']
        constructor
        · linarith
        · rw [h2, h3]; linarith
  have hI_diam : ∀ k : Fin K', ∀ x ∈ I k, ∀ y ∈ I k, |x - y| < δ / 2 := by
    intro k x hx y hy
    have hxy : |x - y| ≤ 2 * B / (K' : ℝ) := by
      dsimp only [I] at hx hy
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    exact lt_of_le_of_lt hxy hK'_lt
  let Idx := Fin (2 * q) → Fin K' × Fin K'
  let L : ℕ := Fintype.card Idx
  have hL_pos : 1 ≤ L := Fintype.card_pos_iff.mpr ⟨fun _ ↦ (⟨0, hK'_pos⟩, ⟨0, hK'_pos⟩)⟩
  let e : Idx ≃ Fin L := Fintype.equivFin Idx
  let U : Fin L → Set (Fin (2 * q) → ℂ) := fun idx ↦
    {v | ∀ r, (v r).re ∈ I (e.symm idx r).1 ∧ (v r).im ∈ I (e.symm idx r).2}
  refine ⟨L, U, hL_pos, ?_, ?_⟩
  · intro v hv
    have h_each : ∀ r, ∃ k : Fin K' × Fin K', (v r).re ∈ I k.1 ∧ (v r).im ∈ I k.2 := by
      intro r
      obtain ⟨k₁, hk₁⟩ := hI_cov (v r).re ((Complex.abs_re_le_norm (v r)).trans (hv r))
      obtain ⟨k₂, hk₂⟩ := hI_cov (v r).im ((Complex.abs_im_le_norm (v r)).trans (hv r))
      exact ⟨(k₁, k₂), hk₁, hk₂⟩
    choose k hk using h_each
    exact ⟨e k, fun r ↦ by simpa [U] using hk r⟩
  · intro idx v₁ hv₁ v₂ hv₂ r
    dsimp only [U] at hv₁ hv₂
    have hre := hI_diam (e.symm idx r).1 (v₁ r).re (hv₁ r).1 (v₂ r).re (hv₂ r).1
    have him := hI_diam (e.symm idx r).2 (v₁ r).im (hv₁ r).2 (v₂ r).im (hv₂ r).2
    calc ‖v₁ r - v₂ r‖
        ≤ |(v₁ r - v₂ r).re| + |(v₁ r - v₂ r).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |(v₁ r).re - (v₂ r).re| + |(v₁ r).im - (v₂ r).im| := by simp
      _ < δ / 2 + δ / 2 := add_lt_add hre him
      _ = δ := add_halves δ

private lemma condExpKernel_ae_eq_of_stronglyMeasurable {μ : Measure D} [IsProbabilityMeasure μ]
    (W : KAlgFactor) {g : D → ℂ} (hg : StronglyMeasurable[W.m] g) :
    ∀ᵐ w ∂μ, ∀ᵐ y ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ W.m w), g y = g w := by
  let S : Set (D × D) := {p : D × D | g p.2 = g p.1}
  have hS : @MeasurableSet (D × D) (W.m.prod borelD) S := by
    have hm1 : @Measurable (D × D) ℂ (W.m.prod borelD) _ (fun p ↦ g p.1) :=
      hg.measurable.comp (@measurable_fst D D W.m borelD)
    have hm2 : @Measurable (D × D) ℂ (W.m.prod borelD) _ (fun p ↦ g p.2) :=
      (hg.measurable.mono W.le le_rfl).comp (@measurable_snd D D W.m borelD)
    exact measurableSet_eq_fun hm2 hm1
  exact (ae_condExpKernel_diag_iff W hS).mpr (ae_of_all _ fun _ ↦ rfl)

private lemma collision_contradiction {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {m : ℕ} (hm_pos : 1 ≤ m) {ρ s τ : ℝ} (_hρ : 0 < ρ) (hs : 0 < s)
    (_hτ : 0 < τ) (hτ_lt : 18 * τ ^ 2 / s ^ 2 < 1 / 20)
    (hperm : ∀ z w : Fin m → Circle,
      (∀ k : Fin m, ‖∑ i : Fin m, (z i : ℂ) ^ (k.val + 1) -
        ∑ i : Fin m, (w i : ℂ) ^ (k.val + 1)‖ < s) →
      ∃ π : Equiv.Perm (Fin m), ∀ i : Fin m, ‖(z i : ℂ) - (w (π i) : ℂ)‖ < ρ)
    (νW : Measure D) [IsProbabilityMeasure νW]
    (hcomp : ((@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m).comap id
      (measurable_id'' Y.le)) ∘ₘ νW = νW)
    {b : D → D} (hb_meas : Measurable b) (_hb_eq : ∀ u : KAlg, ∀ x : D, b (u • x) = u • b x)
    {M : ℕ} {J : Finset (Fin M)} (hJ_card : 10 * m ^ 2 ≤ J.card)
    {x : Fin M → FAlg} {k k' : Fin M → KAlg}
    (hk_sum : ∀ j, KAlg.toEAlg (k j) + KAlg.toEAlg (k' j) = FAlg.toEAlg (x j))
    (H : Fin m → D → ℂ)
    (hH_sm : ∀ i, StronglyMeasurable[Y.m] (H i))
    (hH_bd : ∀ i y, ‖H i y‖ ≤ (m : ℝ))
    (hH_eq : ∀ᵐ y ∂νW, ∃ c_y : Fin m → D, Function.Injective c_y ∧
      (∀ a : Fin m, (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y) {z | b z = c_y a} =
        ENNReal.ofReal (1 / (m : ℝ))) ∧
      (∀ᵐ z ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m y), ∃ a : Fin m, b z = c_y a) ∧
      (∀ j : Fin M, ∀ i : Fin m,
        H i (k j • y) = ∑ a : Fin m, (ψ 1 (k j • c_y a) : ℂ) ^ (i.val + 1) ∧
        H i (k' j • y) = ∑ a : Fin m, (ψ 1 (k' j • c_y a) : ℂ) ^ (i.val + 1)))
    {j₀ : Fin M} (_hj₀ : j₀ ∈ J)
    (hL2 : ∀ j ∈ J,
      (∫ y, ∑ i : Fin m, (‖H i (k j • y) - H i (k j₀ • y)‖ ^ 2 +
        ‖H i (k' j • y) - H i (k' j₀ • y)‖ ^ 2) ∂νW) < 18 * τ ^ 2)
    (h_upper : ∀ j ∈ J, ∀ l ∈ J, j ≠ l →
      (νW.map b) {z : D | ‖(ψ (FAlg.toEAlg (x j) - FAlg.toEAlg (x l)) z : ℂ) - 1‖ ≤ 4 * ρ} <
        1 / (4 * (m : ℝ≥0∞) ^ 2)) :
    False := by
  classical
  let κY := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have hJ_pos : 0 < J.card := by nlinarith [hm_pos]
  let bad (j : Fin M) (y : D) : Prop :=
    ∃ i : Fin m, s ≤ ‖H i (k j • y) - H i (k j₀ • y)‖ ∨
      s ≤ ‖H i (k' j • y) - H i (k' j₀ • y)‖
  let good (j : Fin M) (y : D) : Prop := ¬ bad j y
  have hbad_meas : ∀ j : Fin M, MeasurableSet {y : D | bad j y} := by
    intro j
    have hsm_k : ∀ i : Fin m, Measurable (fun y ↦ H i (k j • y)) := fun i ↦
      ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul (k j)).measurable
    have hsm_k' : ∀ i : Fin m, Measurable (fun y ↦ H i (k' j • y)) := fun i ↦
      ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul (k' j)).measurable
    have hsm_k₀ : ∀ i : Fin m, Measurable (fun y ↦ H i (k j₀ • y)) := fun i ↦
      ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul (k j₀)).measurable
    have hsm_k'₀ : ∀ i : Fin m, Measurable (fun y ↦ H i (k' j₀ • y)) := fun i ↦
      ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul (k' j₀)).measurable
    have h_eq : {y : D | bad j y} =
        ⋃ i : Fin m, {y : D | s ≤ ‖H i (k j • y) - H i (k j₀ • y)‖} ∪
          {y : D | s ≤ ‖H i (k' j • y) - H i (k' j₀ • y)‖} := by
      ext y; simp [bad]
    rw [h_eq]
    refine MeasurableSet.iUnion fun (i : Fin m) ↦ MeasurableSet.union ?_ ?_
    · exact measurableSet_le measurable_const ((hsm_k i).sub (hsm_k₀ i)).norm
    · exact measurableSet_le measurable_const ((hsm_k' i).sub (hsm_k'₀ i)).norm
  have hbad_prob : ∀ j ∈ J, (νW {y | bad j y}).toReal < 1 / 20 := by
    intro j hj
    let g : D → ℝ := fun y ↦ ∑ i : Fin m,
      (‖H i (k j • y) - H i (k j₀ • y)‖ ^ 2 + ‖H i (k' j • y) - H i (k' j₀ • y)‖ ^ 2)
    have hg_nn : 0 ≤ᵐ[νW] g := ae_of_all _ fun y ↦
      Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hg_meas : Measurable g := by
      refine Finset.measurable_sum _ fun i _ ↦ Measurable.add ?_ ?_
      · exact (((((hH_sm i).measurable.mono Y.le le_rfl).comp
          (continuous_const_smul (k j)).measurable).sub
          (((hH_sm i).measurable.mono Y.le le_rfl).comp
            (continuous_const_smul (k j₀)).measurable)).norm).pow_const 2
      · exact (((((hH_sm i).measurable.mono Y.le le_rfl).comp
          (continuous_const_smul (k' j)).measurable).sub
          (((hH_sm i).measurable.mono Y.le le_rfl).comp
            (continuous_const_smul (k' j₀)).measurable)).norm).pow_const 2
    have hg_bd : ∀ y, ‖g y‖ ≤ (m : ℝ) * (8 * (m : ℝ) ^ 2) := by
      intro y
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))]
      calc g y ≤ ∑ _i : Fin m, (8 * (m : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 : ‖H i (k j • y) - H i (k j₀ • y)‖ ≤ 2 * (m : ℝ) :=
              (norm_sub_le _ _).trans (by linarith [hH_bd i (k j • y), hH_bd i (k j₀ • y)])
            have h2 : ‖H i (k' j • y) - H i (k' j₀ • y)‖ ≤ 2 * (m : ℝ) :=
              (norm_sub_le _ _).trans (by linarith [hH_bd i (k' j • y), hH_bd i (k' j₀ • y)])
            nlinarith [norm_nonneg (H i (k j • y) - H i (k j₀ • y)),
              norm_nonneg (H i (k' j • y) - H i (k' j₀ • y))]
        _ = (m : ℝ) * (8 * (m : ℝ) ^ 2) := by simp
    have hg_int : Integrable g νW :=
      Integrable.of_bound hg_meas.aestronglyMeasurable _ (ae_of_all _ hg_bd)
    have hsub : {y : D | bad j y} ⊆ {y : D | s ^ 2 ≤ g y} := by
      intro y ⟨i, hi⟩
      have hterm : s ^ 2 ≤ ‖H i (k j • y) - H i (k j₀ • y)‖ ^ 2 +
          ‖H i (k' j • y) - H i (k' j₀ • y)‖ ^ 2 := by
        rcases hi with hi | hi
        · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hs.le hi 2) (sq_nonneg _)
        · exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ hs.le hi 2)
      exact hterm.trans (Finset.single_le_sum (f := fun i : Fin m ↦
        ‖H i (k j • y) - H i (k j₀ • y)‖ ^ 2 + ‖H i (k' j • y) - H i (k' j₀ • y)‖ ^ 2)
        (fun i' _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int (s ^ 2)
    have h_le1 : s ^ 2 * (νW {y | bad j y}).toReal ≤ s ^ 2 * (νW {y | s ^ 2 ≤ g y}).toReal :=
      mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) (sq_nonneg s)
    have h_lt : s ^ 2 * (νW {y | bad j y}).toReal < 18 * τ ^ 2 :=
      (h_le1.trans hmarkov).trans_lt (hL2 j hj)
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    exact ((lt_div_iff₀' hs2).mpr h_lt).trans hτ_lt
  let qy (y : D) : ℝ := ((J.filter (fun j ↦ good j y)).card : ℝ) / (J.card : ℝ)
  have hqy_meas : Measurable qy := by
    have h_eq : qy = fun y ↦ (∑ j ∈ J, if good j y then (1 : ℝ) else 0) / (J.card : ℝ) := by
      ext y; simp [qy, Finset.card_filter]
    rw [h_eq]
    refine (Finset.measurable_sum J fun j _ ↦ ?_).div_const _
    exact Measurable.ite (hbad_meas j).compl measurable_const measurable_const
  have hqy_bd : ∀ y, 0 ≤ qy y ∧ qy y ≤ 1 := fun y ↦ by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rw [div_le_one (Nat.cast_pos.mpr hJ_pos)]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hqy_int : Integrable qy νW :=
    Integrable.of_bound hqy_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hqy_bd y).1]; exact (hqy_bd y).2)
  have hqy_exp : 19 / 20 < ∫ y, qy y ∂νW := by
    have h1_sub : (fun y ↦ 1 - qy y) =
        fun y ↦ (∑ j ∈ J, {y' : D | bad j y'}.indicator (fun _ ↦ (1 : ℝ)) y) / (J.card : ℝ) := by
      ext y
      have hsplit : (J.filter (fun j ↦ good j y)).card + (J.filter (fun j ↦ bad j y)).card =
          J.card := by
        simpa [good, add_comm] using J.card_filter_add_card_filter_not (fun j ↦ bad j y)
      have hcard_bad : ((J.filter (fun j ↦ bad j y)).card : ℝ) =
          ∑ j ∈ J, {y' : D | bad j y'}.indicator (fun _ ↦ (1 : ℝ)) y := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : bad j y <;> simp [hj]
      rw [← hcard_bad]
      dsimp only [qy]
      have hJ0 : (J.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ_pos.ne'
      have hsplitR : ((J.filter (fun j ↦ good j y)).card : ℝ) +
          ((J.filter (fun j ↦ bad j y)).card : ℝ) = (J.card : ℝ) := by exact_mod_cast hsplit
      field_simp [hJ0]
      linarith
    have hint_bad : ∀ j ∈ J,
        Integrable ({y' : D | bad j y'}.indicator (fun _ ↦ (1 : ℝ))) νW := fun j _ ↦
      (integrable_const (1 : ℝ)).indicator (hbad_meas j)
    have h_int_sub : ∫ y, (1 - qy y) ∂νW < 1 / 20 := by
      rw [h1_sub, integral_div, integral_finsetSum _ hint_bad]
      have hsum_lt : ∑ j ∈ J, ∫ y, {y' : D | bad j y'}.indicator (fun _ ↦ (1 : ℝ)) y ∂νW <
          (J.card : ℝ) * (1 / 20) := by
        calc ∑ j ∈ J, ∫ y, {y' : D | bad j y'}.indicator (fun _ ↦ (1 : ℝ)) y ∂νW
            = ∑ j ∈ J, (νW {y' | bad j y'}).toReal := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have h_ind : (fun x : D ↦ {y' | bad j y'}.indicator (fun _ ↦ (1 : ℝ)) x) =
                  {y' | bad j y'}.indicator 1 := rfl
              rw [h_ind, integral_indicator_one (hbad_meas j), Measure.real]
          _ < ∑ _j ∈ J, (1 / 20 : ℝ) := Finset.sum_lt_sum_of_nonempty
              (Finset.card_pos.mp hJ_pos) (fun j hj ↦ hbad_prob j hj)
          _ = (J.card : ℝ) * (1 / 20) := by simp
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hJ_pos)]
      linarith
    rw [integral_sub (integrable_const 1) hqy_int, integral_const, smul_eq_mul] at h_int_sub
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at h_int_sub
    linarith
  let S_pair (j l : Fin M) : Set D :=
    {z : D | ‖(ψ (FAlg.toEAlg (x j) - FAlg.toEAlg (x l)) z : ℂ) - 1‖ ≤ 4 * ρ}
  have hS_pair_meas : ∀ j l, MeasurableSet (S_pair j l) := fun j l ↦
    measurableSet_le
      (((ψ _).continuous.measurable.sub measurable_const).norm) measurable_const
  have hψ_smul_one : ∀ (u : KAlg) (z : D), ψ 1 (u • z) = ψ (KAlg.toEAlg u) z := by
    intro u z
    change ((u • z : D) 1 : ℂ) = (z (KAlg.toEAlg u) : ℂ)
    simp [smul_D_apply]
  have h_ae_lower : ∀ᵐ y ∂νW,
      (qy y) ^ 2 * (J.card : ℝ) ^ 2 / (m : ℝ) ^ 2 - (J.card : ℝ) ≤
        ∑ j ∈ J, ∑ l ∈ J.erase j, (((κY y).map b) (S_pair j l)).toReal := by
    filter_upwards [hH_eq] with y ⟨c_y, hc_inj, hc_mass, hc_cov, hH_val⟩
    have h_map_eq : ∀ j l,
        (((κY y).map b) (S_pair j l)).toReal =
          (1 / (m : ℝ)) * ∑ a : Fin m, if c_y a ∈ S_pair j l then (1 : ℝ) else 0 := by
      intro j l
      rw [Measure.map_apply hb_meas (hS_pair_meas j l)]
      have h_eq_set : b ⁻¹' S_pair j l =ᵐ[κY y]
          ⋃ a ∈ (Finset.univ.filter (fun a : Fin m ↦ c_y a ∈ S_pair j l)),
            {z : D | b z = c_y a} := by
        filter_upwards [hc_cov] with z ⟨a, ha⟩
        change (z ∈ b ⁻¹' S_pair j l) =
          (z ∈ ⋃ a ∈ (Finset.univ.filter (fun a : Fin m ↦ c_y a ∈ S_pair j l)),
            {z : D | b z = c_y a})
        rw [Set.mem_preimage, Set.mem_iUnion]
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq, ha]
        exact propext ⟨fun hz ↦ ⟨a, hz, rfl⟩,
          fun ⟨a', ha', ha_eq⟩ ↦ by rw [← hc_inj ha_eq] at ha'; exact ha'⟩
      rw [measure_congr h_eq_set, measure_biUnion_finset]
      · rw [ENNReal.toReal_sum (fun a _ ↦ by rw [hc_mass a]; exact ENNReal.ofReal_ne_top)]
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs
        · rw [hc_mass a, ENNReal.toReal_ofReal (by positivity), mul_one]
        · simp
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        exact hne (hc_inj (hz₁.symm.trans hz₂))
      · intro a _
        exact (hb_meas (measurableSet_singleton (c_y a)))
    simp_rw [h_map_eq, ← Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := J.erase _)]
    rw [Finset.sum_comm]
    have h_a_bound : ∀ a : Fin m,
        (qy y) ^ 2 * (J.card : ℝ) ^ 2 / (m : ℝ) ^ 2 - (J.card : ℝ) ≤
          ∑ j ∈ J, ∑ l ∈ J.erase j, if c_y a ∈ S_pair j l then (1 : ℝ) else 0 := by
      intro a
      let G := J.filter (fun j ↦ good j y)
      have h_perm_j : ∀ j ∈ G, ∃ (π π' : Equiv.Perm (Fin m)),
          ‖(ψ 1 (k j • c_y a) : ℂ) - (ψ 1 (k j₀ • c_y (π a)) : ℂ)‖ < ρ ∧
          ‖(ψ 1 (k' j • c_y a) : ℂ) - (ψ 1 (k' j₀ • c_y (π' a)) : ℂ)‖ < ρ := by
        intro j hj
        have hj_good : good j y := (Finset.mem_filter.mp hj).2
        have h_lt1 : ∀ i : Fin m, ‖∑ a' : Fin m, (ψ 1 (k j • c_y a') : ℂ) ^ (i.val + 1) -
            ∑ a' : Fin m, (ψ 1 (k j₀ • c_y a') : ℂ) ^ (i.val + 1)‖ < s := by
          intro i
          rw [← (hH_val j i).1, ← (hH_val j₀ i).1]
          by_contra hle
          exact hj_good ⟨i, Or.inl (not_lt.mp hle)⟩
        have h_lt2 : ∀ i : Fin m, ‖∑ a' : Fin m, (ψ 1 (k' j • c_y a') : ℂ) ^ (i.val + 1) -
            ∑ a' : Fin m, (ψ 1 (k' j₀ • c_y a') : ℂ) ^ (i.val + 1)‖ < s := by
          intro i
          rw [← (hH_val j i).2, ← (hH_val j₀ i).2]
          by_contra hle
          exact hj_good ⟨i, Or.inr (not_lt.mp hle)⟩
        obtain ⟨π, hπ⟩ := hperm (fun a' ↦ (k j • c_y a' : D) 1)
          (fun a' ↦ (k j₀ • c_y a' : D) 1) h_lt1
        obtain ⟨π', hπ'⟩ := hperm (fun a' ↦ (k' j • c_y a' : D) 1)
          (fun a' ↦ (k' j₀ • c_y a' : D) 1) h_lt2
        exact ⟨π, π', hπ a, hπ' a⟩
      choose π_fn π'_fn hπ_fn using h_perm_j
      let box (j : Fin M) : Fin m × Fin m :=
        if hj : j ∈ G then (π_fn j hj a, π'_fn j hj a) else (⟨0, hm_pos⟩, ⟨0, hm_pos⟩)
      have h_same_box : ∀ j ∈ G, ∀ l ∈ G, box j = box l → c_y a ∈ S_pair j l := by
        intro j hj l hl hbox
        have hbox' : π_fn j hj a = π_fn l hl a ∧ π'_fn j hj a = π'_fn l hl a := by
          simpa [box, hj, hl] using hbox
        have h1 : ‖(ψ 1 (k j • c_y a) : ℂ) - (ψ 1 (k l • c_y a) : ℂ)‖ < 2 * ρ := by
          calc ‖(ψ 1 (k j • c_y a) : ℂ) - (ψ 1 (k l • c_y a) : ℂ)‖
              ≤ ‖(ψ 1 (k j • c_y a) : ℂ) - (ψ 1 (k j₀ • c_y (π_fn j hj a)) : ℂ)‖ +
                ‖(ψ 1 (k j₀ • c_y (π_fn l hl a)) : ℂ) - (ψ 1 (k l • c_y a) : ℂ)‖ := by
                rw [hbox'.1]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < ρ + ρ := add_lt_add (hπ_fn j hj).1 (by rw [norm_sub_rev]; exact (hπ_fn l hl).1)
            _ = 2 * ρ := by ring
        have h2 : ‖(ψ 1 (k' j • c_y a) : ℂ) - (ψ 1 (k' l • c_y a) : ℂ)‖ < 2 * ρ := by
          calc ‖(ψ 1 (k' j • c_y a) : ℂ) - (ψ 1 (k' l • c_y a) : ℂ)‖
              ≤ ‖(ψ 1 (k' j • c_y a) : ℂ) - (ψ 1 (k' j₀ • c_y (π'_fn j hj a)) : ℂ)‖ +
                ‖(ψ 1 (k' j₀ • c_y (π'_fn l hl a)) : ℂ) - (ψ 1 (k' l • c_y a) : ℂ)‖ := by
                rw [hbox'.2]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < ρ + ρ := add_lt_add (hπ_fn j hj).2 (by rw [norm_sub_rev]; exact (hπ_fn l hl).2)
            _ = 2 * ρ := by ring
        have h_prod_eq : ∀ j' : Fin M,
            (ψ (FAlg.toEAlg (x j')) (c_y a) : ℂ) =
              (ψ 1 (k j' • c_y a) : ℂ) * (ψ 1 (k' j' • c_y a) : ℂ) := by
          intro j'
          rw [hψ_smul_one, hψ_smul_one, ← hk_sum j']
          have h_add : (c_y a) (KAlg.toEAlg (k j') + KAlg.toEAlg (k' j')) =
              (c_y a) (KAlg.toEAlg (k j')) * (c_y a) (KAlg.toEAlg (k' j')) :=
            map_mul (c_y a).toMonoidHom
              (Multiplicative.ofAdd (KAlg.toEAlg (k j')))
              (Multiplicative.ofAdd (KAlg.toEAlg (k' j')))
          simp only [ψ_apply, h_add, Circle.coe_mul]
        have h_diff_norm :
            ‖(ψ (FAlg.toEAlg (x j) - FAlg.toEAlg (x l)) (c_y a) : ℂ) - 1‖ =
              ‖(ψ (FAlg.toEAlg (x j)) (c_y a) : ℂ) - (ψ (FAlg.toEAlg (x l)) (c_y a) : ℂ)‖ := by
          have h_add_neg : (c_y a) (FAlg.toEAlg (x j) - FAlg.toEAlg (x l)) =
              (c_y a) (FAlg.toEAlg (x j)) * ((c_y a) (FAlg.toEAlg (x l)))⁻¹ := by
            rw [sub_eq_add_neg]
            exact (map_mul (c_y a).toMonoidHom
              (Multiplicative.ofAdd (FAlg.toEAlg (x j)))
              (Multiplicative.ofAdd (-FAlg.toEAlg (x l)))).trans
              (congrArg ((c_y a) (FAlg.toEAlg (x j)) * ·)
                (map_inv (c_y a).toMonoidHom (Multiplicative.ofAdd (FAlg.toEAlg (x l)))))
          have h_sub : (ψ (FAlg.toEAlg (x j) - FAlg.toEAlg (x l)) (c_y a) : ℂ) =
              (ψ (FAlg.toEAlg (x j)) (c_y a) : ℂ) *
                ((ψ (FAlg.toEAlg (x l)) (c_y a) : ℂ))⁻¹ := by
            simp only [ψ_apply, h_add_neg, Circle.coe_mul, Circle.coe_inv]
          rw [h_sub]
          have h_unit : ‖(ψ (FAlg.toEAlg (x l)) (c_y a) : ℂ)‖ = 1 := Circle.norm_coe _
          calc ‖(ψ (FAlg.toEAlg (x j)) (c_y a) : ℂ) *
                  ((ψ (FAlg.toEAlg (x l)) (c_y a) : ℂ))⁻¹ - 1‖
              = ‖((ψ (FAlg.toEAlg (x j)) (c_y a) : ℂ) -
                    (ψ (FAlg.toEAlg (x l)) (c_y a) : ℂ)) *
                  ((ψ (FAlg.toEAlg (x l)) (c_y a) : ℂ))⁻¹‖ := by
                  congr 1; field_simp [norm_ne_zero_iff.mp (by rw [h_unit]; norm_num)]
            _ = ‖(ψ (FAlg.toEAlg (x j)) (c_y a) : ℂ) -
                  (ψ (FAlg.toEAlg (x l)) (c_y a) : ℂ)‖ * 1 := by
                  rw [norm_mul, norm_inv, h_unit, inv_one]
            _ = _ := mul_one _
        change ‖(ψ (FAlg.toEAlg (x j) - FAlg.toEAlg (x l)) (c_y a) : ℂ) - 1‖ ≤ 4 * ρ
        rw [h_diff_norm, h_prod_eq j, h_prod_eq l]
        have hu1 : ‖(ψ 1 (k j • c_y a) : ℂ)‖ = 1 := Circle.norm_coe _
        have hu2 : ‖(ψ 1 (k' l • c_y a) : ℂ)‖ = 1 := Circle.norm_coe _
        have h_tri : ‖(ψ 1 (k j • c_y a) : ℂ) * (ψ 1 (k' j • c_y a) : ℂ) -
              (ψ 1 (k l • c_y a) : ℂ) * (ψ 1 (k' l • c_y a) : ℂ)‖ ≤
            ‖(ψ 1 (k j • c_y a) : ℂ)‖ * ‖(ψ 1 (k' j • c_y a) : ℂ) - (ψ 1 (k' l • c_y a) : ℂ)‖ +
            ‖(ψ 1 (k j • c_y a) : ℂ) - (ψ 1 (k l • c_y a) : ℂ)‖ * ‖(ψ 1 (k' l • c_y a) : ℂ)‖ := by
          calc _ = ‖(ψ 1 (k j • c_y a) : ℂ) * ((ψ 1 (k' j • c_y a) : ℂ) -
                      (ψ 1 (k' l • c_y a) : ℂ)) +
                    ((ψ 1 (k j • c_y a) : ℂ) - (ψ 1 (k l • c_y a) : ℂ)) *
                      (ψ 1 (k' l • c_y a) : ℂ)‖ := by ring_nf
            _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        rw [hu1, hu2, one_mul, mul_one] at h_tri
        linarith
      let Gp (p : Fin m × Fin m) : Finset (Fin M) := G.filter (fun j ↦ box j = p)
      have h_cs : ((G.card : ℝ) ^ 2) ≤
          (m : ℝ) ^ 2 * ∑ p : Fin m × Fin m, ((Gp p).card : ℝ) ^ 2 := by
        have hsum_card : (G.card : ℝ) = ∑ p : Fin m × Fin m, ((Gp p).card : ℝ) := by
          norm_cast
          rw [← Finset.card_biUnion]
          · congr 1; ext j; simp [Gp]
          · intro p₁ _ p₂ _ hp
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            exact hp ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
        rw [hsum_card]
        have h_sq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m × Fin m)))
          (f := fun p ↦ ((Gp p).card : ℝ))
        simpa [Fintype.card_prod, Fintype.card_fin, sq] using h_sq
      have h_pair_le : ∑ p : Fin m × Fin m, (((Gp p).card : ℝ) ^ 2 - ((Gp p).card : ℝ)) ≤
          ∑ j ∈ J, ∑ l ∈ J.erase j, if c_y a ∈ S_pair j l then (1 : ℝ) else 0 := by
        have h_sub_eq : ∀ p, ((Gp p).card : ℝ) ^ 2 - ((Gp p).card : ℝ) =
            ∑ j ∈ Gp p, ∑ l ∈ (Gp p).erase j, (1 : ℝ) := by
          intro p
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          have h_er : ∑ j ∈ Gp p, (((Gp p).erase j).card : ℝ) =
              ((Gp p).card : ℝ) * (((Gp p).card : ℝ) - 1) := by
            have h1 : ∀ j ∈ Gp p, (((Gp p).erase j).card : ℝ) = ((Gp p).card : ℝ) - 1 := by
              intro j hj
              rw [Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩),
                Nat.cast_one]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
          rw [h_er]; ring
        simp_rw [h_sub_eq]
        have h_bij : ∑ p : Fin m × Fin m, ∑ j ∈ Gp p, ∑ l ∈ (Gp p).erase j, (1 : ℝ) =
            ∑ j ∈ G, ∑ l ∈ G.erase j, if box j = box l then (1 : ℝ) else 0 := by
          have h1 : ∀ p, ∑ j ∈ Gp p, ∑ l ∈ (Gp p).erase j, (1 : ℝ) =
              ∑ j ∈ Gp p, ∑ l ∈ G.erase j, if box j = box l then (1 : ℝ) else 0 := by
            intro p
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hboxj : box j = p := (Finset.mem_filter.mp hj).2
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext l
            simp only [Finset.mem_erase, Finset.mem_filter, Gp, hboxj]
            exact ⟨fun ⟨hne, hlG, hbl⟩ ↦ ⟨⟨hne, hlG⟩, hbl.symm⟩,
              fun ⟨⟨hne, hlG⟩, hbl⟩ ↦ ⟨hne, hlG, hbl.symm⟩⟩
          simp_rw [h1]
          rw [← Finset.sum_biUnion]
          · congr 1; ext j; simp [Gp]
          · intro p₁ _ p₂ _ hp
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            exact hp ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
        rw [h_bij]
        have h_G_le :
            ∑ j ∈ G, ∑ l ∈ G.erase j, (if box j = box l then (1 : ℝ) else 0) ≤
              ∑ j ∈ G, ∑ l ∈ G.erase j, (if c_y a ∈ S_pair j l then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun l hl ↦ ?_
          by_cases hbox : box j = box l
          · have hlG : l ∈ G := (Finset.mem_erase.mp hl).2
            rw [ite_eq_left hbox, ite_eq_left (h_same_box j hj l hlG hbox)]
          · rw [ite_eq_right hbox]; split_ifs <;> norm_num
        have h_G_sub :
            ∑ j ∈ G, ∑ l ∈ G.erase j, (if c_y a ∈ S_pair j l then (1 : ℝ) else 0) ≤
              ∑ j ∈ J, ∑ l ∈ J.erase j, (if c_y a ∈ S_pair j l then (1 : ℝ) else 0) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)).trans ?_
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase j (Finset.filter_subset _ _))
            (fun _ _ _ ↦ by split_ifs <;> norm_num)
        exact h_G_le.trans h_G_sub
      have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      have hG_sum : ∑ p : Fin m × Fin m, ((Gp p).card : ℝ) = (G.card : ℝ) := by
        norm_cast
        rw [← Finset.card_biUnion]
        · congr 1; ext j; simp [Gp]
        · intro p₁ _ p₂ _ hp
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          exact hp ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
      have hG_eq : (G.card : ℝ) = qy y * (J.card : ℝ) := by
        dsimp only [qy, G]
        field_simp [Nat.cast_ne_zero.mpr hJ_pos.ne']
      calc (qy y) ^ 2 * (J.card : ℝ) ^ 2 / (m : ℝ) ^ 2 - (J.card : ℝ)
          = (G.card : ℝ) ^ 2 / (m : ℝ) ^ 2 - (J.card : ℝ) := by rw [hG_eq]; ring
        _ ≤ (∑ p : Fin m × Fin m, ((Gp p).card : ℝ) ^ 2) - (G.card : ℝ) := by
            have h1 : (G.card : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤
                ∑ p : Fin m × Fin m, ((Gp p).card : ℝ) ^ 2 :=
              (div_le_iff₀' hm2_pos).mpr h_cs
            have h2 : (G.card : ℝ) ≤ (J.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_filter_le _ _)
            linarith
        _ = ∑ p : Fin m × Fin m, (((Gp p).card : ℝ) ^ 2 - ((Gp p).card : ℝ)) := by
            rw [Finset.sum_sub_distrib, hG_sum]
        _ ≤ _ := h_pair_le
    calc (qy y) ^ 2 * (J.card : ℝ) ^ 2 / (m : ℝ) ^ 2 - (J.card : ℝ)
        = (1 / (m : ℝ)) * ∑ _a : Fin m,
            ((qy y) ^ 2 * (J.card : ℝ) ^ 2 / (m : ℝ) ^ 2 - (J.card : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
      _ ≤ (1 / (m : ℝ)) * ∑ a : Fin m,
            ∑ j ∈ J, ∑ l ∈ J.erase j, if c_y a ∈ S_pair j l then (1 : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ h_a_bound a) (by positivity)
  have h_rhs_int :
      ∫ y, (∑ j ∈ J, ∑ l ∈ J.erase j, (((κY y).map b) (S_pair j l)).toReal) ∂νW =
        ∑ j ∈ J, ∑ l ∈ J.erase j, ((νW.map b) (S_pair j l)).toReal := by
    have h_each : ∀ j l,
        ∫ y, (((κY y).map b) (S_pair j l)).toReal ∂νW = ((νW.map b) (S_pair j l)).toReal := by
      intro j l
      have h_eq_y : (fun y ↦ (((κY y).map b) (S_pair j l)).toReal) =
          fun y ↦ (κY y (b ⁻¹' S_pair j l)).toReal := by
        ext y; rw [Measure.map_apply hb_meas (hS_pair_meas j l)]
      rw [h_eq_y, Measure.map_apply hb_meas (hS_pair_meas j l)]
      have h_lint : ∫⁻ y, κY y (b ⁻¹' S_pair j l) ∂νW = νW (b ⁻¹' S_pair j l) := by
        have h_comp_apply := congrArg (fun μ' : Measure D ↦ μ' (b ⁻¹' S_pair j l)) hcomp
        rw [Measure.bind_apply (hb_meas (hS_pair_meas j l))
          (ProbabilityTheory.Kernel.aemeasurable _)] at h_comp_apply
        simpa using h_comp_apply
      rw [← h_lint]
      have hmeas_k : Measurable (fun y ↦ κY y (b ⁻¹' S_pair j l)) :=
        ((Measure.measurable_coe (hb_meas (hS_pair_meas j l))).comp
          (ProbabilityTheory.Kernel.measurable κY)).mono Y.le le_rfl
      rw [integral_toReal hmeas_k.aemeasurable (ae_of_all _ fun y ↦ measure_lt_top _ _)]
    have hint : ∀ j ∈ J, Integrable
        (fun y ↦ ∑ l ∈ J.erase j, (((κY y).map b) (S_pair j l)).toReal) νW := by
      intro j _
      refine integrable_finsetSum _ fun l _ ↦ ?_
      have hmeas_k : Measurable (fun y ↦ (((κY y).map b) (S_pair j l)).toReal) := by
        have h_eq_y : (fun y ↦ (((κY y).map b) (S_pair j l)).toReal) =
            fun y ↦ (κY y (b ⁻¹' S_pair j l)).toReal := by
          ext y; rw [Measure.map_apply hb_meas (hS_pair_meas j l)]
        rw [h_eq_y]
        exact (((Measure.measurable_coe (hb_meas (hS_pair_meas j l))).comp
          (ProbabilityTheory.Kernel.measurable κY)).mono Y.le le_rfl).ennreal_toReal
      exact Integrable.of_bound hmeas_k.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp [prob_le_one]))
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ ?_]
    · exact Finset.sum_congr rfl fun l _ ↦ h_each j l
    · have hmeas_k : Measurable (fun y ↦ (((κY y).map b) (S_pair j l)).toReal) := by
        have h_eq_y : (fun y ↦ (((κY y).map b) (S_pair j l)).toReal) =
            fun y ↦ (κY y (b ⁻¹' S_pair j l)).toReal := by
          ext y; rw [Measure.map_apply hb_meas (hS_pair_meas j l)]
        rw [h_eq_y]
        exact (((Measure.measurable_coe (hb_meas (hS_pair_meas j l))).comp
          (ProbabilityTheory.Kernel.measurable κY)).mono Y.le le_rfl).ennreal_toReal
      exact Integrable.of_bound hmeas_k.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp [prob_le_one]))
  have hq2_int : Integrable (fun y ↦ (qy y) ^ 2) νW :=
    Integrable.of_bound (hqy_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hqy_bd y).1 (hqy_bd y).2)
  have h_lhs_int : Integrable
      (fun y ↦ (qy y) ^ 2 * (J.card : ℝ) ^ 2 / (m : ℝ) ^ 2 - (J.card : ℝ)) νW :=
    ((hq2_int.mul_const _).div_const _).sub (integrable_const _)
  have h_rhs_int_full : Integrable
      (fun y ↦ ∑ j ∈ J, ∑ l ∈ J.erase j, (((κY y).map b) (S_pair j l)).toReal) νW := by
    refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ ?_
    have hmeas_k : Measurable (fun y ↦ (((κY y).map b) (S_pair j l)).toReal) := by
      have h_eq_y : (fun y ↦ (((κY y).map b) (S_pair j l)).toReal) =
          fun y ↦ (κY y (b ⁻¹' S_pair j l)).toReal := by
        ext y; rw [Measure.map_apply hb_meas (hS_pair_meas j l)]
      rw [h_eq_y]
      exact (((Measure.measurable_coe (hb_meas (hS_pair_meas j l))).comp
        (ProbabilityTheory.Kernel.measurable κY)).mono Y.le le_rfl).ennreal_toReal
    exact Integrable.of_bound hmeas_k.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp [prob_le_one]))
  have h_int_ineq := integral_mono_ae h_lhs_int h_rhs_int_full h_ae_lower
  rw [h_rhs_int] at h_int_ineq
  have h_jensen : (∫ y, qy y ∂νW) ^ 2 ≤ ∫ y, (qy y) ^ 2 ∂νW := by
    have h_var : 0 ≤ ∫ y, (qy y - ∫ y', qy y' ∂νW) ^ 2 ∂νW :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h_exp : (fun y ↦ (qy y - ∫ y', qy y' ∂νW) ^ 2) =
        fun y ↦ (qy y) ^ 2 - (2 * ∫ y', qy y' ∂νW) * qy y + (∫ y', qy y' ∂νW) ^ 2 := by
      ext y; ring
    have h1 := integral_add (hq2_int.sub (hqy_int.const_mul (2 * ∫ y', qy y' ∂νW)))
      (integrable_const ((∫ y', qy y' ∂νW) ^ 2))
    have h2 := integral_sub hq2_int (hqy_int.const_mul (2 * ∫ y', qy y' ∂νW))
    have h3 := integral_const_mul (μ := νW) (2 * ∫ y', qy y' ∂νW) qy
    have h4 : (∫ _y : D, (∫ y', qy y' ∂νW) ^ 2 ∂νW) = (∫ y', qy y' ∂νW) ^ 2 := by simp
    simp only [Pi.sub_apply] at h1 h2
    rw [h_exp] at h_var
    linarith only [h_var, h1, h2, h3, h4]
  have h_upper_sum :
      ∑ j ∈ J, ∑ l ∈ J.erase j, ((νW.map b) (S_pair j l)).toReal <
        (J.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) := by
    have h_each_lt : ∀ j ∈ J, ∀ l ∈ J.erase j,
        ((νW.map b) (S_pair j l)).toReal < 1 / (4 * (m : ℝ) ^ 2) := by
      intro j hj l hl
      have hlJ : l ∈ J := Finset.mem_of_mem_erase hl
      have hne : j ≠ l := (Finset.mem_erase.mp hl).1.symm
      have h_lt := h_upper j hj l hlJ hne
      have h_ne_top : (1 / (4 * (m : ℝ≥0∞) ^ 2)) ≠ ⊤ :=
        ENNReal.div_ne_top (by norm_num) (by positivity)
      have h1 := ENNReal.toReal_strict_mono h_ne_top h_lt
      exact h1.trans_eq (by rw [ENNReal.toReal_div]; norm_num)
    have h_nonempty : ∃ p ∈ J.sigma (fun j ↦ J.erase j), True := by
      have h2 : 2 ≤ J.card := by nlinarith [hm_pos]
      obtain ⟨j, hj, l, hl, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
      exact ⟨⟨j, l⟩, Finset.mem_sigma.mpr ⟨hj, Finset.mem_erase.mpr ⟨hne.symm, hl⟩⟩, trivial⟩
    have h_sigma :
        ∑ j ∈ J, ∑ l ∈ J.erase j, ((νW.map b) (S_pair j l)).toReal =
          ∑ p ∈ J.sigma (fun j ↦ J.erase j), ((νW.map b) (S_pair p.1 p.2)).toReal :=
      Finset.sum_sigma' J (fun j ↦ J.erase j)
        (fun j l ↦ ((νW.map b) (S_pair j l)).toReal)
    calc ∑ j ∈ J, ∑ l ∈ J.erase j, ((νW.map b) (S_pair j l)).toReal
        = ∑ p ∈ J.sigma (fun j ↦ J.erase j), ((νW.map b) (S_pair p.1 p.2)).toReal := h_sigma
      _ < ∑ _p ∈ J.sigma (fun j ↦ J.erase j), (1 / (4 * (m : ℝ) ^ 2)) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨h_nonempty.choose, h_nonempty.choose_spec.1⟩ ?_
          intro p hp
          exact h_each_lt p.1 (Finset.mem_sigma.mp hp).1 p.2 (Finset.mem_sigma.mp hp).2
      _ ≤ (J.card : ℝ) ^ 2 * (1 / (4 * (m : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_le : (J.sigma (fun j ↦ J.erase j)).card ≤ J.card ^ 2 := by
            rw [Finset.card_sigma]
            calc ∑ j ∈ J, (J.erase j).card ≤ ∑ _j ∈ J, J.card :=
                  Finset.sum_le_sum fun j _ ↦ Finset.card_erase_le
              _ = J.card ^ 2 := by simp [sq]
          exact_mod_cast hcard_le
      _ = (J.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) := by ring
  rw [integral_sub ((hq2_int.mul_const _).div_const _) (integrable_const _),
    integral_div, integral_mul_const, integral_const, smul_eq_mul] at h_int_ineq
  simp only [Measure.real, measure_univ, ENNReal.toReal_one] at h_int_ineq
  have h361 : (361 / 400 : ℝ) < ∫ y, (qy y) ^ 2 ∂νW := by
    have h1 : (19 / 20 : ℝ) ^ 2 < (∫ y, qy y ∂νW) ^ 2 := by
      have hnn : (0 : ℝ) ≤ 19 / 20 := by norm_num
      nlinarith only [hqy_exp, hnn]
    have h2 : (361 / 400 : ℝ) = (19 / 20 : ℝ) ^ 2 := by norm_num
    linarith only [h1, h2, h_jensen]
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have h_final1 : (361 / 400 : ℝ) * (J.card : ℝ) ^ 2 / (m : ℝ) ^ 2 - (J.card : ℝ) <
      (J.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) := by
    have h1 : (361 / 400 : ℝ) * (J.card : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤
        (∫ y, (qy y) ^ 2 ∂νW) * (J.card : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h361.le (sq_nonneg _)) hm2_pos.le
    linarith only [h1, h_int_ineq, h_upper_sum]
  have h_eq_rhs : (J.card : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) =
      (1 / 4 : ℝ) * ((J.card : ℝ) ^ 2 / (m : ℝ) ^ 2) := by ring
  rw [h_eq_rhs] at h_final1
  have hJ_real : 10 * (m : ℝ) ^ 2 ≤ (J.card : ℝ) := by exact_mod_cast hJ_card
  have h_final2 : (261 / 400 : ℝ) * (J.card : ℝ) ^ 2 < (J.card : ℝ) * (m : ℝ) ^ 2 := by
    simp_rw [mul_div_assoc] at h_final1
    have h1 : (261 / 400 : ℝ) * ((J.card : ℝ) ^ 2 / (m : ℝ) ^ 2) < (J.card : ℝ) := by
      linarith only [h_final1]
    rw [mul_div_assoc'] at h1
    exact (div_lt_iff₀ hm2_pos).mp h1
  have h_final3 : (261 / 400 : ℝ) * (10 * (m : ℝ) ^ 2) * (J.card : ℝ) ≤
      (261 / 400 : ℝ) * (J.card : ℝ) ^ 2 := by
    have hJ_nn : (0 : ℝ) ≤ (J.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hJ_real, hJ_nn]
  have h_final4 : (261 / 40 : ℝ) * ((J.card : ℝ) * (m : ℝ) ^ 2) <
      (J.card : ℝ) * (m : ℝ) ^ 2 := by
    linarith only [h_final2, h_final3]
  have h_pos_prod : (0 : ℝ) < (J.card : ℝ) * (m : ℝ) ^ 2 :=
    mul_pos (Nat.cast_pos.mpr hJ_pos) hm2_pos
  linarith only [h_final4, h_pos_prod]

private lemma l2_diff_bound_of_approx {Y : KAlgFactor} {μ_W : Measure D}
    [IsProbabilityMeasure μ_W] {m q : ℕ}
    {H : Fin m → D → ℂ} (hH_sm : ∀ i, StronglyMeasurable[Y.m] (H i))
    (hH_bd : ∀ i y, ‖H i y‖ ≤ (m : ℝ))
    {Hr : Fin q → Fin m → D → ℂ}
    (hHr_sm : ∀ r i, StronglyMeasurable[Y.m] (Hr r i))
    {M_Hr : ℝ} (hHr_bd : ∀ r i y, ‖Hr r i y‖ ≤ M_Hr)
    {k₁ k₂ k₁' k₂' : KAlg} {b₁ b₂ b₁' b₂' : Fin q → ℂ}
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hb1 : ∀ r, ‖b₁ r‖ ≤ B) (hb2 : ∀ r, ‖b₂ r‖ ≤ B)
    (hb1' : ∀ r, ‖b₁' r‖ ≤ B) (hb2' : ∀ r, ‖b₂' r‖ ≤ B)
    {τ : ℝ}
    (h_cross : ∀ y : D,
      (∑ i : Fin m, ‖∑ r : Fin q, (b₁ r - b₂ r) * Hr r i y‖ ^ 2) < τ ^ 2 ∧
      (∑ i : Fin m, ‖∑ r : Fin q, (b₁' r - b₂' r) * Hr r i y‖ ^ 2) < τ ^ 2)
    (herr1 : (∫ y, ∑ i : Fin m,
      (‖H i (k₁ • y) - ∑ r : Fin q, b₁ r * Hr r i y‖ ^ 2 +
       ‖H i (k₁' • y) - ∑ r : Fin q, b₁' r * Hr r i y‖ ^ 2) ∂μ_W) < τ ^ 2)
    (herr2 : (∫ y, ∑ i : Fin m,
      (‖H i (k₂ • y) - ∑ r : Fin q, b₂ r * Hr r i y‖ ^ 2 +
       ‖H i (k₂' • y) - ∑ r : Fin q, b₂' r * Hr r i y‖ ^ 2) ∂μ_W) < τ ^ 2) :
    (∫ y, ∑ i : Fin m, (‖H i (k₁ • y) - H i (k₂ • y)‖ ^ 2 +
      ‖H i (k₁' • y) - H i (k₂' • y)‖ ^ 2) ∂μ_W) < 18 * τ ^ 2 := by
  have h_tri3' : ∀ a b c1 c2 : ℂ, ‖a - b‖ ^ 2 ≤
      3 * (‖a - c1‖ ^ 2 + ‖c1 - c2‖ ^ 2 + ‖b - c2‖ ^ 2) := by
    intro a b c1 c2
    have h_id : a - b = (a - c1) + (c1 - c2) + (c2 - b) := by ring
    have h_norm : ‖a - b‖ ≤ ‖a - c1‖ + ‖c1 - c2‖ + ‖b - c2‖ := by
      rw [h_id]
      calc ‖(a - c1) + (c1 - c2) + (c2 - b)‖
          ≤ ‖(a - c1) + (c1 - c2)‖ + ‖c2 - b‖ := norm_add_le _ _
        _ ≤ ‖a - c1‖ + ‖c1 - c2‖ + ‖b - c2‖ := by
            gcongr
            · exact norm_add_le _ _
            · rw [norm_sub_rev]
    have h_sq : (‖a - c1‖ + ‖c1 - c2‖ + ‖b - c2‖) ^ 2 ≤
        3 * (‖a - c1‖ ^ 2 + ‖c1 - c2‖ ^ 2 + ‖b - c2‖ ^ 2) := by
      nlinarith only [sq_nonneg (‖a - c1‖ - ‖c1 - c2‖), sq_nonneg (‖a - c1‖ - ‖b - c2‖),
        sq_nonneg (‖c1 - c2‖ - ‖b - c2‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h_norm 2).trans h_sq
  let t1 (y : D) (i : Fin m) : ℝ :=
    ‖H i (k₁ • y) - ∑ r : Fin q, b₁ r * Hr r i y‖ ^ 2 +
    ‖H i (k₁' • y) - ∑ r : Fin q, b₁' r * Hr r i y‖ ^ 2
  let t2 (y : D) (i : Fin m) : ℝ :=
    ‖H i (k₂ • y) - ∑ r : Fin q, b₂ r * Hr r i y‖ ^ 2 +
    ‖H i (k₂' • y) - ∑ r : Fin q, b₂' r * Hr r i y‖ ^ 2
  have h_pt : ∀ y : D,
      (∑ i : Fin m, (‖H i (k₁ • y) - H i (k₂ • y)‖ ^ 2 +
        ‖H i (k₁' • y) - H i (k₂' • y)‖ ^ 2)) ≤
      3 * ((∑ i : Fin m, t1 y i) + (∑ i : Fin m, t2 y i) + 2 * τ ^ 2) := by
    intro y
    have h1 := (h_cross y).1.le
    have h2 := (h_cross y).2.le
    have h_each_i : ∀ i : Fin m,
        ‖H i (k₁ • y) - H i (k₂ • y)‖ ^ 2 + ‖H i (k₁' • y) - H i (k₂' • y)‖ ^ 2 ≤
        3 * (t1 y i + t2 y i +
          ‖∑ r, (b₁ r - b₂ r) * Hr r i y‖ ^ 2 +
          ‖∑ r, (b₁' r - b₂' r) * Hr r i y‖ ^ 2) := by
      intro i
      have hs1 : (∑ r : Fin q, b₁ r * Hr r i y) - (∑ r : Fin q, b₂ r * Hr r i y) =
          ∑ r : Fin q, (b₁ r - b₂ r) * Hr r i y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have h_t1 := h_tri3' (H i (k₁ • y)) (H i (k₂ • y))
        (∑ r : Fin q, b₁ r * Hr r i y) (∑ r : Fin q, b₂ r * Hr r i y)
      rw [hs1] at h_t1
      have hs2 : (∑ r : Fin q, b₁' r * Hr r i y) - (∑ r : Fin q, b₂' r * Hr r i y) =
          ∑ r : Fin q, (b₁' r - b₂' r) * Hr r i y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have h_t2 := h_tri3' (H i (k₁' • y)) (H i (k₂' • y))
        (∑ r : Fin q, b₁' r * Hr r i y) (∑ r : Fin q, b₂' r * Hr r i y)
      rw [hs2] at h_t2
      dsimp only [t1, t2]
      linarith only [h_t1, h_t2]
    have h_sum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_each_i i
    rw [Finset.sum_add_distrib] at h_sum_le
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib] at h_sum_le
    rw [Finset.sum_add_distrib]
    linarith only [h1, h2, h_sum_le]
  have h_int_lhs : Integrable
      (fun y ↦ ∑ i : Fin m, (‖H i (k₁ • y) - H i (k₂ • y)‖ ^ 2 +
        ‖H i (k₁' • y) - H i (k₂' • y)‖ ^ 2)) μ_W := by
    refine integrable_finsetSum _ fun i _ ↦ Integrable.add ?_ ?_
    · have hm1 : Measurable (fun y ↦ H i (k₁ • y)) :=
        ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul k₁).measurable
      have hm2 : Measurable (fun y ↦ H i (k₂ • y)) :=
        ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul k₂).measurable
      exact Integrable.of_bound ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable
        ((2 * (m : ℝ)) ^ 2) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖H i (k₁ • y) - H i (k₂ • y)‖ ≤ 2 * (m : ℝ) := by
            calc ‖H i (k₁ • y) - H i (k₂ • y)‖
                ≤ ‖H i (k₁ • y)‖ + ‖H i (k₂ • y)‖ := norm_sub_le _ _
              _ ≤ m + m := add_le_add (hH_bd i _) (hH_bd i _)
              _ = 2 * (m : ℝ) := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
    · have hm1 : Measurable (fun y ↦ H i (k₁' • y)) :=
        ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul k₁').measurable
      have hm2 : Measurable (fun y ↦ H i (k₂' • y)) :=
        ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul k₂').measurable
      exact Integrable.of_bound ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable
        ((2 * (m : ℝ)) ^ 2) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖H i (k₁' • y) - H i (k₂' • y)‖ ≤ 2 * (m : ℝ) := by
            calc ‖H i (k₁' • y) - H i (k₂' • y)‖
                ≤ ‖H i (k₁' • y)‖ + ‖H i (k₂' • y)‖ := norm_sub_le _ _
              _ ≤ m + m := add_le_add (hH_bd i _) (hH_bd i _)
              _ = 2 * (m : ℝ) := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have h_int_one : ∀ (u₁ u₂ : KAlg) (c₁ c₂ : Fin q → ℂ),
      (∀ r, ‖c₁ r‖ ≤ B) → (∀ r, ‖c₂ r‖ ≤ B) →
      Integrable (fun y ↦ ∑ i : Fin m,
        (‖H i (u₁ • y) - ∑ r : Fin q, c₁ r * Hr r i y‖ ^ 2 +
         ‖H i (u₂ • y) - ∑ r : Fin q, c₂ r * Hr r i y‖ ^ 2)) μ_W := by
    intro u₁ u₂ c₁ c₂ hc1 hc2
    have h_bd : ∀ (u : KAlg) (c0 : Fin q → ℂ), (∀ r, ‖c0 r‖ ≤ B) → ∀ i y,
        ‖H i (u • y) - ∑ r : Fin q, c0 r * Hr r i y‖ ≤ m + q * B * M_Hr := by
      intro u c0 hc0 i y
      calc ‖H i (u • y) - ∑ r : Fin q, c0 r * Hr r i y‖
          ≤ ‖H i (u • y)‖ + ‖∑ r : Fin q, c0 r * Hr r i y‖ := norm_sub_le _ _
        _ ≤ m + ∑ r : Fin q, ‖c0 r * Hr r i y‖ := add_le_add (hH_bd i _) (norm_sum_le _ _)
        _ ≤ m + ∑ _r : Fin q, B * M_Hr := by
            gcongr with r
            rw [norm_mul]
            exact mul_le_mul (hc0 r) (hHr_bd r i y) (norm_nonneg _) hB_nn
        _ = m + q * B * M_Hr := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    refine integrable_finsetSum _ fun i _ ↦ Integrable.add ?_ ?_
    · have hm1 : Measurable (fun y ↦ H i (u₁ • y)) :=
        ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul u₁).measurable
      have hm2 : Measurable (fun y ↦ ∑ r : Fin q, c₁ r * Hr r i y) :=
        Finset.measurable_sum _ fun r _ ↦
          measurable_const.mul ((hHr_sm r i).measurable.mono Y.le le_rfl)
      exact Integrable.of_bound ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable
        ((m + q * B * M_Hr) ^ 2) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (h_bd u₁ c₁ hc1 i y) 2)
    · have hm1 : Measurable (fun y ↦ H i (u₂ • y)) :=
        ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul u₂).measurable
      have hm2 : Measurable (fun y ↦ ∑ r : Fin q, c₂ r * Hr r i y) :=
        Finset.measurable_sum _ fun r _ ↦
          measurable_const.mul ((hHr_sm r i).measurable.mono Y.le le_rfl)
      exact Integrable.of_bound ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable
        ((m + q * B * M_Hr) ^ 2) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (h_bd u₂ c₂ hc2 i y) 2)
  have h_int_t1 : Integrable (fun y ↦ ∑ i : Fin m, t1 y i) μ_W :=
    h_int_one k₁ k₁' b₁ b₁' hb1 hb1'
  have h_int_t2 : Integrable (fun y ↦ ∑ i : Fin m, t2 y i) μ_W :=
    h_int_one k₂ k₂' b₂ b₂' hb2 hb2'
  have h_int_t12 : Integrable (fun y ↦ (∑ i : Fin m, t1 y i) + (∑ i : Fin m, t2 y i)) μ_W :=
    h_int_t1.add h_int_t2
  have h_rhs_int : Integrable (fun y ↦ 3 *
      ((∑ i : Fin m, t1 y i) + (∑ i : Fin m, t2 y i) + 2 * τ ^ 2)) μ_W :=
    (h_int_t12.add (integrable_const _)).const_mul 3
  have h_mono := integral_mono h_int_lhs h_rhs_int h_pt
  rw [integral_const_mul, integral_add h_int_t12 (integrable_const _),
    integral_add h_int_t1 h_int_t2, integral_const, smul_eq_mul] at h_mono
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h_mono
  have ht1_eq : (∫ y, ∑ i : Fin m, t1 y i ∂μ_W) < τ ^ 2 := herr1
  have ht2_eq : (∫ y, ∑ i : Fin m, t2 y i ∂μ_W) < τ ^ 2 := herr2
  have hτ2_nn : 0 ≤ τ ^ 2 := sq_nonneg τ
  linarith only [ht1_eq, ht2_eq, h_mono, hτ2_nn]

private lemma upper_of_not_E_trig [mC : MeasurableSpace Circle] [BorelSpace Circle]
    {μ_W : Measure D} [IsProbabilityMeasure μ_W]
    {m N M : ℕ} {ρ c : ℝ} {b : D → D} (hb_meas : Measurable b)
    (htrig : ∀ (ω : Measure Circle), IsProbabilityMeasure ω →
      (∀ n : ℕ, 1 ≤ n → n ≤ N → ‖∫ z : Circle, (z : ℂ) ^ n ∂ω‖ < c) →
      ω {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ} < 1 / (4 * (m : ℝ≥0∞) ^ 2))
    {t : FAlg} {x : Fin M → FAlg} (hx_def : ∀ j : Fin M, (x j : ℝ) = (j : ℝ) * (t : ℝ))
    (h_trig_bound : ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ {j₁ l₁ : Fin M}, j₁.val < l₁.val →
      ‖∫ z : D, ψ (((n : ℤ) * ((l₁ : ℤ) - (j₁ : ℤ)) : ℤ) * FAlg.toEAlg t) (b z) ∂μ_W‖ < c)
    {j l : Fin M} (hne : j ≠ l) :
    (μ_W.map b) {z : D | ‖(ψ (FAlg.toEAlg (x j) - FAlg.toEAlg (x l)) z : ℂ) - 1‖ ≤ 4 * ρ} <
      1 / (4 * (m : ℝ≥0∞) ^ 2) := by
  let a : EAlg := FAlg.toEAlg (x j) - FAlg.toEAlg (x l)
  let eval_a : D → Circle := fun z ↦ z a
  have heval_cont : Continuous eval_a :=
    (continuous_apply a).comp isInducing_coeFn_D.continuous
  have heval_meas : @Measurable D Circle borelD mC eval_a := by
    rw [BorelSpace.measurable_eq (α := Circle)]
    exact heval_cont.borel_measurable
  have : IsProbabilityMeasure (μ_W.map b) :=
    (Measure.isProbabilityMeasure_map_iff hb_meas.aemeasurable).mpr inferInstance
  let ω : Measure Circle := (μ_W.map b).map eval_a
  have hω_prob : IsProbabilityMeasure ω :=
    (Measure.isProbabilityMeasure_map_iff heval_meas.aemeasurable).mpr inferInstance
  have h_mom : ∀ n : ℕ, 1 ≤ n → n ≤ N → ‖∫ z : Circle, (z : ℂ) ^ n ∂ω‖ < c := by
    intro n hn1 hnN
    have h_int_eq : (∫ z : Circle, (z : ℂ) ^ n ∂ω) =
        ∫ z : D, ψ ((n : ℤ) • a) (b z) ∂μ_W := by
      have h_map : ω = μ_W.map (eval_a ∘ b) :=
        Measure.map_map heval_meas hb_meas
      have hpow_meas : @Measurable Circle ℂ mC _ (fun z : Circle ↦ (z : ℂ) ^ n) := by
        rw [BorelSpace.measurable_eq (α := Circle)]
        exact (continuous_subtype_val.pow n).borel_measurable
      rw [h_map, integral_map (heval_meas.comp hb_meas).aemeasurable
        hpow_meas.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      change ((b z a : Circle) : ℂ) ^ n = (ψ ((n : ℤ) • a) (b z) : ℂ)
      rw [ψ_apply, AddChar.map_zsmul_eq_zpow, zpow_natCast, Circle.coe_pow]
    rw [h_int_eq]
    have h_lt_or_gt : j.val < l.val ∨ l.val < j.val := by
      have hval_ne : j.val ≠ l.val := fun h ↦ hne (Fin.ext h)
      omega
    rcases h_lt_or_gt with hjl | hlj
    · have ha_eq : (n : ℤ) • a =
          -(((n : ℤ) * ((l.val : ℤ) - (j.val : ℤ)) : ℤ) * FAlg.toEAlg t) := by
        apply Subtype.ext
        rw [zsmul_eq_mul]
        change ((n : ℤ) : ℂ) * (((x j : ℝ) : ℂ) - ((x l : ℝ) : ℂ)) =
          -(((n : ℤ) * ((l.val : ℤ) - (j.val : ℤ)) : ℤ) * ((t : ℝ) : ℂ))
        rw [hx_def j, hx_def l]
        push_cast
        ring
      have h_conj : ‖∫ z : D, ψ ((n : ℤ) • a) (b z) ∂μ_W‖ =
          ‖∫ z : D, ψ (((n : ℤ) * ((l.val : ℤ) - (j.val : ℤ)) : ℤ) * FAlg.toEAlg t) (b z)
            ∂μ_W‖ := by
        rw [ha_eq]
        simp_rw [← star_ψ, ContinuousMap.coe_star, Pi.star_apply, Complex.star_def,
          integral_conj, Complex.norm_conj]
      rw [h_conj]
      exact h_trig_bound n hn1 hnN hjl
    · have ha_eq : (n : ℤ) • a = (((n : ℤ) * ((j.val : ℤ) - (l.val : ℤ)) : ℤ) * FAlg.toEAlg t) := by
        apply Subtype.ext
        rw [zsmul_eq_mul]
        change ((n : ℤ) : ℂ) * (((x j : ℝ) : ℂ) - ((x l : ℝ) : ℂ)) =
          (((n : ℤ) * ((j.val : ℤ) - (l.val : ℤ)) : ℤ) * ((t : ℝ) : ℂ))
        rw [hx_def j, hx_def l]
        push_cast
        ring
      rw [ha_eq]
      exact h_trig_bound n hn1 hnN hlj
  have h_trig_res := htrig ω hω_prob h_mom
  have hS_meas : @MeasurableSet Circle mC {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ} := by
    have h_open : IsOpen ({z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ}ᶜ) :=
      (isClosed_le ((continuous_subtype_val.sub continuous_const).norm)
        continuous_const).isOpen_compl
    rw [BorelSpace.measurable_eq (α := Circle)]
    exact MeasurableSet.of_compl (MeasurableSpace.measurableSet_generateFrom h_open)
  rw [Measure.map_apply heval_meas hS_meas] at h_trig_res
  exact h_trig_res

private lemma cluster_contradiction [mC : MeasurableSpace Circle] [BorelSpace Circle]
    {μ : Measure D} [IsProbabilityMeasure μ]
    (Y : KAlgFactor) {μ_W : Measure D} [IsProbabilityMeasure μ_W]
    {m q M L N : ℕ} (hm_pos : 1 ≤ m) (hL_pos : 1 ≤ L) (hM_pos : 1 ≤ M) (hML : 12 * m ^ 2 * L ≤ M)
    {ρ s τ δ c B M_Hr : ℝ} (hρ : ρ > 0) (hs : s > 0) (hτ : 0 < τ)
    (hτ_lt : 18 * τ ^ 2 / s ^ 2 < 1 / 20) (hδ : 0 < δ)
    (hδ_eq : δ = τ / ((Real.sqrt (m : ℝ) + 1) * ((q : ℝ) + 1) * (M_Hr + 1)))
    (hB_nn : 0 ≤ B) (hM_Hr_nn : 0 ≤ M_Hr)
    (hperm : ∀ z w : Fin m → Circle,
      (∀ k : Fin m, ‖∑ i : Fin m, (z i : ℂ) ^ (k.val + 1) -
        ∑ i : Fin m, (w i : ℂ) ^ (k.val + 1)‖ < s) →
      ∃ π : Equiv.Perm (Fin m), ∀ i : Fin m, ‖(z i : ℂ) - (w (π i) : ℂ)‖ < ρ)
    (htrig : ∀ (ω : Measure Circle), IsProbabilityMeasure ω →
      (∀ n : ℕ, 1 ≤ n → n ≤ N → ‖∫ z : Circle, (z : ℂ) ^ n ∂ω‖ < c) →
      ω {z : Circle | ‖(z : ℂ) - 1‖ ≤ 4 * ρ} < 1 / (4 * (m : ℝ≥0∞) ^ 2))
    {b : D → D} (hb_meas : Measurable b) (hb_eq : ∀ u : KAlg, ∀ x : D, b (u • x) = u • b x)
    (h_comp : ((condExpKernel μ Y.m).comap id (measurable_id'' Y.le)) ∘ₘ μ_W = μ_W)
    {H : Fin m → D → ℂ} (hH_sm : ∀ i, StronglyMeasurable[Y.m] (H i))
    (hH_bd : ∀ i y, ‖H i y‖ ≤ (m : ℝ))
    {Hr : Fin q → Fin m → D → ℂ}
    (hHr_sm : ∀ r i, StronglyMeasurable[Y.m] (Hr r i))
    (hHr_bd : ∀ r i y, ‖Hr r i y‖ ≤ M_Hr)
    {U : Fin L → Set (Fin (2 * q) → ℂ)}
    (hU_cov : ∀ v : Fin (2 * q) → ℂ, (∀ r, ‖v r‖ ≤ B) → ∃ idx : Fin L, v ∈ U idx)
    (hU_diam : ∀ idx : Fin L, ∀ v₁ ∈ U idx, ∀ v₂ ∈ U idx, ∀ r : Fin (2 * q), ‖v₁ r - v₂ r‖ < δ)
    {t : FAlg} {x : Fin M → FAlg} (hx_def : ∀ j : Fin M, (x j : ℝ) = (j : ℝ) * (t : ℝ))
    {k k' : Fin M → KAlg}
    (hk_sum : ∀ j : Fin M, KAlg.toEAlg (k j) + KAlg.toEAlg (k' j) = FAlg.toEAlg (x j))
    {bk bk' : Fin M → Fin q → ℂ}
    (hbk_bd : ∀ j r, ‖bk j r‖ ≤ B) (hbk'_bd : ∀ j r, ‖bk' j r‖ ≤ B)
    (err_w : Fin M → ℝ)
    (herr_eq : ∀ j : Fin M, err_w j = ∫ y, ∑ i : Fin m,
      (‖H i (k j • y) - ∑ r : Fin q, bk j r * Hr r i y‖ ^ 2 +
       ‖H i (k' j • y) - ∑ r : Fin q, bk' j r * Hr r i y‖ ^ 2) ∂μ_W)
    (h_pbad : ((Finset.univ.filter (fun j : Fin M ↦ τ ^ 2 ≤ err_w j)).card : ℝ) / (M : ℝ) < 1 / 10)
    (h_c_ae : ∀ᵐ y ∂μ_W, ∃ c_y : Fin m → D, Function.Injective c_y ∧
      (∀ a : Fin m, (condExpKernel μ Y.m) y {z | b z = c_y a} = ENNReal.ofReal (1 / (m : ℝ))) ∧
      (∀ᵐ z ∂((condExpKernel μ Y.m) y), ∃ a : Fin m, b z = c_y a) ∧
      (∀ j : Fin M, ∀ i : Fin m,
        H i (k j • y) = ∑ a : Fin m, (ψ 1 (k j • c_y a) : ℂ) ^ (i.val + 1) ∧
        H i (k' j • y) = ∑ a : Fin m, (ψ 1 (k' j • c_y a) : ℂ) ^ (i.val + 1)))
    (h_trig_bound : ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ {j₁ l₁ : Fin M}, j₁.val < l₁.val →
      ‖∫ z : D, ψ (((n : ℤ) * ((l₁ : ℤ) - (j₁ : ℤ)) : ℤ) * FAlg.toEAlg t) (b z) ∂μ_W‖ < c) :
    False := by
  let G : Finset (Fin M) := Finset.univ.filter (fun j : Fin M ↦ err_w j < τ ^ 2)
  have hG_card : 10 * m ^ 2 * L < G.card := by
    have h_compl :
        G.card + (Finset.univ.filter (fun j : Fin M ↦ τ ^ 2 ≤ err_w j)).card = M := by
      have h1 : G = Finset.univ.filter (fun j : Fin M ↦ ¬ (τ ^ 2 ≤ err_w j)) := by
        ext j; simp [G, not_le]
      rw [h1, add_comm]
      have h_disj : Disjoint
          (Finset.univ.filter (fun j : Fin M ↦ τ ^ 2 ≤ err_w j))
          (Finset.univ.filter (fun j : Fin M ↦ ¬ (τ ^ 2 ≤ err_w j))) := by
        rw [Finset.disjoint_left]
        intro j hja hjb
        exact (Finset.mem_filter.mp hjb).2 (Finset.mem_filter.mp hja).2
      rw [← Finset.card_union_of_disjoint h_disj]
      have h_univ : Finset.univ.filter (fun j : Fin M ↦ τ ^ 2 ≤ err_w j) ∪
          Finset.univ.filter (fun j : Fin M ↦ ¬ (τ ^ 2 ≤ err_w j)) = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [h_univ, Finset.card_univ, Fintype.card_fin]
    have h_bad_lt :
        ((Finset.univ.filter (fun j : Fin M ↦ τ ^ 2 ≤ err_w j)).card : ℝ) <
          (1 / 10 : ℝ) * (M : ℝ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      exact (div_lt_iff₀ hM_pos).mp h_pbad
    have hG_real : (9 / 10 : ℝ) * (M : ℝ) < (G.card : ℝ) := by
      have h_sum_real : (G.card : ℝ) +
          ((Finset.univ.filter (fun j : Fin M ↦ τ ^ 2 ≤ err_w j)).card : ℝ) = (M : ℝ) := by
        exact_mod_cast h_compl
      linarith
    have hML_real : (12 * m ^ 2 * L : ℝ) ≤ (M : ℝ) := by exact_mod_cast hML
    have h_prod_lt : ((10 * m ^ 2 * L : ℕ) : ℝ) < (G.card : ℝ) := by
      push_cast
      have hmL_pos : (0 : ℝ) < (m : ℝ) ^ 2 * (L : ℝ) := by positivity
      linarith
    exact_mod_cast h_prod_lt
  let v : Fin M → Fin (2 * q) → ℂ := fun j r ↦
    if h : r.val < q then bk j ⟨r.val, h⟩ else bk' j ⟨r.val - q, by omega⟩
  have hv_bd : ∀ j : Fin M, ∀ r : Fin (2 * q), ‖v j r‖ ≤ B := by
    intro j r
    dsimp only [v]
    split_ifs
    · exact hbk_bd j _
    · exact hbk'_bd j _
  choose idx hidx using fun j : Fin M ↦ hU_cov (v j) (hv_bd j)
  have h_pig : ∃ idx₀ : Fin L, 10 * m ^ 2 ≤ (G.filter (fun j ↦ idx j = idx₀)).card := by
    by_contra h_none
    push Not at h_none
    have h_le : ∀ idx₀ : Fin L, (G.filter (fun j ↦ idx j = idx₀)).card ≤ 10 * m ^ 2 - 1 :=
      fun idx₀ ↦ Nat.le_sub_one_of_lt (h_none idx₀)
    have h_sum_eq :
        ∑ idx₀ : Fin L, (G.filter (fun j ↦ idx j = idx₀)).card = G.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, h, _⟩ ↦ h, fun hj ↦ ⟨idx j, hj, rfl⟩⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro j hja hjb
        simp only [Finset.mem_filter] at hja hjb
        exact hab (hja.2.symm.trans hjb.2)
    have h_sum_le : G.card ≤ L * (10 * m ^ 2 - 1) := by
      rw [← h_sum_eq]
      calc ∑ idx₀ : Fin L, (G.filter (fun j ↦ idx j = idx₀)).card
          ≤ ∑ _idx₀ : Fin L, (10 * m ^ 2 - 1) := Finset.sum_le_sum fun idx₀ _ ↦ h_le idx₀
        _ = L * (10 * m ^ 2 - 1) := by simp [Finset.sum_const]
    have h1 : L * (10 * m ^ 2 - 1) ≤ 10 * m ^ 2 * L := by
      calc L * (10 * m ^ 2 - 1) ≤ L * (10 * m ^ 2) := Nat.mul_le_mul_left L (Nat.sub_le _ _)
        _ = 10 * m ^ 2 * L := by ring
    omega
  obtain ⟨idx₀, hJ_card⟩ := h_pig
  let J : Finset (Fin M) := G.filter (fun j ↦ idx j = idx₀)
  have hJ_pos : 0 < J.card := by nlinarith [hm_pos]
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hJ_pos
  have hL2 : ∀ j ∈ J,
      (∫ y, ∑ i : Fin m, (‖H i (k j • y) - H i (k j₀ • y)‖ ^ 2 +
        ‖H i (k' j • y) - H i (k' j₀ • y)‖ ^ 2) ∂μ_W) < 18 * τ ^ 2 := by
    intro j hj
    have hjG : j ∈ G := (Finset.mem_filter.mp hj).1
    have hj₀G : j₀ ∈ G := (Finset.mem_filter.mp hj₀).1
    have hj_err : err_w j < τ ^ 2 := (Finset.mem_filter.mp hjG).2
    have hj₀_err : err_w j₀ < τ ^ 2 := (Finset.mem_filter.mp hj₀G).2
    rw [herr_eq j] at hj_err
    rw [herr_eq j₀] at hj₀_err
    have h_diff_b : ∀ r : Fin q,
        ‖bk j r - bk j₀ r‖ < δ ∧ ‖bk' j r - bk' j₀ r‖ < δ := by
      intro r
      have h_in_j : v j ∈ U idx₀ := (Finset.mem_filter.mp hj).2 ▸ hidx j
      have h_in_j₀ : v j₀ ∈ U idx₀ := (Finset.mem_filter.mp hj₀).2 ▸ hidx j₀
      have h1 := hU_diam idx₀ (v j) h_in_j (v j₀) h_in_j₀ ⟨r.val, by omega⟩
      have h2 := hU_diam idx₀ (v j) h_in_j (v j₀) h_in_j₀ ⟨q + r.val, by omega⟩
      have h1' : v j ⟨r.val, by omega⟩ - v j₀ ⟨r.val, by omega⟩ = bk j r - bk j₀ r := by
        simp [v, r.isLt]
      have h2' : v j ⟨q + r.val, by omega⟩ - v j₀ ⟨q + r.val, by omega⟩ =
          bk' j r - bk' j₀ r := by
        have hnot : ¬ (q + r.val < q) := by omega
        simp [v, hnot]
      rw [h1'] at h1
      rw [h2'] at h2
      exact ⟨h1, h2⟩
    have h_cross_lt : ∀ y : D,
        (∑ i : Fin m, ‖∑ r : Fin q, (bk j r - bk j₀ r) * Hr r i y‖ ^ 2) < τ ^ 2 ∧
        (∑ i : Fin m, ‖∑ r : Fin q, (bk' j r - bk' j₀ r) * Hr r i y‖ ^ 2) < τ ^ 2 := by
      intro y
      have h_one : ∀ (d1 d2 : Fin q → ℂ), (∀ r, ‖d1 r - d2 r‖ < δ) →
          (∑ i : Fin m, ‖∑ r : Fin q, (d1 r - d2 r) * Hr r i y‖ ^ 2) < τ ^ 2 := by
        intro d1 d2 hd
        have h_term : ∀ i : Fin m,
            ‖∑ r : Fin q, (d1 r - d2 r) * Hr r i y‖ ≤ (q : ℝ) * δ * M_Hr := by
          intro i
          calc ‖∑ r : Fin q, (d1 r - d2 r) * Hr r i y‖
              ≤ ∑ r : Fin q, ‖(d1 r - d2 r) * Hr r i y‖ := norm_sum_le _ _
            _ ≤ ∑ _r : Fin q, δ * M_Hr := by
                gcongr with r
                rw [norm_mul]
                exact mul_le_mul (hd r).le (hHr_bd r i y) (norm_nonneg _) hδ.le
            _ = (q : ℝ) * δ * M_Hr := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have h_sum_le :
            (∑ i : Fin m, ‖∑ r : Fin q, (d1 r - d2 r) * Hr r i y‖ ^ 2) ≤
              (m : ℝ) * ((q : ℝ) * δ * M_Hr) ^ 2 := by
          calc ∑ i : Fin m, ‖∑ r : Fin q, (d1 r - d2 r) * Hr r i y‖ ^ 2
              ≤ ∑ _i : Fin m, ((q : ℝ) * δ * M_Hr) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h_term i) 2
            _ = (m : ℝ) * ((q : ℝ) * δ * M_Hr) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        have h_qdM_le : (q : ℝ) * δ * M_Hr ≤ τ / (Real.sqrt (m : ℝ) + 1) := by
          have hden_pos : 0 < (Real.sqrt (m : ℝ) + 1) * ((q : ℝ) + 1) * (M_Hr + 1) := by
            positivity
          have h1 : (q : ℝ) * M_Hr ≤ ((q : ℝ) + 1) * (M_Hr + 1) := by
            nlinarith only [(Nat.cast_nonneg q : (0 : ℝ) ≤ q), hM_Hr_nn]
          rw [hδ_eq]
          calc (q : ℝ) * (τ / ((Real.sqrt (m : ℝ) + 1) * ((q : ℝ) + 1) * (M_Hr + 1))) * M_Hr
              = (τ / (Real.sqrt (m : ℝ) + 1)) *
                  (((q : ℝ) * M_Hr) / (((q : ℝ) + 1) * (M_Hr + 1))) := by
                  have h_s0 : Real.sqrt (m : ℝ) + 1 ≠ 0 := by positivity
                  have h_q0 : (q : ℝ) + 1 ≠ 0 := by positivity
                  have h_m0 : M_Hr + 1 ≠ 0 := by positivity
                  field_simp [h_s0, h_q0, h_m0]
            _ ≤ (τ / (Real.sqrt (m : ℝ) + 1)) * 1 := by
                gcongr
                exact div_le_one_of_le₀ h1 (by positivity)
            _ = τ / (Real.sqrt (m : ℝ) + 1) := mul_one _
        have hm_lt : (m : ℝ) < (Real.sqrt (m : ℝ) + 1) ^ 2 := by
          have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
          have hs_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
          nlinarith only [hsq, hs_nn]
        have h_fin_lt : (m : ℝ) * ((q : ℝ) * δ * M_Hr) ^ 2 < τ ^ 2 := by
          have h_qdM_nn : 0 ≤ (q : ℝ) * δ * M_Hr := by positivity
          have h_sq_le : ((q : ℝ) * δ * M_Hr) ^ 2 ≤ (τ / (Real.sqrt (m : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ h_qdM_nn h_qdM_le 2
          calc (m : ℝ) * ((q : ℝ) * δ * M_Hr) ^ 2
              ≤ (m : ℝ) * (τ / (Real.sqrt (m : ℝ) + 1)) ^ 2 :=
                mul_le_mul_of_nonneg_left h_sq_le (Nat.cast_nonneg m)
            _ = ((m : ℝ) / (Real.sqrt (m : ℝ) + 1) ^ 2) * τ ^ 2 := by
                rw [div_pow]; ring
            _ < 1 * τ ^ 2 := by
                refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hτ)
                exact (div_lt_one (by positivity)).mpr hm_lt
            _ = τ ^ 2 := one_mul _
        exact lt_of_le_of_lt h_sum_le h_fin_lt
      exact ⟨h_one (bk j) (bk j₀) (fun r ↦ (h_diff_b r).1),
        h_one (bk' j) (bk' j₀) (fun r ↦ (h_diff_b r).2)⟩
    exact l2_diff_bound_of_approx hH_sm hH_bd hHr_sm hHr_bd hB_nn
      (hbk_bd j) (hbk_bd j₀) (hbk'_bd j) (hbk'_bd j₀)
      h_cross_lt hj_err hj₀_err
  have h_upper : ∀ j ∈ J, ∀ l ∈ J, j ≠ l →
      (μ_W.map b) {z : D | ‖(ψ (FAlg.toEAlg (x j) - FAlg.toEAlg (x l)) z : ℂ) - 1‖ ≤ 4 * ρ} <
        1 / (4 * (m : ℝ≥0∞) ^ 2) := by
    intro j _ l _ hne
    exact upper_of_not_E_trig hb_meas htrig hx_def h_trig_bound hne
  exact collision_contradiction Y hm_pos hρ hs hτ hτ_lt hperm μ_W h_comp hb_meas hb_eq
    hJ_card hk_sum H hH_sm hH_bd h_c_ae hj₀ hL2 h_upper

private lemma condDiffLawOf_c_sub_eq_zero_of_approx {μ : Measure D} [IsProbabilityMeasure μ]
    (hμ : Wild μ) (hErg : IsKAlgErgodic μ) (Y : KAlgFactor)
    {d : D → D} (hd_meas : Measurable d) (hd_eq : ∀ u : KAlg, ∀ x : D, d (u • x) = u • d x)
    (hWild_d : Wild (μ.map d))
    (h_approx : ∀ (m : ℕ) (H : Fin m → D → ℂ),
      (∀ i, StronglyMeasurable[Y.m] (H i) ∧ ∃ M, ∀ x, ‖H i x‖ ≤ M) →
      ∀ γ : ℝ, 0 < γ →
        ∃ W : KAlgFactor, W.m ≤ Y.m ∧
          (∀ {b : D → D}, Measurable b → (∀ u : KAlg, ∀ x : D, b (u • x) = u • b x) →
            Wild (μ.map b) → Wild (condDiffLawOf μ W.m b)) ∧
          HasVectorApprox μ W Y H γ) :
    condDiffLawOf μ Y.m d C_sub = 0 := by
  classical
  let : MeasurableSpace Circle := borel Circle
  have : BorelSpace Circle := ⟨rfl⟩
  by_contra hne
  have hpos : 0 < condDiffLawOf μ Y.m d C_sub := pos_iff_ne_zero.mpr hne
  obtain ⟨m, b, hm_pos, hb_meas, hb_eq, hWild_b, h_c_ae⟩ :=
    exists_equivariant_center_of_pos hμ hErg Y hd_meas hd_eq hWild_d hpos
  obtain ⟨ρ, hρ, N, c, hN, hc, htrig⟩ := exists_trig_moment_bound m hm_pos
  obtain ⟨s, hs, hperm⟩ := exists_perm_dist_lt_of_powerSum m hρ
  let τ : ℝ := s / 100
  have hτ : 0 < τ := by positivity
  have hτ_lt : 18 * τ ^ 2 / s ^ 2 < 1 / 20 := by
    have h_eq : 18 * (s / 100) ^ 2 / s ^ 2 = 18 / 10000 := by field_simp; norm_num
    dsimp only [τ]
    rw [h_eq]
    norm_num
  let γ : ℝ := τ / 200
  have hγ : 0 < γ := by positivity
  let κY := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let H : Fin m → D → ℂ := fun i y ↦
    (m : ℂ) * ∫ z, (ψ 1 (b z) : ℂ) ^ (i.val + 1) ∂(κY y)
  have hH_sm : ∀ i : Fin m, StronglyMeasurable[Y.m] (H i) := by
    intro i
    have hf : StronglyMeasurable (fun z : D ↦ (ψ 1 (b z) : ℂ) ^ (i.val + 1)) :=
      (((ψ 1).continuous.measurable.comp hb_meas).pow_const (i.val + 1)).stronglyMeasurable
    have hint : StronglyMeasurable[Y.m]
        (fun y ↦ ∫ z, (ψ 1 (b z) : ℂ) ^ (i.val + 1) ∂(κY y)) :=
      StronglyMeasurable.integral_kernel_prod_right' (κ := κY) (hf.comp_measurable measurable_snd)
    exact hint.const_mul (m : ℂ)
  have hH_bd : ∀ i y, ‖H i y‖ ≤ (m : ℝ) := by
    intro i y
    have hnorm : ∀ z : D, ‖(ψ 1 (b z) : ℂ) ^ (i.val + 1)‖ ≤ 1 := fun z ↦ by
      rw [norm_pow, ψ_apply, Circle.norm_coe, one_pow]
    have h_int_le : ‖∫ z, (ψ 1 (b z) : ℂ) ^ (i.val + 1) ∂(κY y)‖ ≤ 1 := by
      calc ‖∫ z, (ψ 1 (b z) : ℂ) ^ (i.val + 1) ∂(κY y)‖
          ≤ 1 * (κY y).real Set.univ :=
            norm_integral_le_of_norm_le_const (ae_of_all _ hnorm)
        _ = 1 := by simp [Measure.real, measure_univ]
    rw [norm_mul, Complex.norm_natCast]
    calc (m : ℝ) * ‖∫ z, (ψ 1 (b z) : ℂ) ^ (i.val + 1) ∂(κY y)‖
        ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left h_int_le (Nat.cast_nonneg m)
      _ = (m : ℝ) := mul_one _
  obtain ⟨W, hWY, hWild_W_all, q, Hr, B, hHr, hB_nn, hb_approx⟩ :=
    h_approx m H (fun i ↦ ⟨hH_sm i, (m : ℝ), hH_bd i⟩) γ hγ
  have hWild_W : Wild (condDiffLawOf μ W.m b) := hWild_W_all hb_meas hb_eq hWild_b
  let κW := @ProbabilityTheory.condExpKernel D borelD _ μ _ W.m
  choose Mr hMr using fun r i ↦ (hHr r i).2
  let M_Hr : ℝ := ∑ r : Fin q, ∑ i : Fin m, max (Mr r i) 0
  have hM_Hr_nn : 0 ≤ M_Hr :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hHr_bd : ∀ r i y, ‖Hr r i y‖ ≤ M_Hr := by
    intro r i y
    exact (hMr r i y).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun i' _ ↦ le_max_right (Mr r i') 0) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun r' _ ↦
          Finset.sum_nonneg fun i' _ ↦ le_max_right (Mr r' i') 0) (Finset.mem_univ r))))
  let δ : ℝ := τ / ((Real.sqrt (m : ℝ) + 1) * ((q : ℝ) + 1) * (M_Hr + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨L, U, hL_pos, hU_cov, hU_diam⟩ := exists_complex_box_cover q hB_nn hδ
  let M : ℕ := max 2 (12 * m ^ 2 * L)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hML : 12 * m ^ 2 * L ≤ M := le_max_right _ _
  have hε₀ : (0 : ℝ) < c ^ 2 / 200 := by positivity
  obtain ⟨t, ht_pos, ht_lt, ht_sum⟩ := exists_t_fAlg_bound W hb_meas hWild_W hN hM2 hε₀
  let x : Fin M → FAlg := fun j ↦
    ⟨(j.val : ℝ) * (t : ℝ), FAlg.mul_mem (rat_mem_FAlg j.val) t.2⟩
  have hx_lt : ∀ j : Fin M, |(x j : ℝ)| < 1 := by
    intro j
    have hj_lt : (j.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr j.isLt
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    change |(j.val : ℝ) * (t : ℝ)| < 1
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j.val)]
    calc (j.val : ℝ) * |(t : ℝ)|
        < (M : ℝ) * (1 / (M : ℝ)) :=
          mul_lt_mul'' hj_lt ht_lt (Nat.cast_nonneg _) (abs_nonneg _)
      _ = 1 := by field_simp [hM_pos.ne']
  choose k k' hk_sum using fun j : Fin M ↦ exists_kAlg_sum_of_abs_lt_one (hx_lt j)
  have hb_k_ex : ∀ j : Fin M, ∃ bk : Fin q → D → ℂ,
      (∀ r, StronglyMeasurable[W.m] (bk r) ∧ ∀ y, ‖bk r y‖ ≤ B) ∧
      (∫ y, ∑ i : Fin m, ‖H i (k j • y) - ∑ r : Fin q, bk r y * Hr r i y‖ ^ 2 ∂μ) < γ ^ 2 :=
    fun j ↦ hb_approx (k j)
  have hb_k'_ex : ∀ j : Fin M, ∃ bk' : Fin q → D → ℂ,
      (∀ r, StronglyMeasurable[W.m] (bk' r) ∧ ∀ y, ‖bk' r y‖ ≤ B) ∧
      (∫ y, ∑ i : Fin m, ‖H i (k' j • y) - ∑ r : Fin q, bk' r y * Hr r i y‖ ^ 2 ∂μ) < γ ^ 2 :=
    fun j ↦ hb_approx (k' j)
  choose bk hbk_prop hbk_int using hb_k_ex
  choose bk' hbk'_prop hbk'_int using hb_k'_ex
  let err_fn (j : Fin M) (w : D) : ℝ :=
    ∫ y, ∑ i : Fin m,
      (‖H i (k j • y) - ∑ r : Fin q, bk j r w * Hr r i y‖ ^ 2 +
       ‖H i (k' j • y) - ∑ r : Fin q, bk' j r w * Hr r i y‖ ^ 2) ∂(κW w)
  have herr_meas : ∀ j : Fin M, Measurable (err_fn j) := by
    intro j
    let F : D × D → ℝ := fun p ↦ ∑ i : Fin m,
      (‖H i (k j • p.2) - ∑ r : Fin q, bk j r p.1 * Hr r i p.2‖ ^ 2 +
       ‖H i (k' j • p.2) - ∑ r : Fin q, bk' j r p.1 * Hr r i p.2‖ ^ 2)
    have hF_meas : @Measurable (D × D) ℝ (W.m.prod borelD) _ F := by
      let : MeasurableSpace (D × D) := W.m.prod borelD
      refine Finset.measurable_sum _ fun i _ ↦ Measurable.add ?_ ?_
      · have hm1 : Measurable (fun p : D × D ↦ H i (k j • p.2)) :=
          ((hH_sm i).measurable.mono Y.le le_rfl).comp
            ((continuous_const_smul (k j)).measurable.comp (@measurable_snd D D W.m borelD))
        have hm2 : Measurable (fun p : D × D ↦ ∑ r : Fin q, bk j r p.1 * Hr r i p.2) :=
          Finset.measurable_sum _ fun r _ ↦
            (((hbk_prop j r).1.measurable.comp (@measurable_fst D D W.m borelD)).mul
              (((hHr r i).1.measurable.mono Y.le le_rfl).comp (@measurable_snd D D W.m borelD)))
        exact (hm1.sub hm2).norm.pow_const 2
      · have hm1 : Measurable (fun p : D × D ↦ H i (k' j • p.2)) :=
          ((hH_sm i).measurable.mono Y.le le_rfl).comp
            ((continuous_const_smul (k' j)).measurable.comp (@measurable_snd D D W.m borelD))
        have hm2 : Measurable (fun p : D × D ↦ ∑ r : Fin q, bk' j r p.1 * Hr r i p.2) :=
          Finset.measurable_sum _ fun r _ ↦
            (((hbk'_prop j r).1.measurable.comp (@measurable_fst D D W.m borelD)).mul
              (((hHr r i).1.measurable.mono Y.le le_rfl).comp (@measurable_snd D D W.m borelD)))
        exact (hm1.sub hm2).norm.pow_const 2
    exact ((StronglyMeasurable.integral_kernel_prod_right' (κ := κW)
      hF_meas.stronglyMeasurable).mono W.le).measurable
  have herr_nn : ∀ j w, 0 ≤ err_fn j w := fun j w ↦
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have herr_int : ∀ j : Fin M, ∫ w, err_fn j w ∂μ < 2 * γ ^ 2 := by
    intro j
    let F_diag : D → ℝ := fun y ↦ ∑ i : Fin m,
      (‖H i (k j • y) - ∑ r : Fin q, bk j r y * Hr r i y‖ ^ 2 +
       ‖H i (k' j • y) - ∑ r : Fin q, bk' j r y * Hr r i y‖ ^ 2)
    have hF_meas : Measurable F_diag := by
      refine Finset.measurable_sum _ fun i _ ↦ Measurable.add ?_ ?_
      · have hm1 : Measurable (fun y ↦ H i (k j • y)) :=
          ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul (k j)).measurable
        have hm2 : Measurable (fun y ↦ ∑ r : Fin q, bk j r y * Hr r i y) :=
          Finset.measurable_sum _ fun r _ ↦
            (((hbk_prop j r).1.measurable.mono W.le le_rfl).mul
              ((hHr r i).1.measurable.mono Y.le le_rfl))
        exact (hm1.sub hm2).norm.pow_const 2
      · have hm1 : Measurable (fun y ↦ H i (k' j • y)) :=
          ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul (k' j)).measurable
        have hm2 : Measurable (fun y ↦ ∑ r : Fin q, bk' j r y * Hr r i y) :=
          Finset.measurable_sum _ fun r _ ↦
            (((hbk'_prop j r).1.measurable.mono W.le le_rfl).mul
              ((hHr r i).1.measurable.mono Y.le le_rfl))
        exact (hm1.sub hm2).norm.pow_const 2
    have hF_bd : ∀ y, ‖F_diag y‖ ≤
        (m : ℝ) * ((m + q * B * M_Hr) ^ 2 + (m + q * B * M_Hr) ^ 2) := by
      intro y
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h_each : ∀ i : Fin m,
          ‖H i (k j • y) - ∑ r : Fin q, bk j r y * Hr r i y‖ ^ 2 +
            ‖H i (k' j • y) - ∑ r : Fin q, bk' j r y * Hr r i y‖ ^ 2 ≤
          (m + q * B * M_Hr) ^ 2 + (m + q * B * M_Hr) ^ 2 := by
        intro i
        have h1 : ‖H i (k j • y) - ∑ r : Fin q, bk j r y * Hr r i y‖ ≤ m + q * B * M_Hr := by
          calc ‖H i (k j • y) - ∑ r : Fin q, bk j r y * Hr r i y‖
              ≤ ‖H i (k j • y)‖ + ‖∑ r : Fin q, bk j r y * Hr r i y‖ := norm_sub_le _ _
            _ ≤ m + ∑ r : Fin q, ‖bk j r y * Hr r i y‖ :=
                add_le_add (hH_bd i _) (norm_sum_le _ _)
            _ ≤ m + ∑ _r : Fin q, B * M_Hr := by
                gcongr with r
                rw [norm_mul]
                exact mul_le_mul ((hbk_prop j r).2 y) (hHr_bd r i y) (norm_nonneg _) hB_nn
            _ = m + q * B * M_Hr := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have h2 : ‖H i (k' j • y) - ∑ r : Fin q, bk' j r y * Hr r i y‖ ≤ m + q * B * M_Hr := by
          calc ‖H i (k' j • y) - ∑ r : Fin q, bk' j r y * Hr r i y‖
              ≤ ‖H i (k' j • y)‖ + ‖∑ r : Fin q, bk' j r y * Hr r i y‖ := norm_sub_le _ _
            _ ≤ m + ∑ r : Fin q, ‖bk' j r y * Hr r i y‖ :=
                add_le_add (hH_bd i _) (norm_sum_le _ _)
            _ ≤ m + ∑ _r : Fin q, B * M_Hr := by
                gcongr with r
                rw [norm_mul]
                exact mul_le_mul ((hbk'_prop j r).2 y) (hHr_bd r i y) (norm_nonneg _) hB_nn
            _ = m + q * B * M_Hr := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
      calc F_diag y
          ≤ ∑ _i : Fin m, ((m + q * B * M_Hr) ^ 2 + (m + q * B * M_Hr) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ h_each i
        _ = (m : ℝ) * ((m + q * B * M_Hr) ^ 2 + (m + q * B * M_Hr) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hF_int : Integrable F_diag μ :=
      Integrable.of_bound hF_meas.aestronglyMeasurable _ (ae_of_all _ hF_bd)
    have hbk_ae : ∀ r : Fin q, ∀ᵐ w ∂μ, ∀ᵐ y ∂(κW w), bk j r y = bk j r w :=
      fun r ↦ condExpKernel_ae_eq_of_stronglyMeasurable W (hbk_prop j r).1
    have hbk'_ae : ∀ r : Fin q, ∀ᵐ w ∂μ, ∀ᵐ y ∂(κW w), bk' j r y = bk' j r w :=
      fun r ↦ condExpKernel_ae_eq_of_stronglyMeasurable W (hbk'_prop j r).1
    have h_ae_eq : ∀ᵐ w ∂μ, err_fn j w = ∫ y, F_diag y ∂(κW w) := by
      filter_upwards [ae_all_iff.mpr hbk_ae, ae_all_iff.mpr hbk'_ae] with w hw1 hw2
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hw1, ae_all_iff.mpr hw2] with y hy1 hy2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hy1, hy2]
    have h_cond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel W.le hF_int
    have h_err_ce : err_fn j =ᵐ[μ] μ[F_diag | W.m] := by
      filter_upwards [h_ae_eq, h_cond] with w hw1 hw2
      rw [hw1, ← hw2]
    rw [integral_congr_ae h_err_ce, integral_condExp W.le]
    have h_add_int1 : Integrable
        (fun y ↦ ∑ i : Fin m, ‖H i (k j • y) - ∑ r : Fin q, bk j r y * Hr r i y‖ ^ 2) μ := by
      refine integrable_finsetSum _ fun i _ ↦ Integrable.of_bound ?_ ((m + q * B * M_Hr) ^ 2)
        (ae_of_all _ fun y ↦ ?_)
      · have hm1 : Measurable (fun y ↦ H i (k j • y)) :=
          ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul (k j)).measurable
        have hm2 : Measurable (fun y ↦ ∑ r : Fin q, bk j r y * Hr r i y) :=
          Finset.measurable_sum _ fun r _ ↦
            (((hbk_prop j r).1.measurable.mono W.le le_rfl).mul
              ((hHr r i).1.measurable.mono Y.le le_rfl))
        exact ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖H i (k j • y) - ∑ r : Fin q, bk j r y * Hr r i y‖ ≤ m + q * B * M_Hr := by
          calc ‖H i (k j • y) - ∑ r : Fin q, bk j r y * Hr r i y‖
              ≤ ‖H i (k j • y)‖ + ‖∑ r : Fin q, bk j r y * Hr r i y‖ := norm_sub_le _ _
            _ ≤ m + ∑ r : Fin q, ‖bk j r y * Hr r i y‖ :=
                add_le_add (hH_bd i _) (norm_sum_le _ _)
            _ ≤ m + ∑ _r : Fin q, B * M_Hr := by
                gcongr with r
                rw [norm_mul]
                exact mul_le_mul ((hbk_prop j r).2 y) (hHr_bd r i y) (norm_nonneg _) hB_nn
            _ = m + q * B * M_Hr := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h_add_int2 : Integrable
        (fun y ↦ ∑ i : Fin m, ‖H i (k' j • y) - ∑ r : Fin q, bk' j r y * Hr r i y‖ ^ 2) μ := by
      refine integrable_finsetSum _ fun i _ ↦ Integrable.of_bound ?_ ((m + q * B * M_Hr) ^ 2)
        (ae_of_all _ fun y ↦ ?_)
      · have hm1 : Measurable (fun y ↦ H i (k' j • y)) :=
          ((hH_sm i).measurable.mono Y.le le_rfl).comp (continuous_const_smul (k' j)).measurable
        have hm2 : Measurable (fun y ↦ ∑ r : Fin q, bk' j r y * Hr r i y) :=
          Finset.measurable_sum _ fun r _ ↦
            (((hbk'_prop j r).1.measurable.mono W.le le_rfl).mul
              ((hHr r i).1.measurable.mono Y.le le_rfl))
        exact ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖H i (k' j • y) - ∑ r : Fin q, bk' j r y * Hr r i y‖ ≤ m + q * B * M_Hr := by
          calc ‖H i (k' j • y) - ∑ r : Fin q, bk' j r y * Hr r i y‖
              ≤ ‖H i (k' j • y)‖ + ‖∑ r : Fin q, bk' j r y * Hr r i y‖ := norm_sub_le _ _
            _ ≤ m + ∑ r : Fin q, ‖bk' j r y * Hr r i y‖ :=
                add_le_add (hH_bd i _) (norm_sum_le _ _)
            _ ≤ m + ∑ _r : Fin q, B * M_Hr := by
                gcongr with r
                rw [norm_mul]
                exact mul_le_mul ((hbk'_prop j r).2 y) (hHr_bd r i y) (norm_nonneg _) hB_nn
            _ = m + q * B * M_Hr := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hF_split : ∀ y : D, F_diag y =
        (∑ i : Fin m, ‖H i (k j • y) - ∑ r : Fin q, bk j r y * Hr r i y‖ ^ 2) +
        (∑ i : Fin m, ‖H i (k' j • y) - ∑ r : Fin q, bk' j r y * Hr r i y‖ ^ 2) :=
      fun y ↦ by simp [F_diag, Finset.sum_add_distrib]
    simp_rw [hF_split]
    rw [integral_add h_add_int1 h_add_int2]
    linarith only [hbk_int j, hbk'_int j]
  let bad_j (j : Fin M) : Set D := {w : D | τ ^ 2 ≤ err_fn j w}
  have hbad_j_meas : ∀ j : Fin M, MeasurableSet (bad_j j) :=
    fun j ↦ (herr_meas j) measurableSet_Ici
  have hbad_j_prob : ∀ j : Fin M, (μ (bad_j j)).toReal < 1 / 20000 := by
    intro j
    have herr_integrable : Integrable (err_fn j) μ := by
      refine Integrable.of_bound (herr_meas j).aestronglyMeasurable
        ((m : ℝ) * ((m + q * B * M_Hr) ^ 2 + (m + q * B * M_Hr) ^ 2)) (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_of_nonneg (herr_nn j w)]
      have h_each : ∀ y : D, ∀ i : Fin m,
          ‖H i (k j • y) - ∑ r : Fin q, bk j r w * Hr r i y‖ ^ 2 +
            ‖H i (k' j • y) - ∑ r : Fin q, bk' j r w * Hr r i y‖ ^ 2 ≤
          (m + q * B * M_Hr) ^ 2 + (m + q * B * M_Hr) ^ 2 := by
        intro y i
        have h1 : ‖H i (k j • y) - ∑ r : Fin q, bk j r w * Hr r i y‖ ≤ m + q * B * M_Hr := by
          calc ‖H i (k j • y) - ∑ r : Fin q, bk j r w * Hr r i y‖
              ≤ ‖H i (k j • y)‖ + ‖∑ r : Fin q, bk j r w * Hr r i y‖ := norm_sub_le _ _
            _ ≤ m + ∑ r : Fin q, ‖bk j r w * Hr r i y‖ :=
                add_le_add (hH_bd i _) (norm_sum_le _ _)
            _ ≤ m + ∑ _r : Fin q, B * M_Hr := by
                gcongr with r
                rw [norm_mul]
                exact mul_le_mul ((hbk_prop j r).2 w) (hHr_bd r i y) (norm_nonneg _) hB_nn
            _ = m + q * B * M_Hr := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have h2 : ‖H i (k' j • y) - ∑ r : Fin q, bk' j r w * Hr r i y‖ ≤ m + q * B * M_Hr := by
          calc ‖H i (k' j • y) - ∑ r : Fin q, bk' j r w * Hr r i y‖
              ≤ ‖H i (k' j • y)‖ + ‖∑ r : Fin q, bk' j r w * Hr r i y‖ := norm_sub_le _ _
            _ ≤ m + ∑ r : Fin q, ‖bk' j r w * Hr r i y‖ :=
                add_le_add (hH_bd i _) (norm_sum_le _ _)
            _ ≤ m + ∑ _r : Fin q, B * M_Hr := by
                gcongr with r
                rw [norm_mul]
                exact mul_le_mul ((hbk'_prop j r).2 w) (hHr_bd r i y) (norm_nonneg _) hB_nn
            _ = m + q * B * M_Hr := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        exact add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
      calc err_fn j w
          ≤ ‖err_fn j w‖ := Real.le_norm_self _
        _ ≤ ((m : ℝ) * ((m + q * B * M_Hr) ^ 2 + (m + q * B * M_Hr) ^ 2)) *
              (κW w).real Set.univ := by
            refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ ?_)
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
              add_nonneg (sq_nonneg _) (sq_nonneg _))]
            calc ∑ i : Fin m, (‖H i (k j • y) - ∑ r, bk j r w * Hr r i y‖ ^ 2 +
                  ‖H i (k' j • y) - ∑ r, bk' j r w * Hr r i y‖ ^ 2)
                ≤ ∑ _i : Fin m, ((m + q * B * M_Hr) ^ 2 + (m + q * B * M_Hr) ^ 2) :=
                  Finset.sum_le_sum fun i _ ↦ h_each y i
              _ = (m : ℝ) * ((m + q * B * M_Hr) ^ 2 + (m + q * B * M_Hr) ^ 2) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (m : ℝ) * ((m + q * B * M_Hr) ^ 2 + (m + q * B * M_Hr) ^ 2) := by
            simp [Measure.real, measure_univ]
    have h_markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (herr_nn j))
      herr_integrable (τ ^ 2)
    have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
    have h_lt1 : τ ^ 2 * (μ (bad_j j)).toReal < 2 * γ ^ 2 := lt_of_le_of_lt h_markov (herr_int j)
    have h_lt2 : (μ (bad_j j)).toReal < 2 * γ ^ 2 / τ ^ 2 := (lt_div_iff₀' hτ2_pos).mpr h_lt1
    have h_eq : 2 * γ ^ 2 / τ ^ 2 = 1 / 20000 := by
      dsimp only [γ]
      have hτ0 : τ ≠ 0 := hτ.ne'
      field_simp [hτ0]
      norm_num
    linarith [h_lt2, h_eq]
  let p_bad (w : D) : ℝ :=
    ((Finset.univ.filter (fun j : Fin M ↦ τ ^ 2 ≤ err_fn j w)).card : ℝ) / (M : ℝ)
  have hp_bad_meas : Measurable p_bad := by
    have hp_eq : p_bad =
        fun w ↦ (∑ j : Fin M, (bad_j j).indicator (fun _ ↦ (1 : ℝ)) w) / (M : ℝ) := by
      ext w
      simp only [p_bad, Set.indicator_apply, bad_j, Set.mem_ofPred_eq, Finset.sum_boole]
    rw [hp_eq]
    exact (Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hbad_j_meas j)).div_const _
  have hp_bad_nn : ∀ w, 0 ≤ p_bad w := fun w ↦ by positivity
  have hp_bad_int : Integrable p_bad μ := by
    refine Integrable.of_bound hp_bad_meas.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (hp_bad_nn w)]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    have hcard : (Finset.univ.filter (fun j : Fin M ↦ τ ^ 2 ≤ err_fn j w)).card ≤ M :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    exact_mod_cast hcard
  have hp_bad_exp : ∫ w, p_bad w ∂μ < 1 / 20000 := by
    have hp_eq : p_bad =
        fun w ↦ (∑ j : Fin M, (bad_j j).indicator (fun _ ↦ (1 : ℝ)) w) / (M : ℝ) := by
      ext w
      simp only [p_bad, Set.indicator_apply, bad_j, Set.mem_ofPred_eq, Finset.sum_boole]
    rw [hp_eq, integral_div, integral_finsetSum _ fun j _ ↦
      Integrable.indicator (integrable_const _) (hbad_j_meas j)]
    simp_rw [integral_indicator (hbad_j_meas _), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (by omega)
    rw [div_lt_iff₀ hM_pos]
    calc ∑ j : Fin M, (μ (bad_j j)).toReal
        < ∑ _j : Fin M, (1 / 20000 : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hbad_j_prob j
      _ = (1 / 20000 : ℝ) * (M : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hp_bad_set_lt : μ {w : D | (1 / 10 : ℝ) ≤ p_bad w} < ENNReal.ofReal (1 / 2000) := by
    have h_markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hp_bad_nn)
      hp_bad_int (1 / 10 : ℝ)
    have h_toReal_lt : (μ {w : D | (1 / 10 : ℝ) ≤ p_bad w}).toReal < 1 / 2000 := by
      have h1 : (1 / 10 : ℝ) * (μ {w : D | (1 / 10 : ℝ) ≤ p_bad w}).toReal < 1 / 20000 :=
        lt_of_le_of_lt h_markov hp_bad_exp
      linarith only [h1]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr h_toReal_lt
  let g_trig (n : ℕ) (j l : ℕ) (w : D) : ℝ :=
    ‖∫ z, ψ (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) * FAlg.toEAlg t) (b z) ∂(κW w)‖ ^ 2
  have hg_trig_meas : ∀ n j l : ℕ, Measurable (g_trig n j l) := by
    intro n j l
    have hm_in : StronglyMeasurable
        (fun z : D ↦ ψ (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) * FAlg.toEAlg t) (b z)) :=
      ((ψ _).continuous.measurable.comp hb_meas).stronglyMeasurable
    have hm_k : StronglyMeasurable[W.m]
        (fun w ↦ ∫ z, ψ (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) * FAlg.toEAlg t) (b z) ∂(κW w)) :=
      StronglyMeasurable.integral_kernel_prod_right' (κ := κW)
        (hm_in.comp_measurable measurable_snd)
    exact ((hm_k.mono W.le).measurable.norm.pow_const 2)
  let E_trig : Set D :=
    ⋃ n ∈ Finset.Icc 1 N, ⋃ j ∈ Finset.range M, ⋃ l ∈ Finset.Ioo j M,
      {w : D | c ^ 2 ≤ g_trig n j l w}
  have hE_trig_lt : μ E_trig < ENNReal.ofReal (1 / 200) := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
    have h_each_le : ∀ n ∈ Finset.Icc 1 N, ∀ j ∈ Finset.range M, ∀ l ∈ Finset.Ioo j M,
        (μ {w : D | c ^ 2 ≤ g_trig n j l w}).toReal ≤ (∫ w, g_trig n j l w ∂μ) / c ^ 2 := by
      intro n _ j _ l _
      have hg_int : Integrable (g_trig n j l) μ :=
        Integrable.of_bound (hg_trig_meas n j l).aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h_in : ‖∫ z, ψ (((n : ℤ) * ((l : ℤ) - (j : ℤ)) : ℤ) * FAlg.toEAlg t) (b z)
              ∂(κW w)‖ ≤ 1 := by
            calc ‖∫ z, ψ _ (b z) ∂(κW w)‖
                ≤ 1 * (κW w).real Set.univ :=
                  norm_integral_le_of_norm_le_const (ae_of_all _ fun z ↦ by
                    simp [ψ_apply, Circle.norm_coe])
              _ = 1 := by simp [Measure.real, measure_univ]
          exact pow_le_one₀ (norm_nonneg _) h_in)
      have h_mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w ↦ sq_nonneg _)
        hg_int (c ^ 2)
      exact (le_div_iff₀' hc2_pos).mpr h_mk
    have h_toReal_sum :
        (μ E_trig).toReal ≤
          (∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M,
            ∫ w, g_trig n j l w ∂μ) / c ^ 2 := by
      have h_mu_le : μ E_trig ≤ ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M,
          μ {w : D | c ^ 2 ≤ g_trig n j l w} := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        exact measure_biUnion_finset_le _ _
      have h_toReal_le := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
          ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) h_mu_le
      rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)] at h_toReal_le
      simp_rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦
        measure_ne_top _ _)] at h_toReal_le
      simp_rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at h_toReal_le
      refine h_toReal_le.trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun l hl ↦ h_each_le n hn j hj l hl
    have h_lt_200 : (μ E_trig).toReal < 1 / 200 := by
      have h1 : (∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range M, ∑ l ∈ Finset.Ioo j M,
          ∫ w, g_trig n j l w ∂μ) / c ^ 2 < (c ^ 2 / 200) / c ^ 2 :=
        div_lt_div_of_pos_right ht_sum hc2_pos
      have h2 : (c ^ 2 / 200) / c ^ 2 = 1 / 200 := by field_simp [hc2_pos.ne']
      linarith only [h_toReal_sum, h1, h2]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr h_lt_200
  have hmp : ∀ u : KAlg, MeasurePreserving (fun z : D ↦ u • z) μ μ :=
    fun u ↦ ⟨(continuous_const_smul u).measurable, hμ.kAlg_invariant u⟩
  have ae_condExpKernel_of_ae : ∀ {P : D → Prop}, (∀ᵐ y ∂μ, P y) →
      ∀ᵐ w ∂μ, ∀ᵐ y ∂(κW w), P y := by
    intro P hP
    obtain ⟨N₀, hNP, hN₀_meas, hN₀_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
    have hN₀_ae : ∀ᵐ y ∂μ, y ∉ N₀ := ae_iff.mpr (by simpa using hN₀_zero)
    let S : Set (D × D) := {p : D × D | p.2 ∉ N₀}
    have hS : @MeasurableSet (D × D) (W.m.prod borelD) S :=
      (hN₀_meas.compl).preimage (@measurable_snd D D W.m borelD)
    exact (ae_condExpKernel_diag_iff W hS).mpr hN₀_ae |>.mono fun w hw ↦
      hw.mono fun y hy ↦ by_contra fun hnot ↦ hy (hNP hnot)
  have h_ae_y : ∀ᵐ y ∂μ, ∃ c_y : Fin m → D, Function.Injective c_y ∧
      (∀ a : Fin m, κY y {z | b z = c_y a} = ENNReal.ofReal (1 / (m : ℝ))) ∧
      (∀ᵐ z ∂(κY y), ∃ a : Fin m, b z = c_y a) ∧
      (∀ j : Fin M, ∀ i : Fin m,
        H i (k j • y) = ∑ a : Fin m, (ψ 1 (k j • c_y a) : ℂ) ^ (i.val + 1) ∧
        H i (k' j • y) = ∑ a : Fin m, (ψ 1 (k' j • c_y a) : ℂ) ^ (i.val + 1)) := by
    have h_smul_k : ∀ j : Fin M, ∀ᵐ y ∂μ,
        Measure.map (fun z : D ↦ k j • z) (κY y) = κY (k j • y) :=
      fun j ↦ condExpKernel_smul_ae hmp Y (k j)
    have h_smul_k' : ∀ j : Fin M, ∀ᵐ y ∂μ,
        Measure.map (fun z : D ↦ k' j • z) (κY y) = κY (k' j • y) :=
      fun j ↦ condExpKernel_smul_ae hmp Y (k' j)
    filter_upwards [h_c_ae, ae_all_iff.mpr h_smul_k, ae_all_iff.mpr h_smul_k']
      with y ⟨c_y, hc_inj, hc_mass, hc_cov⟩ hsk hsk'
    refine ⟨c_y, hc_inj, hc_mass, hc_cov, fun j i ↦ ?_⟩
    have h_eval : ∀ (u : KAlg), Measure.map (fun z : D ↦ u • z) (κY y) = κY (u • y) →
        H i (u • y) = ∑ a : Fin m, (ψ 1 (u • c_y a) : ℂ) ^ (i.val + 1) := by
      intro u hu_map
      dsimp only [H]
      have h_map_int := integral_map (μ := κY y)
        (f := fun z : D ↦ (ψ 1 (b z) : ℂ) ^ (i.val + 1))
        (continuous_const_smul u).measurable.aemeasurable
        (((ψ 1).continuous.measurable.comp hb_meas).pow_const (i.val + 1)).aestronglyMeasurable
      rw [← hu_map, h_map_int]
      have h_eq_fn : (fun z : D ↦ (ψ 1 (b (u • z)) : ℂ) ^ (i.val + 1)) =
          fun z : D ↦ (ψ 1 (u • b z) : ℂ) ^ (i.val + 1) := by
        ext z; rw [hb_eq]
      rw [h_eq_fn]
      let E : Fin m → Set D := fun a ↦ {z : D | b z = c_y a}
      have hE_meas : ∀ a : Fin m, MeasurableSet (E a) := fun a ↦ hb_meas (measurableSet_singleton _)
      have h_ae_ind :
          (fun z : D ↦ (ψ 1 (u • b z) : ℂ) ^ (i.val + 1)) =ᵐ[κY y]
            fun z : D ↦ ∑ a : Fin m, (E a).indicator
              (fun _ ↦ (ψ 1 (u • c_y a) : ℂ) ^ (i.val + 1)) z := by
        filter_upwards [hc_cov] with z ⟨a, ha⟩
        have h_only : ∀ a' : Fin m,
            (E a').indicator (fun _ ↦ (ψ 1 (u • c_y a') : ℂ) ^ (i.val + 1)) z =
              if a' = a then (ψ 1 (u • c_y a) : ℂ) ^ (i.val + 1) else 0 := by
          intro a'
          by_cases ha' : a' = a
          · subst ha'
            simp [E, ha]
          · have hnot : z ∉ E a' := fun hz ↦ ha' (hc_inj (hz.symm.trans ha))
            simp [hnot, ha']
        simp_rw [h_only]
        simp [ha]
      rw [integral_congr_ae h_ae_ind, integral_finsetSum _ fun a _ ↦
        (integrable_const _).indicator (hE_meas a)]
      have h_term : ∀ a : Fin m,
          ∫ z : D, (E a).indicator (fun _ ↦ (ψ 1 (u • c_y a) : ℂ) ^ (i.val + 1)) z ∂κY y =
            (1 / (m : ℂ)) * (ψ 1 (u • c_y a) : ℂ) ^ (i.val + 1) := by
        intro a
        rw [integral_indicator (hE_meas a), setIntegral_const, Complex.real_smul, Measure.real]
        have h_real : (κY y (E a)).toReal = 1 / (m : ℝ) := by
          dsimp only [E]
          rw [hc_mass a, ENNReal.toReal_ofReal (by positivity)]
        rw [h_real]
        push_cast
        rfl
      simp_rw [h_term]
      rw [← Finset.mul_sum, ← mul_assoc]
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div_cancel hm_ne, one_mul]
    exact ⟨h_eval (k j) (hsk j), h_eval (k' j) (hsk' j)⟩
  have h_ae_w_good : ∀ᵐ w ∂μ,
      ((κY.comap id (measurable_id'' Y.le)) ∘ₘ (κW w) = κW w) ∧
      (∀ᵐ y ∂(κW w), ∃ c_y : Fin m → D, Function.Injective c_y ∧
        (∀ a : Fin m, κY y {z | b z = c_y a} = ENNReal.ofReal (1 / (m : ℝ))) ∧
        (∀ᵐ z ∂(κY y), ∃ a : Fin m, b z = c_y a) ∧
        (∀ j : Fin M, ∀ i : Fin m,
          H i (k j • y) = ∑ a : Fin m, (ψ 1 (k j • c_y a) : ℂ) ^ (i.val + 1) ∧
          H i (k' j • y) = ∑ a : Fin m, (ψ 1 (k' j • c_y a) : ℂ) ^ (i.val + 1))) :=
    (condExpKernel_comp_condExpKernel_ae hWY).and (ae_condExpKernel_of_ae h_ae_y)
  have h_union_lt : μ ({w : D | (1 / 10 : ℝ) ≤ p_bad w} ∪ E_trig) < 1 := by
    calc μ ({w : D | (1 / 10 : ℝ) ≤ p_bad w} ∪ E_trig)
        ≤ μ {w : D | (1 / 10 : ℝ) ≤ p_bad w} + μ E_trig := measure_union_le _ _
      _ < ENNReal.ofReal (1 / 2000) + ENNReal.ofReal (1 / 200) :=
          ENNReal.add_lt_add hp_bad_set_lt hE_trig_lt
      _ = ENNReal.ofReal (1 / 2000 + 1 / 200) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      _ < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have h_ex_w : ∃ w : D,
      ((κY.comap id (measurable_id'' Y.le)) ∘ₘ (κW w) = κW w) ∧
      (∀ᵐ y ∂(κW w), ∃ c_y : Fin m → D, Function.Injective c_y ∧
        (∀ a : Fin m, κY y {z | b z = c_y a} = ENNReal.ofReal (1 / (m : ℝ))) ∧
        (∀ᵐ z ∂(κY y), ∃ a : Fin m, b z = c_y a) ∧
        (∀ j : Fin M, ∀ i : Fin m,
          H i (k j • y) = ∑ a : Fin m, (ψ 1 (k j • c_y a) : ℂ) ^ (i.val + 1) ∧
          H i (k' j • y) = ∑ a : Fin m, (ψ 1 (k' j • c_y a) : ℂ) ^ (i.val + 1))) ∧
      p_bad w < 1 / 10 ∧ w ∉ E_trig := by
    by_contra h_none
    push Not at h_none
    have h_ae_in : ∀ᵐ w ∂μ, w ∈ {w : D | (1 / 10 : ℝ) ≤ p_bad w} ∪ E_trig := by
      filter_upwards [h_ae_w_good] with w ⟨hw1, hw2⟩
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      exact hnot.2 (h_none w hw1 hw2 hnot.1)
    have h_full : μ ({w : D | (1 / 10 : ℝ) ≤ p_bad w} ∪ E_trig) = 1 := by
      have h_compl : μ (({w : D | (1 / 10 : ℝ) ≤ p_bad w} ∪ E_trig)ᶜ) = 0 :=
        ae_iff.mp h_ae_in
      have h_meas_union : MeasurableSet ({w : D | (1 / 10 : ℝ) ≤ p_bad w} ∪ E_trig) := by
        refine MeasurableSet.union (hp_bad_meas measurableSet_Ici) ?_
        refine MeasurableSet.biUnion (Finset.countable_toSet _) fun n _ ↦ ?_
        refine MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ ↦ ?_
        exact MeasurableSet.biUnion (Finset.countable_toSet _) fun l _ ↦
          (hg_trig_meas n j l) measurableSet_Ici
      have h_add := measure_add_measure_compl h_meas_union (μ := μ)
      rw [h_compl, add_zero, measure_univ] at h_add
      exact h_add
    rw [h_full] at h_union_lt
    exact lt_irrefl 1 h_union_lt
  obtain ⟨w, hw_comp, hw_c, hw_pbad, hw_trig⟩ := h_ex_w
  exact cluster_contradiction Y hm_pos hL_pos (by omega) hML hρ hs hτ hτ_lt hδ rfl hB_nn hM_Hr_nn
    hperm htrig
    hb_meas hb_eq hw_comp hH_sm hH_bd (fun r i ↦ (hHr r i).1) hHr_bd hU_cov hU_diam
    (fun _ ↦ rfl) hk_sum (fun j r ↦ (hbk_prop j r).2 w) (fun j r ↦ (hbk'_prop j r).2 w)
    (fun j ↦ err_fn j w) (fun _ ↦ rfl) hw_pbad hw_c fun n hn1 hnN {j₁ l₁} hjl ↦ by
      have h_not : ¬ c ^ 2 ≤ g_trig n j₁.val l₁.val w := by
        intro hge
        apply hw_trig
        simp only [E_trig, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc,
          Finset.mem_range, Finset.mem_Ioo]
        exact ⟨n, ⟨hn1, hnN⟩, j₁.val, j₁.isLt, l₁.val, ⟨hjl, l₁.isLt⟩, hge⟩
      have hlt2 : g_trig n j₁.val l₁.val w < c ^ 2 := lt_of_not_ge h_not
      have h_nn : 0 ≤ ‖∫ z : D,
          ψ (((n : ℤ) * ((l₁ : ℤ) - (j₁ : ℤ)) : ℤ) * FAlg.toEAlg t) (b z) ∂(κW w)‖ :=
        norm_nonneg _
      nlinarith [sq_nonneg (c - ‖∫ z : D,
        ψ (((n : ℤ) * ((l₁ : ℤ) - (j₁ : ℤ)) : ℤ) * FAlg.toEAlg t) (b z) ∂(κW w)‖)]

/-- Lemma 2.9 of Howe et al. (2026), generalized to any `KAlg`-equivariant map `d`. -/
theorem wild_condDiffLawOf_of_compactTower {μ : Measure D} [IsProbabilityMeasure μ]
    (hμ : Wild μ) (hErg : IsKAlgErgodic μ) {Y : KAlgFactor}
    (hY : IsCompactTowerFactor μ Y)
    {d : D → D} (hd_meas : Measurable d)
    (hd_eq : ∀ u : KAlg, ∀ x : D, d (u • x) = u • d x)
    (hWild_d : Wild (μ.map d)) :
    Wild (condDiffLawOf μ Y.m d) := by
  have hmp : ∀ u : KAlg, MeasurePreserving (fun x : D ↦ u • x) μ μ :=
    fun u ↦ ⟨(continuous_const_smul u).measurable, hμ.kAlg_invariant u⟩
  induction hY generalizing d with
  | bot => exact wild_condDiffLawOf_bot hmp hd_meas hd_eq hWild_d
  | @succ W Y _ hWY hApprox ih =>
      refine ⟨isProbabilityMeasure_condDiffLawOf μ ⟨Y.m⟩ hd_meas,
        condDiffLawOf_kAlg_invariant hmp Y hd_meas hd_eq, ?_⟩
      refine condDiffLawOf_c_sub_eq_zero_of_approx hμ hErg Y hd_meas hd_eq hWild_d ?_
      intro m H hH γ hγ
      exact ⟨W, hWY, fun hb_m hb_eq hWb ↦ ih hb_m hb_eq hWb,
        hasVectorApprox_of_hasCompactApprox hApprox H hH hγ⟩
  | @iSup Yn _ hmono ih =>
      refine ⟨isProbabilityMeasure_condDiffLawOf μ ⟨(KAlgFactor.iSup Yn).m⟩ hd_meas,
        condDiffLawOf_kAlg_invariant hmp (KAlgFactor.iSup Yn) hd_meas hd_eq, ?_⟩
      refine condDiffLawOf_c_sub_eq_zero_of_approx hμ hErg (KAlgFactor.iSup Yn)
        hd_meas hd_eq hWild_d ?_
      intro m H hH γ hγ
      obtain ⟨n, hn⟩ := hasVectorApprox_of_iSup hμ hmono H hH hγ
      exact ⟨Yn n, KAlgFactor.le_iSup Yn n, fun hb_m hb_eq hWb ↦ ih n hb_m hb_eq hWb, hn⟩

/-- Lemma 2.9 of Howe et al. (2026): relative singularity for compact tower factors. -/
theorem wild_condDiffLaw_of_compactTower {μ : Measure D} [IsProbabilityMeasure μ]
    (hμ : Wild μ) (hErg : IsKAlgErgodic μ) {Y : KAlgFactor}
    (hY : IsCompactTowerFactor μ Y) :
    Wild (condDiffLaw μ Y.m) := by
  rw [← condDiffLawOf_id μ Y.m]
  exact wild_condDiffLawOf_of_compactTower hμ hErg hY measurable_id (fun _ _ ↦ rfl)
    (by simpa using hμ)

end Erdos706.Ws38
